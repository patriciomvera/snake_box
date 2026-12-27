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
private def s25923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107215269134380) (lf 57349) (lf 57349)) (node (lf 128655344099466) (lf 8855301942174068244526) (lf 128655344099466) (lf 128655344099466)) (node (lf 12618104422856248672278) (lf 14966784048) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554745) (lf 972892978165727252) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9597722763) (lf 1008885487811067920) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 9298113878533520130106) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 909834883244310596) (lf 942187) (lf 942187)) (node (lf 1126035162746568894) (lf 846774590507466800) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 12013707411) (lf 864786790262095896) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 9298276037806919712880) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 6272523563778688778248) (lf 7315742763) (lf 7315742763)) (node (lf 3195187) (lf 118759873773628) (lf 3195187) (lf 3195187))) (node (node (lf 270351) (lf 1080966172666970156) (lf 270351) (lf 270351)) (node (lf 16040714439) (lf 1098983321835044876) (lf 16040714439) (lf 16040714439)) (node (lf 7852679251) (lf 7231889365801174908940) (lf 7852679251) (lf 7852679251)) (lf 3514795))) (node (node (node (lf 873778601320824964) (lf 16912449571) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 96218744414351) (lf 9298167915131978907694) (lf 96218744414351) (lf 96218744414351)) (node (lf 136904298930389) (lf 129749620613168) (lf 136904298930389) (lf 136904298930389)) (node (lf 8389615707) (lf 846767993437683750) (lf 8389615707) (lf 8389615707))) (node (node (lf 1206988890464952324) (lf 9150422809263519252496) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 94905178124558541550600218) (lf 9298140903429819285568) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 909835989198389318) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 882808885621522480) (lf 3252619) (lf 3252619))) (node (node (lf 14295408787) (lf 1008911876090232856) (lf 14295408787) (lf 14295408787)) (node (lf 1630279) (lf 882810539452432392) (lf 1630279) (lf 1630279)) (node (lf 62129722662957) (lf 6936741458422261956616) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522875) (lf 115461069701202) (lf 3522875) (lf 3522875))) (node (node (lf 1826959) (lf 15033172012) (lf 1826959) (lf 1826959)) (node (lf 102158438020456222141603906) (lf 122605479362580) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 846777894411141132) (lf 2007157) (lf 2007157)) (lf 3309933))) (node (node (node (lf 1613957) (lf 1134986279256260624) (lf 1613957) (lf 1613957)) (node (lf 62126769446957) (lf 16107044916) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126021967331803290) (lf 1099000916571226162) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329366109) (lf 9002857875967457067046) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745239183) (lf 138548129792016) (lf 11745239183) (lf 11745239183)) (node (lf 68723839311931) (lf 123159664394326) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 1044957722653294666) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 108857825738800) (lf 3440913) (lf 3440913))) (node (node (lf 18143619751945) (lf 11677319212) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663051) (lf 860268902083624972) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 846777894142705672) (lf 7584211023) (lf 7584211023)) (node (lf 3211591) (lf 8707755018878469062716) (lf 3211591) (lf 3211591))) (node (node (lf 417827) (lf 1135024762163740716) (lf 417827) (lf 417827)) (node (lf 8929206034056095482002) (lf 1004411579695415334) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461525) (lf 9003074034455920082956) (lf 139104664461525) (lf 139104664461525)) (lf 3449251))) (node (node (node (lf 1122313) (lf 6862972500923845558288) (lf 1122313) (lf 1122313)) (node (lf 1089973376620322962) (lf 136351656640566) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1843423) (lf 129754720993375) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 1044928579018031146) (lf 1056887) (lf 1056887))) (node (node (lf 10035244966473436872712) (lf 95660598984728) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 516143) (lf 8265105228598277226574) (lf 516143) (lf 516143)) (node (lf 1621357445551800420) (lf 129757339123820) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162407) (lf 134148203970608) (lf 3162407) (lf 3162407))) (node (node (lf 14698111115) (lf 837769590141796396) (lf 14698111115) (lf 14698111115)) (node (lf 13624713357) (lf 891817738975625228) (lf 13624713357) (lf 13624713357)) (node (lf 70926084186217) (lf 1098953083654471688) (lf 70926084186217) (lf 70926084186217)) (node (lf 3424597) (lf 1098986069003305028) (lf 3424597) (lf 3424597))) (node (node (lf 12416508041) (lf 1080959575597154350) (lf 12416508041) (lf 12416508041)) (node (lf 119311307530389) (lf 860285396771553322) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130775) (lf 846777894948012052) (lf 16712130775) (lf 16712130775)) (lf 79167790276624)))) (node (node (node (node (lf 90119) (lf 136352529055788) (lf 90119) (lf 90119)) (node (lf 59926672416811) (lf 131953073193006) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311441748119) (lf 107758515421232) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238745) (lf 1044953870738718740) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11476787339) (lf 100065222246416) (lf 11476787339) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 9298239979323086733370) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 122610043617348) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 1062947375842476080) (lf 8658067521) (lf 8658067521))) (node (node (lf 12013756563) (lf 981880382318559256) (lf 12013756563) (lf 12013756563)) (node (lf 1614019) (lf 860264503768612872) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 8559919828922833928200) (lf 16846266603) (lf 16846266603)) (node (lf 3391797) (lf 1098981675520393276) (lf 3391797) (lf 3391797))) (node (node (lf 1319067) (lf 927847081589604396) (lf 1319067) (lf 1319067)) (node (lf 1843407) (lf 1004393986301149204) (lf 1843407) (lf 1843407)) (node (lf 8255332403) (lf 101164465389580) (lf 8255332403) (lf 8255332403)) (lf 3228003))) (node (node (node (lf 4630585349) (lf 1135043453861691459) (lf 4630585349) (lf 4630585349)) (node (lf 855780147877691534) (lf 1080963973643681844) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136354006221012) (lf 134148203995184) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599027) (lf 91265639514150) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187981) (lf 7896071233846752313360) (lf 1187981) (lf 1187981)) (node (lf 103916399583387) (lf 117661569302606) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906709733) (lf 122608834805830) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 1044938474622779440) (lf 3326211) (lf 3326211))) (node (node (lf 1677910035) (lf 14630469656) (lf 1677910035) (lf 1677910035)) (node (lf 12027664488512300269574) (lf 1004411577682149384) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314407980) (lf 101164196954120) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440961) (lf 134154915610740) (lf 3440961) (lf 3440961))) (node (node (lf 4362346521) (lf 954876376337989676) (lf 4362346521) (lf 4362346521)) (node (lf 120410953392339) (lf 1099000914557960212) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867061) (lf 1044936278015803404) (lf 68727597867061) (lf 68727597867061)) (lf 3441009))) (node (node (node (lf 4764803079) (lf 837748699420786704) (lf 4764803079) (lf 4764803079)) (node (lf 11216124826914795126800) (lf 1008922871206674484) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 68725718605909) (lf 122608701341764) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 1062940778773053478) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11745222791) (lf 8855391997673941401616) (lf 11745222791) (lf 11745222791)) (node (lf 35738221977645) (lf 131956025983066) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638257831) (lf 1099000918181838922) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 1098989367538040880) (lf 3277077) (lf 3277077))) (node (node (lf 1261025489527668744) (lf 1080959575597105196) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12175328519691862294538) (lf 747674510333100044) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 7453331357280361742344) (lf 16175194347) (lf 16175194347)) (node (lf 3195211) (lf 8707908141265799938108) (lf 3195211) (lf 3195211))) (node (node (lf 10847144912193109418018) (lf 1080987063388209196) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51132995624981) (lf 91265841201190) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004498644) (lf 765693303735009300) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 3187075))) (node (node (node (lf 1188963496369373188) (lf 8043564121643404345360) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 64325524299797) (lf 8855446061760190873654) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843297) (lf 1004410481660166204) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 118759605223466) (lf 974959) (lf 974959))) (node (node (lf 9731940489) (lf 105557411594264) (lf 9731940489) (lf 9731940489)) (node (lf 1564847) (lf 8855419056655101018196) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 127558314950748) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309863) (lf 118759605289010) (lf 3309863) (lf 3309863))) (node (node (lf 12684845197) (lf 954863182198259756) (lf 12684845197) (lf 12684845197)) (node (lf 1941645) (lf 945860934504169484) (lf 1941645) (lf 1941645)) (node (lf 13577380161132323242088) (lf 666609713886167052) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539287) (lf 118761349414994) (lf 3539287) (lf 3539287))) (node (node (lf 1908873) (lf 7822239238048180518958) (lf 1908873) (lf 1908873)) (node (lf 134704738771141) (lf 1004410480452206634) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 945857086750343188) (lf 16577781975) (lf 16577781975)) (lf 878301992559493136)))) (node (node (node (node (lf 1106053) (lf 1008913530592428078) (lf 1106053) (lf 1106053)) (node (lf 33538393350157) (lf 8265069182209072152622) (lf 33538393350157) (lf 33538393350157)) (node (lf 9076798002144061571270) (lf 122609640030256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521933528) (lf 8707908119275567382548) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 13624500363) (lf 8855256889685120040976) (lf 13624500363) (lf 13624500363)) (node (lf 16711688377) (lf 119859653066816) (lf 16711688377) (lf 16711688377)) (node (lf 1925351) (lf 1044942872669577284) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 108863999754288) (lf 8657969249) (lf 8657969249))) (node (node (lf 1220629) (lf 1135002771930857496) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 860280996443275272) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 8559955857719852957704) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 1062957276547874884) (lf 3424567) (lf 3424567))) (node (node (lf 1826977) (lf 1008911876090232876) (lf 1826977) (lf 1826977)) (node (lf 16174932113) (lf 882786897200971796) (lf 16174932113) (lf 16174932113)) (node (lf 16443662547) (lf 118756651433996) (lf 16443662547) (lf 16443662547)) (lf 3178857))) (node (node (node (lf 9463472261) (lf 819734300642705424) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 1135009369000722484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 1004406082942500914) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 891813892429758502) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140973575) (lf 9150449830861283524624) (lf 1140973575) (lf 1140973575)) (node (lf 138001260109979) (lf 136353267253326) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443613413) (lf 1098987168514957382) (lf 16443613413) (lf 16443613413)) (node (lf 3260681) (lf 909834881834975280) (lf 3260681) (lf 3260681))) (node (node (lf 5838921751) (lf 16912449560) (lf 5838921751) (lf 5838921751)) (node (lf 127008023109831) (lf 74773166784520) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177963) (lf 118756382998536) (lf 16175177963) (lf 16175177963)) (node (lf 3547567) (lf 1062977067757174888) (lf 3547567) (lf 3547567))) (node (node (lf 6510092321) (lf 981901273039798316) (lf 6510092321) (lf 6510092321)) (node (lf 120410819158163) (lf 122606686961702) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434528969722038816768052) (lf 7305757406889440149516) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3539313))) (node (node (node (lf 11208302727) (lf 954842291477250064) (lf 11208302727) (lf 11208302727)) (node (lf 63225610018867) (lf 1080987063388209204) (lf 63225610018867) (lf 63225610018867)) (node (lf 1567320846489067610) (lf 122609640865874) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067245757) (lf 801734195516145706) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1187857) (lf 9150566924451595370512) (lf 1187857) (lf 1187857)) (node (lf 12953559227) (lf 136354475212896) (lf 12953559227) (lf 12953559227)) (node (lf 16577781927) (lf 1044957723190165586) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 1062964968028782640) (lf 3424537) (lf 3424537))) (node (node (lf 6107389979) (lf 102258474123308) (lf 6107389979) (lf 6107389979)) (node (lf 13893197963) (lf 1004396184787566604) (lf 13893197963) (lf 13893197963)) (node (lf 16040943823) (lf 9002857859474782650376) (lf 16040943823) (lf 16040943823)) (node (lf 3342667) (lf 972892981386952772) (lf 3342667) (lf 3342667))) (node (node (lf 11745419399) (lf 1135039055815114796) (lf 11745419399) (lf 11745419399)) (node (lf 64327672045637) (lf 1062954526560845862) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147507) (lf 882786895388868628) (lf 8121147507) (lf 8121147507)) (lf 3416479))) (node (node (node (lf 1138699) (lf 9297942718657935556624) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 7822284280641524072506) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922144) (lf 1044940129527726140) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056415) (lf 7305757423382114566186) (lf 2056415) (lf 2056415))) (node (node (lf 1204243) (lf 117653515894808) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705601568) (lf 9298167936022699835476) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175145189) (lf 1062977068226936936) (lf 16175145189) (lf 16175145189)) (node (lf 3359023) (lf 8707746006181656166450) (lf 3359023) (lf 3359023))) (node (node (lf 12684796045) (lf 1080963973643681836) (lf 12684796045) (lf 12684796045)) (node (lf 61028197556295) (lf 76972190040076) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132188991536) (lf 9002677717688710758412) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3277149) (lf 1099005866923688040) (lf 3277149) (lf 3277149))) (node (node (lf 32438747504683) (lf 9297978763947629002798) (lf 32438747504683) (lf 32438747504683)) (node (lf 1098997070630109380) (lf 105014769713194) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2039929) (lf 1062950677062189076) (lf 2039929) (lf 2039929)) (lf 1135014318145765392)))) (node (node (node (node (lf 1138823) (lf 16107044899) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 8855419035764380090414) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 127556167467056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121530463204868280) (lf 6936741474914936373286) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1206973497100812292) (lf 7822257235954015617040) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 67624059232307) (lf 138551351017536) (lf 67624059232307) (lf 67624059232307)) (node (lf 1089999768121016514) (lf 1062972120760156228) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3187075) (lf 12348784688) (lf 3187075) (lf 3187075))) (node (node (lf 46730922074117) (lf 138546787024920) (lf 46730922074117) (lf 46730922074117)) (node (lf 11953940565910645915652) (lf 1004400582565707784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 6936723444023752441864) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 118760813297738) (lf 3391803) (lf 3391803))) (node (node (lf 1826971) (lf 13825065004) (lf 1826971) (lf 1826971)) (node (lf 16175079569) (lf 1004413777510744084) (lf 16175079569) (lf 16175079569)) (node (lf 16846315731) (lf 1098955282677366796) (lf 16846315731) (lf 16846315731)) (lf 3178861))) (node (node (node (lf 10000375941) (lf 927820693310210064) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622097) (lf 1080969471201902644) (lf 35737416622097) (lf 35737416622097)) (node (lf 120410684874907) (lf 1044940128856637490) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 7453331373773036159014) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301723143) (lf 117657408552976) (lf 5301723143) (lf 5301723143)) (node (lf 9224227823600260169882) (lf 123159530176596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876165) (lf 122610043666506) (lf 1876165) (lf 1876165)) (node (lf 3195149) (lf 1044942872669356080) (lf 3195149) (lf 3195149))) (node (node (lf 14429642887) (lf 95661001654316) (lf 14429642887) (lf 14429642887)) (node (lf 963883583311200390) (lf 1062954524547579912) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980517101) (lf 1098953083654111240) (lf 16980517101) (lf 16980517101)) (node (lf 3260741) (lf 882808887232200764) (lf 3260741) (lf 3260741))) (node (node (lf 12953329809) (lf 1135023662652096556) (lf 12953329809) (lf 12953329809)) (node (lf 8929206034056162730178) (lf 122607895887910) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 1044953870201847820) (lf 139104664576213) (lf 139104664576213)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 1116971880478507024) (lf 11208417415) (lf 11208417415)) (node (lf 102266796662930) (lf 105565330604086) (lf 102266796662930) (lf 102266796662930)) (node (lf 794719) (lf 14966784092) (lf 794719) (lf 794719)) (node (lf 1139548161054703804) (lf 891806189405732906) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 26939175837705) (lf 9298167898639304491024) (lf 26939175837705) (lf 26939175837705)) (node (lf 138551351550138) (lf 138555109113976) (lf 138551351550138) (lf 138551351550138)) (node (lf 66528037642343) (lf 14496292956) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440927) (lf 129756868476976) (lf 3440927) (lf 3440927))) (node (node (lf 1532059) (lf 116553870114860) (lf 1532059) (lf 1532059)) (node (lf 8634058124478159274122) (lf 105015709630476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 8560199052099731406856) (lf 16040714415) (lf 16040714415)) (node (lf 3490127) (lf 1044953873959944260) (lf 3490127) (lf 3490127))) (node (node (lf 1035927981531652230) (lf 864786790262145070) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12544308438262509879316) (lf 1098969576328912934) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986896951) (lf 1044916484390125588) (lf 7986896951) (lf 7986896951)) (lf 3408255))) (node (node (node (lf 5033271307) (lf 9664102416) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957911) (lf 123157785346106) (lf 101717107957911) (lf 101717107957911)) (node (lf 876645) (lf 1099000917242314812) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 1098997067743658026) (lf 2023615) (lf 2023615))) (node (node (lf 3422773267) (lf 138546786959384) (lf 3422773267) (lf 3422773267)) (node (lf 869299194305118368) (lf 9298167939321234718810) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925227) (lf 1099005867393450088) (lf 1925227) (lf 1925227)) (node (lf 3211569) (lf 9003056040948131495986) (lf 3211569) (lf 3211569))) (node (node (lf 103364831690892) (lf 12482723884) (lf 103364831690892) (lf 103364831690892)) (node (lf 12322920488879339913230) (lf 1044957718492545036) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177961) (lf 8707610877302113878028) (lf 16175177961) (lf 16175177961)) (lf 3408225)) (node (node (lf 102816082649227) (lf 9297996778346138517550) (lf 102816082649227) (lf 102816082649227)) (node (lf 1761367) (lf 1099000916034355242) (lf 1761367) (lf 1761367)) (node (lf 1693423836756623464) (lf 882786896999645204) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 3490021411))))) (node (node (node (node (node (lf 90117) (lf 360483) (lf 90117) (lf 90117)) (node (lf 1053944579064422538) (lf 9150449847353957941294) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12618104422856248573974) (lf 105015977410608) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775456473) (lf 945837291782946836) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403029131) (lf 1080943082922737680) (lf 10403029131) (lf 10403029131)) (node (lf 7010591510958326464662) (lf 8855446063959214129210) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942147) (lf 945863680263340100) (lf 942147) (lf 942147)) (node (lf 8658067577) (lf 882803388063301680) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161191059) (lf 11677319192) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 122606687084582) (lf 581699) (lf 581699)) (node (lf 8255266891) (lf 630578717843881992) (lf 8255266891) (lf 8255266891)) (node (lf 3277107) (lf 103366441795644) (lf 3277107) (lf 3277107))) (node (node (lf 221207) (lf 1116994970222805036) (lf 221207) (lf 221207)) (node (lf 13893165199) (lf 1098955282677751820) (lf 13893165199) (lf 13893165199)) (node (lf 7852679219) (lf 8560054939110678544396) (lf 7852679219) (lf 7852679219)) (lf 3539297))) (node (node (node (lf 1089541) (lf 16912449603) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 9150666020136072118318) (lf 131403384971431) (lf 131403384971431)) (node (lf 1117015867454570708) (lf 129757338239024) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8389615675) (lf 882796790993518630) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940491) (lf 9297996761853464100880) (lf 9731940491) (lf 9731940491)) (node (lf 103916399648939) (lf 8855446067257749012544) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852630117) (lf 1004418178912763974) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 945859281344233520) (lf 3285391) (lf 3285391))) (node (node (lf 14295408773) (lf 1080969471201902616) (lf 14295408773) (lf 14295408773)) (node (lf 56630687948871) (lf 882780300131205128) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930605) (lf 8560054936911655288840) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 14497022044) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 16107044908) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102157552558725185994768402) (lf 1044957719029415956) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867123) (lf 882806691430170636) (lf 68727597867123) (lf 68727597867123)) (lf 3342701))) (node (node (node (lf 1105927) (lf 783705503087034384) (lf 1105927) (lf 1105927)) (node (lf 62125695672337) (lf 16643981364) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224371956382669815962) (lf 105015978426428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 8707745999584586399782) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892722831) (lf 8265069165716397735952) (lf 13892722831) (lf 13892722831)) (node (lf 33539064504365) (lf 131955757547606) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040927463) (lf 1062960569982378058) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 1062958370958917680) (lf 3457297) (lf 3457297))) (node (node (lf 1261025489527685140) (lf 927837185984806956) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12175328519692063694914) (lf 666609717040283660) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584210991) (lf 118759604944904) (lf 7584210991) (lf 7584210991)) (node (lf 3227975) (lf 1044938474623041596) (lf 3227975) (lf 3227975))) (node (node (lf 1876101) (lf 1008926169741606956) (lf 1876101) (lf 1876101)) (node (lf 1744981) (lf 1004413778718703654) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 747678905225494548) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3473785))) (node (node (node (lf 13745036271623) (lf 7084333429808762830864) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538661834773) (lf 138550679928886) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827035) (lf 129757338861676) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 1062942977795948586) (lf 1056879) (lf 1056879))) (node (node (lf 10035244966473436856328) (lf 3490021400) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1581247) (lf 9298122896727891165262) (lf 1581247) (lf 1581247)) (node (lf 1621361843598311524) (lf 134155385634932) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211559) (lf 1062977062656868400) (lf 3211559) (lf 3211559))) (node (node (lf 14698373275) (lf 864791188308672556) (lf 14698373275) (lf 14698373275)) (node (lf 15906463885) (lf 891789698409218060) (lf 15906463885) (lf 15906463885)) (node (lf 62129722695729) (lf 8707908112678497615880) (lf 62129722695729) (lf 62129722695729)) (node (lf 3359063) (lf 8707908145663846449220) (lf 3359063) (lf 3359063))) (node (node (lf 15637733513) (lf 1135002771930906670) (lf 15637733513) (lf 15637733513)) (node (lf 134704470319301) (lf 860290894329774122) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130743) (lf 882806691967041556) (lf 16712130743) (lf 16712130743)) (lf 79169333854224)))) (node (node (node (node (lf 155659) (lf 878301994572759086) (lf 155659) (lf 155659)) (node (lf 33538124898317) (lf 136351119769646) (lf 33538124898317) (lf 33538124898317)) (node (lf 135804250415303) (lf 122608700391472) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238713) (lf 1062968269248233492) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13624270987) (lf 7822239221555506102288) (lf 13624270987) (lf 13624270987)) (node (lf 12953526455) (lf 113262583201856) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 107758515617860) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 1098976173398310960) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161240211) (lf 1008901980485435416) (lf 14161240211) (lf 14161240211)) (node (lf 1630403) (lf 630578720997998600) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 8707493781512778776584) (lf 15906726091) (lf 15906726091)) (node (lf 3424565) (lf 118760410644548) (lf 3424565) (lf 3424565))) (node (node (lf 1319063) (lf 954868679756480556) (lf 1319063) (lf 1319063)) (node (lf 1974479) (lf 1004396185324437524) (lf 1974479) (lf 1974479)) (node (lf 7718199347) (lf 846753699786522636) (lf 7718199347) (lf 7718199347)) (lf 3260771))) (node (node (node (lf 1409392645) (lf 79167790186512) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260774) (lf 12482723892) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136354476007638) (lf 134155384815664) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980599019) (lf 1062940778772693030) (lf 16980599019) (lf 16980599019))) (node (node (lf 1155205) (lf 8043645186436697161744) (lf 1155205) (lf 1155205)) (node (lf 138001394393259) (lf 119860592590926) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443580645) (lf 1044943978019749958) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 1062952873400696880) (lf 3350935) (lf 3350935))) (node (node (lf 1677910023) (lf 15033171992) (lf 1677910023) (lf 1677910023)) (node (lf 12027736546106338197510) (lf 909832137216704520) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788191944845590572) (lf 846751500763267080) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3473729) (lf 127555697705052) (lf 3473729) (lf 3473729))) (node (node (lf 6509830169) (lf 1008919572671741996) (lf 6509830169) (lf 6509830169)) (node (lf 133605092925651) (lf 860280998456541222) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528305913909) (lf 1062950676525318156) (lf 66528305913909) (lf 66528305913909)) (lf 3457393))) (node (node (node (lf 4765048839) (lf 864770297587662864) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 1135023662652096564) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 108864470450246) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 1098969576328888358) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892706439) (lf 9150539902853831098384) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311925) (lf 136354072559706) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911047) (lf 122610043732050) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 118761349333040) (lf 3293461) (lf 3293461))) (node (node (lf 1269787) (lf 1116988373152940076) (lf 1269787) (lf 1269787)) (node (lf 99740291233317385788735498) (lf 1004393985764278284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 846751502910849032) (lf 16175194343) (lf 16175194343)) (node (lf 3244363) (lf 9003056046445689634876) (lf 3244363) (lf 3244363))) (node (node (lf 10847144907794593103878) (lf 1117015860944044076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327135158341) (lf 122606687322150) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980628) (lf 801722100888240148) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 3219847))) (node (node (node (lf 9731907719) (lf 8264925050528321617936) (lf 9731907719) (lf 9731907719)) (node (lf 1387141674136125460) (lf 9150593966940080570422) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1585337444088922204) (lf 1004413780195098684) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457138689183988937637950) (lf 1062950678538584106) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805715085) (lf 360472) (lf 10805715085) (lf 10805715085)) (node (lf 1581121) (lf 9150566961834990714964) (lf 1581121) (lf 1581121)) (node (lf 16175145191) (lf 129749620613212) (lf 16175145191) (lf 16175145191)) (node (lf 3326247) (lf 1044936280565940274) (lf 3326247) (lf 3326247))) (node (node (lf 10805747853) (lf 963870381587218476) (lf 10805747853) (lf 10805747853)) (node (lf 15906414733) (lf 945832893937762316) (lf 15906414733) (lf 15906414733)) (node (lf 13577312605488510992432) (lf 828743704692031500) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3178845) (lf 1098997070428012626) (lf 3178845) (lf 3178845))) (node (node (lf 15637880969) (lf 8043600166933097791534) (lf 15637880969) (lf 15637880969)) (node (lf 119311307415701) (lf 891817740988891178) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 118759605043220) (lf 16577781943) (lf 16577781943)) (lf 878304191582781456)))) (node (node (node (node (lf 1138821) (lf 13087801408) (lf 1138821) (lf 1138821)) (node (lf 59927477755949) (lf 8855392014166615818286) (lf 59927477755949) (lf 59927477755949)) (node (lf 8191327264458147414166) (lf 12818546736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521933496) (lf 9003056024455457079316) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7453250302387237781643) (lf 9150404794865009737744) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 136352328261814) (lf 123158187999296) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990887) (lf 1044957722250641476) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 111063023042608) (lf 8657969217) (lf 8657969217))) (node (node (lf 29138736029715) (lf 426008) (lf 29138736029715) (lf 29138736029715)) (node (lf 1459221260487139394) (lf 105012487651336) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846250187) (lf 8707529810309797806088) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 1098986073566904388) (lf 3506487) (lf 3506487))) (node (node (lf 1269911) (lf 1080969471201902636) (lf 1269911) (lf 1269911)) (node (lf 1974497) (lf 1004410478975811604) (lf 1974497) (lf 1974497)) (node (lf 16443662515) (lf 76971988353036) (lf 16443662515) (lf 16443662515)) (lf 3211625))) (node (node (node (lf 10000343173) (lf 837748699420622864) (lf 10000343173) (lf 10000343173)) (node (lf 35737416622125) (lf 12885426228) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133398212635) (lf 882810542271004722) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 118759605190694) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154255887) (lf 9298023783451228373008) (lf 3154255887) (lf 3154255887)) (node (lf 7010609527555859234970) (lf 138552290541646) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1941733) (lf 1099000917913403462) (lf 1941733) (lf 1941733)) (node (lf 3293449) (lf 945863679390810160) (lf 3293449) (lf 3293449))) (node (node (lf 12282159251) (lf 1135023662652096536) (lf 12282159251) (lf 12282159251)) (node (lf 118211393151111) (lf 122604674056200) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484331) (lf 74772965097480) (lf 16980484331) (lf 16980484331)) (node (lf 3178821) (lf 1099005864776204392) (lf 3178821) (lf 3178821))) (node (node (lf 1319057) (lf 1008922871206674476) (lf 1319057) (lf 1319057)) (node (lf 133605361377491) (lf 860285396503117862) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676543674628493180980) (lf 8560136003903971360780) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3178869))) (node (node (node (lf 13355786375) (lf 963849490866208784) (lf 13355786375) (lf 13355786375)) (node (lf 63225878470707) (lf 1135030259721961524) (lf 63225878470707) (lf 63225878470707)) (node (lf 1567320846287716436) (lf 14497079480) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 139105067180221) (lf 101166478655530) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 9346855575561) (lf 9298140877041540218896) (lf 9346855575561) (lf 9346855575561)) (node (lf 139101174472891) (lf 138553498501216) (lf 139101174472891) (lf 139101174472891)) (node (lf 15503777959) (lf 1062964968028889170) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 1098993765584617520) (lf 3490073) (lf 3490073))) (node (node (lf 10404369013426299748362) (lf 105557411659820) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 15772377291) (lf 105012756086796) (lf 15772377291) (lf 15772377291)) (node (lf 16040943791) (lf 8560172030501967134728) (lf 16040943791) (lf 16040943791)) (node (lf 3359055) (lf 945863680062013508) (lf 3359055) (lf 3359055))) (node (node (lf 15503581351) (lf 1135043453861691436) (lf 15503581351) (lf 15503581351)) (node (lf 51132995510293) (lf 1062940778773078054) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147495) (lf 945837291111579668) (lf 8121147495) (lf 8121147495)) (lf 3441021))) (node (node (node (lf 1006739467) (lf 819734300642934800) (lf 1006739467) (lf 1006739467)) (node (lf 11437260579116744491030) (lf 8043645209526441345082) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101272225) (lf 1044957721713770556) (lf 15101272225) (lf 15101272225)) (node (lf 2056383) (lf 8560136020396645777450) (lf 2056383) (lf 2056383))) (node (node (lf 1812111379) (lf 119852807585816) (lf 1812111379) (lf 1812111379)) (node (lf 96718788228421268288176160) (lf 9298239993616737894484) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16712016101) (lf 1062977062656868447) (lf 16712016101) (lf 16712016101)) (node (lf 3408175) (lf 9002893911361545863218) (lf 3408175) (lf 3408175))) (node (node (lf 846764701211852940) (lf 1116992771199516716) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 43435743043599) (lf 122604942491660) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107241) (lf 6272640659568023879692) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342685) (lf 1099005860212703324) (lf 3342685) (lf 3342685))) (node (node (lf 90068884532267570048622626) (lf 8264979110216524578862) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 972894631594852500) (lf 122606955757610) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13872528070710259515496) (lf 1098979474081218580) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107214061027352)))) (node (node (node (node (lf 1204359) (lf 16107044931) (lf 1204359) (lf 1204359)) (node (lf 26941189349415) (lf 9298140893534214635566) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709622509781) (lf 127558314950704) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056315) (lf 8707628905994274553894) (lf 2056315) (lf 2056315))) (node (node (lf 9887652990688889487364) (lf 8043618164838932889616) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 67623924949019) (lf 8043735284817523802176) (lf 67623924949019) (lf 67623924949019)) (node (lf 1876069) (lf 1098986074036666436) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 127555697705008) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 12214255640) (lf 46732801155093) (lf 46732801155093)) (node (lf 11953940565910645915652) (lf 105015709597704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930667) (lf 8560036922513145774088) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440955) (lf 1044946176573243466) (lf 3440955) (lf 3440955))) (node (node (lf 1237135) (lf 14227767340) (lf 1237135) (lf 1237135)) (node (lf 131956429406352) (lf 1004418175557320724) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315699) (lf 8560090967907697573900) (lf 16846315699) (lf 16846315699)) (lf 3195245))) (node (node (node (lf 1155205) (lf 1008885487810838544) (lf 1155205) (lf 1155205)) (node (lf 62126769446959) (lf 1135012667535654964) (lf 62126769446959) (lf 62126769446959)) (node (lf 1126021967331868874) (lf 1044957721042681906) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9298289549712696230074) (lf 846767995585265702) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301985295) (lf 123154966773776) (lf 5301985295) (lf 5301985295)) (node (lf 1548349) (lf 131955623329876) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 111057050501194) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 1062957271447273520) (lf 3244301) (lf 3244301))) (node (node (lf 14429905047) (lf 819750793317302316) (lf 14429905047) (lf 14429905047)) (node (lf 1035941177349128326) (lf 1062924286098661384) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484325) (lf 8560090965708674318344) (lf 16980484325) (lf 16980484325)) (node (lf 3293509) (lf 8560172059089269456956) (lf 3293509) (lf 3293509))) (node (node (lf 15101075617) (lf 1008923970718318636) (lf 15101075617) (lf 15101075617)) (node (lf 8043744303020015894674) (lf 860290894061338662) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028069) (lf 1098997065730392076) (lf 139104933028069) (lf 139104933028069)) (lf 3375481))) (node (node (node (lf 13355901063) (lf 1134986279256424464) (lf 13355901063) (lf 13355901063)) (node (lf 133053390700723) (lf 116560447045686) (lf 133053390700723) (lf 133053390700723)) (node (lf 778331) (lf 127556168122472) (lf 778331) (lf 778331)) (node (lf 139105000128700) (lf 909820588183650346) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 26940249612297) (lf 9150666003643397701648) (lf 26940249612297) (lf 26940249612297)) (node (lf 532543) (lf 8043735292514105196622) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 14967046236) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473695) (lf 134154915053616) (lf 3473695) (lf 3473695))) (node (node (lf 1794203) (lf 123151745187884) (lf 1794203) (lf 1794203)) (node (lf 1663173) (lf 122607895674892) (lf 1663173) (lf 1663173)) (node (lf 8855513644349823500462) (lf 1098997065461956616) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162451) (lf 1062968272469459012) (lf 3162451) (lf 3162451))) (node (node (lf 1515687) (lf 11677368366) (lf 1515687) (lf 1515687)) (node (lf 12544308438262509764628) (lf 1099000915765919782) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986667575) (lf 1062930883168043028) (lf 7986667575) (lf 7986667575)) (lf 3441023))) (node (node (node (lf 2885902347) (lf 927820693310439440) (lf 2885902347) (lf 2885902347)) (node (lf 135802102669491) (lf 131953878499386) (lf 135802102669491) (lf 135802102669491)) (node (lf 942181) (lf 891820484734795844) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 8707908131370195288106) (lf 1958111) (lf 1958111))) (node (node (lf 5570453523) (lf 95661001654296) (lf 5570453523) (lf 5570453523)) (node (lf 869299194305118368) (lf 9298239996915272777818) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449976939) (lf 1099008064269221996) (lf 7449976939) (lf 7449976939)) (node (lf 3244337) (lf 9003074055346641010738) (lf 3244337) (lf 3244337))) (node (node (lf 103364428988556) (lf 954865381221548076) (lf 103364428988556) (lf 103364428988556)) (node (lf 13893198023) (lf 1062954524816015372) (lf 13893198023) (lf 13893198023)) (node (lf 132507124990184) (lf 765688905688498188) (lf 132507124990184) (lf 132507124990184)) (lf 3440993)) (node (node (lf 102266259726474) (lf 105564793733166) (lf 102266259726474) (lf 102266259726474)) (node (lf 65426781003847) (lf 105015306240048) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693423836756607080) (lf 8707745989688981749780) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 4496719916))))) (node (node (node (node (node (lf 286725) (lf 548908) (lf 286725) (lf 286725)) (node (lf 33538393350187) (lf 116559910174766) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311441748167) (lf 122608163455024) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456441) (lf 9002956945263654748180) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11476770955) (lf 1134986279256490000) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925142) (lf 9150593969139103825978) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942115) (lf 1004418178778546244) (lf 942115) (lf 942115)) (node (lf 8658067569) (lf 97862709297200) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013723795) (lf 927837185984806936) (lf 12013723795) (lf 12013723795)) (node (lf 614467) (lf 14966030399) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 828739306377019400) (lf 7181262891) (lf 7181262891)) (node (lf 3326259) (lf 1044938479991849020) (lf 3326259) (lf 3326259))) (node (node (lf 221199) (lf 1135009369000722476) (lf 221199) (lf 221199)) (node (lf 16040714383) (lf 1099000914021089292) (lf 16040714383) (lf 16040714383)) (node (lf 7986896979) (lf 8707628891700623392780) (lf 7986896979) (lf 7986896979)) (lf 3162467))) (node (node (node (lf 872488965) (lf 1135023662652096547) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 9298239972726016966702) (lf 131403384971407) (lf 131403384971407)) (node (lf 123159866687700) (lf 134148203733040) (lf 123159866687700) (lf 123159866687700)) (node (lf 8255332411) (lf 891803990382477350) (lf 8255332411) (lf 8255332411))) (node (node (lf 1155211) (lf 105562780467216) (lf 1155211) (lf 1155211)) (node (lf 103916399648923) (lf 9298239982621621616704) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693637) (lf 122610043633734) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 118759872757808) (lf 3293443) (lf 3293443))) (node (node (lf 116558232961156) (lf 13825064984) (lf 116558232961156) (lf 116558232961156)) (node (lf 47834057990151) (lf 1004410478170505224) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408036) (lf 8707628889501600137224) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375425) (lf 127557845844072) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 16643981356) (lf 1318945) (lf 1318945)) (node (lf 102158438002440724053245970) (lf 1062930883168428052) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306159669) (lf 891813890684928012) (lf 66528306159669) (lf 66528306159669)) (lf 3285391))) (node (node (node (lf 1006706695) (lf 79168327221264) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446929) (lf 16912449588) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332555817045) (lf 107764958822468) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 8707755006783841157158) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11745222795) (lf 9150512881256066826256) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860085) (lf 138552827412566) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577798375) (lf 1062972121162809418) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 1098987168514752560) (lf 3490065) (lf 3490065))) (node (node (lf 1261021641035644936) (lf 954858784151683116) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12175256455500754599946) (lf 1004384090159480844) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960527) (lf 1062950676256882696) (lf 7449960527) (lf 7449960527)) (node (lf 3293511) (lf 1062952873400959036) (lf 3293511) (lf 3293511))) (node (node (lf 1867908) (lf 1117012562409111596) (lf 1867908) (lf 1867908)) (node (lf 51132995625029) (lf 1004418176765280294) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 828753600833699860) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3506553))) (node (node (node (lf 13745036271621) (lf 95667175669776) (lf 13745036271621) (lf 13745036271621)) (node (lf 64325524299827) (lf 8855392018564662329398) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827031) (lf 134155385372788) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 1098971775351783466) (lf 1007735) (lf 1007735))) (node (node (lf 9731956877) (lf 100059182366744) (lf 9731956877) (lf 9731956877)) (node (lf 1564859) (lf 8855446074954330406990) (lf 1564859) (lf 1564859)) (node (lf 1621361844068098150) (lf 127556167467100) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3227943) (lf 1099005860212703280) (lf 3227943) (lf 3227943))) (node (node (lf 10403094669) (lf 12214255660) (lf 10403094669) (lf 10403094669)) (node (lf 1941701) (lf 909832137485139980) (lf 1941701) (lf 1941701)) (node (lf 70926084186161) (lf 9003056017858387312648) (lf 70926084186161) (lf 70926084186161)) (node (lf 3424599) (lf 9003056050843736145988) (lf 3424599) (lf 3424599))) (node (node (lf 1515657) (lf 7084369475098456277038) (lf 1515657) (lf 1515657)) (node (lf 117112149942421) (lf 882810541734133802) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 891813891221798932) (lf 16577880279) (lf 16577880279)) (lf 878297594512916496)))) (node (node (node (node (lf 286739) (lf 954858784151683107) (lf 286739) (lf 286739)) (node (lf 59927477723179) (lf 138550143057966) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311441649815) (lf 111063492804656) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 1098997066267262996) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11476885643) (lf 8043600150440423374864) (lf 11476885643) (lf 11476885643)) (node (lf 136902151184567) (lf 116561118134336) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990885) (lf 122608700588100) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 103366441533488) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161436819) (lf 1080959575597105176) (lf 14161436819) (lf 14161436819)) (node (lf 1663171) (lf 860278797419986952) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 666607514862911496) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 107764488306756) (lf 3359031) (lf 3359031))) (node (node (lf 1319055) (lf 963875879145439276) (lf 1319055) (lf 1319055)) (node (lf 1695889) (lf 122605479002132) (lf 1695889) (lf 1695889)) (node (lf 16577896691) (lf 882782497342357516) (lf 16577896691) (lf 16577896691)) (lf 3309923))) (node (node (node (lf 4630618117) (lf 783705503086870544) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260750) (lf 954865381221548084) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136354476007636) (lf 105015709941810) (lf 136354476007636) (lf 136354476007636)) (node (lf 16980599003) (lf 1098969576328527910) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171471) (lf 8265006115321614434320) (lf 1171471) (lf 1171471)) (node (lf 138001394393243) (lf 123159127523406) (lf 138001394393243) (lf 138001394393243)) (node (lf 15638241477) (lf 1062958370959122502) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 1098981670956531760) (lf 3178761) (lf 3178761))) (node (node (lf 3691192343) (lf 16107044888) (lf 3691192343) (lf 3691192343)) (node (lf 12027736550504384708614) (lf 909801897895477256) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314358828) (lf 882780298319101960) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3506497) (lf 129754720993372) (lf 3506497) (lf 3506497))) (node (node (lf 4362346513) (lf 1117005965339246636) (lf 4362346513) (lf 4362346513)) (node (lf 118211795902611) (lf 1004396186532397094) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329169461) (lf 1098979473544347660) (lf 68727329169461) (lf 68727329169461)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 9664036880) (lf 9597689991) (lf 9597689991)) (node (lf 32439284441139) (lf 1008926169741606964) (lf 32439284441139) (lf 32439284441139)) (node (lf 12839492374438441861204) (lf 122608835559494) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672121417788) (lf 8707908129171172032550) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13892968591) (lf 9298113855443775946768) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311917) (lf 138553095848026) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911015) (lf 115455097012306) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 115454895603760) (lf 3326229) (lf 3326229))) (node (node (lf 6107127827) (lf 1135002771930857516) (lf 6107127827) (lf 6107127827)) (node (lf 14698537163) (lf 860280996711710732) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 8560136001704948105224) (lf 16175194319) (lf 16175194319)) (node (lf 3260747) (lf 9003074060844199149628) (lf 3260747) (lf 3260747))) (node (node (lf 10847144912192639614982) (lf 1135030259721961516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734814781461) (lf 1044940128051331110) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982748884) (lf 101165002260500) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3375485))) (node (node (node (lf 9731907717) (lf 8855220860888101011472) (lf 9731907717) (lf 9731907717)) (node (lf 1387172460931489842) (lf 9298239977124063477814) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 12987084341976450695200) (lf 1004418178241675324) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 1098979475557613610) (lf 2056439) (lf 2056439))) (node (node (lf 10805715081) (lf 113254932512792) (lf 10805715081) (lf 10805715081)) (node (lf 11806208975238779502624) (lf 9298140914424935563348) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16712016103) (lf 129757338239068) (lf 16712016103) (lf 16712016103)) (node (lf 3162411) (lf 1062950679075455026) (lf 3162411) (lf 3162411))) (node (node (lf 12684894357) (lf 981884780365135916) (lf 12684894357) (lf 12684894357)) (node (lf 129755929673868) (lf 1004418175020449804) (lf 129755929673868) (lf 129755929673868)) (node (lf 13577380161132323242032) (lf 6936642381429482881036) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3195229) (lf 1098993765584699474) (lf 3195229) (lf 3195229))) (node (node (lf 127555698213000) (lf 8264961095818015064110) (lf 127555698213000) (lf 127555698213000)) (node (lf 134704738771093) (lf 1004411579963850794) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577650871) (lf 101165002620948) (lf 16577650871) (lf 16577650871)) (lf 878307490117713936)))) (node (node (node (node (lf 1204357) (lf 15033172003) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 9298113871936450363438) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076798002144061571222) (lf 14966030384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521802424) (lf 9003074038853966594068) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1155085) (lf 9297978747454954586128) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 131954281152576) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1062957277017636932) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 115461069619248) (lf 8657838145) (lf 8657838145))) (node (node (lf 46730922074131) (lf 119852807651352) (lf 46730922074131) (lf 46730922074131)) (node (lf 1459212463387459588) (lf 74773166424072) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846250155) (lf 9002677715489687502856) (lf 16846250155) (lf 16846250155)) (node (lf 3522871) (lf 118760544862278) (lf 3522871) (lf 3522871))) (node (node (lf 1269903) (lf 1116998268757737516) (lf 1269903) (lf 1269903)) (node (lf 1843345) (lf 1004411578487455764) (lf 1843345) (lf 1843345)) (node (lf 16577880275) (lf 1044912086343614476) (lf 16577880275) (lf 16577880275)) (lf 3228009))) (node (node (node (lf 1122437) (lf 864770297587499024) (lf 1122437) (lf 1122437)) (node (lf 26941189365777) (lf 954868679756480564) (lf 26941189365777) (lf 26941189365777)) (node (lf 67626072629275) (lf 1004410480989077554) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846250203) (lf 1062950678270148646) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301739535) (lf 113259361976336) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150620029082) (lf 117661971955796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547845) (lf 945866978798223434) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 118760409694256) (lf 3326217) (lf 3326217))) (node (node (lf 14429642899) (lf 1117010363385823256) (lf 14429642899) (lf 14429642899)) (node (lf 127008023044231) (lf 1044940126038065160) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091621) (lf 1044909887320358920) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195205) (lf 1099008063799459948) (lf 3195205) (lf 3195205))) (node (node (lf 1581217) (lf 1080980466318344236) (lf 1581217) (lf 1581217)) (node (lf 133605092909203) (lf 1004400584578973734) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 8707709956493916209164) (lf 139104933028083) (lf 139104933028083)) (lf 3277173))) (node (node (node (lf 11208351879) (lf 1008885487811002384) (lf 11208351879) (lf 11208351879)) (node (lf 92487031319405306755432466) (lf 1135039055815114804) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1567320846489067604) (lf 14967046328) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 139104664527037) (lf 846770192460939306) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 26939175854089) (lf 8855446040869469945872) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980091067) (lf 136355548954736) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266164902) (lf 1062972121699680338) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244315) (lf 14496268336) (lf 3244315) (lf 3244315))) (node (node (lf 1269907) (lf 426028) (lf 1269907) (lf 1269907)) (node (lf 14698504331) (lf 76972189679628) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 8707745983091911983112) (lf 16040911055) (lf 16040911055)) (node (lf 3440975) (lf 9002956971651933814852) (lf 3440975) (lf 3440975))) (node (node (lf 12282290311) (lf 819750793317351470) (lf 12282290311) (lf 12282290311)) (node (lf 64327672045589) (lf 1062972118746890278) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 118757188304916) (lf 8121147479) (lf 8121147479)) (lf 3359103))) (node (node (node (lf 1812045835) (lf 837748699420852240) (lf 1812045835) (lf 1812045835)) (node (lf 11437512784544503578646) (lf 8265006138411358617658) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709958062240) (lf 1062952873400983612) (lf 123709958062240) (lf 123709958062240)) (node (lf 2023663) (lf 8707709972986590625834) (lf 2023663) (lf 2023663))) (node (node (lf 3422724115) (lf 123151745122328) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705503264) (lf 9298167937122211463254) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16712081641) (lf 1062977070374420584) (lf 16712081641) (lf 16712081641)) (node (lf 3440943) (lf 1044953872751984690) (lf 3440943) (lf 3440943))) (node (node (lf 87971266199692) (lf 1135007169977434156) (lf 87971266199692) (lf 87971266199692)) (node (lf 12322920488879339946054) (lf 1044940126306500620) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194349) (lf 747674507178983436) (lf 16175194349) (lf 16175194349)) (node (lf 3318163) (lf 9003074085033454960744) (lf 3318163) (lf 3318163))) (node (node (lf 90068884478223274941366282) (lf 8855274920576303972398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098995421161226388) (lf 1044957720505810986) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1693423836756623476) (lf 7748515297854340235284) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 1597464)))) (node (node (node (node (lf 1204363) (lf 16107724912) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 8855446057362144362542) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136903762043093) (lf 129749620351024) (lf 136903762043093) (lf 136903762043093)) (node (lf 8389615731) (lf 801731996492890150) (lf 8389615731) (lf 8389615731))) (node (node (lf 1206988890464952330) (lf 8264979093723850162192) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 94905178124558541550665770) (lf 8855392024062220468288) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315726437) (lf 1098986069003329604) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 129754720993328) (lf 3219847) (lf 3219847))) (node (node (lf 10182981044251920580612) (lf 12482723864) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15369674949) (lf 122607895642120) (lf 15369674949) (lf 15369674949)) (node (lf 62129722712109) (lf 8707610875103090622472) (lf 62129722712109) (lf 62129722712109)) (node (lf 3473723) (lf 1062960575082758218) (lf 3473723) (lf 3473723))) (node (node (lf 1826967) (lf 14362001452) (lf 1826967) (lf 1826967)) (node (lf 1728595) (lf 122610043224084) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 8707664920497642422284) (lf 16309182643) (lf 16309182643)) (lf 3244397))) (node (node (node (lf 1220741) (lf 1080943082922508304) (lf 1220741) (lf 1220741)) (node (lf 62125695688721) (lf 14227767348) (lf 62125695688721) (lf 62125695688721)) (node (lf 999919527894007962) (lf 1098983324385181746) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2072701) (lf 8560136018197622521894) (lf 2072701) (lf 2072701))) (node (node (lf 9731956875) (lf 131951059927056) (lf 9731956875) (lf 9731956875)) (node (lf 35738222026805) (lf 136353669906516) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274567) (lf 122609103241290) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 1098986069003108400) (lf 3293453) (lf 3293453))) (node (node (lf 963870385950048390) (lf 837765192095219756) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035945575395639430) (lf 1098953083654496264) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135039063399416036) (lf 8707664918298619166728) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342661) (lf 8707746011679214305340) (lf 3342661) (lf 3342661))) (node (node (lf 319523) (lf 1080981565829988396) (lf 319523) (lf 319523)) (node (lf 8929188018558074372242) (lf 882796792805621798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 8707908114877520871436) (lf 139104933028053) (lf 139104933028053)) (lf 3408249))) (node (node (node (lf 13356032135) (lf 783705503489703952) (lf 13356032135) (lf 13356032135)) (node (lf 133053122240658) (lf 123157516910646) (lf 133053122240658) (lf 133053122240658)) (node (lf 778327) (lf 127558315606120) (lf 778327) (lf 778327)) (node (lf 139105000063164) (lf 118758664699946) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10035244958226898321416) (lf 9298239956233342550032) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 516155) (lf 8265096221399022469198) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 127558315868264) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490079) (lf 127550328897584) (lf 3490079) (lf 3490079))) (node (node (lf 12550627475) (lf 131948911951916) (lf 12550627475) (lf 12550627475)) (node (lf 1941707) (lf 882810539720867852) (lf 1941707) (lf 1941707)) (node (lf 1974385) (lf 1044909887320719368) (lf 1974385) (lf 1974385)) (node (lf 3227987) (lf 1098997069488488516) (lf 3227987) (lf 3227987))) (node (node (lf 1368201) (lf 954858784151732270) (lf 1368201) (lf 1368201)) (node (lf 119311307530437) (lf 105014769352746) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130803) (lf 1098959680723877908) (lf 16712130803) (lf 16712130803)) (lf 3506559))) (node (node (node (lf 5033385995) (lf 954842291477315600) (lf 5033385995) (lf 5033385995)) (node (lf 101717107859607) (lf 136351925076026) (lf 101717107859607) (lf 101717107859607)) (node (lf 876647) (lf 1004411581708681284) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 9003056036550084984874) (lf 1958079) (lf 1958079))) (node (node (lf 10134659219) (lf 819750793317302296) (lf 10134659219) (lf 10134659219)) (node (lf 106115624304800) (lf 9150666047623862812768) (lf 106115624304800) (lf 106115624304800)) (node (lf 8255283307) (lf 1099008059235991647) (lf 8255283307) (lf 8255283307)) (node (lf 3309873) (lf 882808893406216252) (lf 3309873) (lf 3309873))) (node (node (lf 103364831641740) (lf 981886979388424236) (lf 103364831641740) (lf 103364831641740)) (node (lf 16040714443) (lf 1062926485121916940) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 828755799320117260) (lf 1990771) (lf 1990771)) (lf 3473761)) (node (node (lf 128655344124075) (lf 7822284274044454305838) (lf 128655344124075) (lf 128655344124075)) (node (lf 47834326425623) (lf 12348547120) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554793) (lf 9002893894868871446548) (lf 136905775554793) (lf 136905775554793)) (lf 13086654508))))) (node (node (node (node (node (lf 548869) (lf 1597484) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 123156980039726) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804250415315) (lf 107764957872176) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775325369) (lf 118757188665364) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13624254603) (lf 7084369458605781860368) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651826838) (lf 9298167921729048674362) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 118760409915460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 1044932977064558640) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161207443) (lf 963865983540641816) (lf 14161207443) (lf 14161207443)) (node (lf 680003) (lf 127558314950719) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 6936606350433440595976) (lf 16040960235) (lf 16040960235)) (node (lf 3375413) (lf 1062952878501363772) (lf 3375413) (lf 3375413))) (node (node (lf 86441664369572614215221262) (lf 12885426220) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8781650092016033906830) (lf 860278798225293332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 801717702841729036) (lf 8255332435) (lf 8255332435)) (lf 3195235))) (node (node (node (lf 1409359877) (lf 1117015865977405536) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 9298276001523035996206) (lf 131403384938639) (lf 131403384938639)) (node (lf 1117015867454570708) (lf 134153237332016) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8255135803) (lf 118758396264486) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731940485) (lf 7822284257551779889168) (lf 9731940485) (lf 9731940485)) (node (lf 138001394393267) (lf 116562057658446) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564549) (lf 108858027245638) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 103360267518000) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 14227767320) (lf 1237015) (lf 1237015)) (node (lf 12027736550504854511682) (lf 891817738707189768) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429734148749317144620) (lf 801715503818473480) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3408193) (lf 129756869099628) (lf 3408193) (lf 3408193))) (node (node (lf 2214797329) (lf 16912449580) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020455122562727954) (lf 1062972117538930708) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 118759604977676) (lf 68727597867093) (lf 68727597867093)) (lf 3375473))) (node (node (node (lf 2617319431) (lf 819734300642869264) (lf 2617319431) (lf 2617319431)) (node (lf 11215908654132681342992) (lf 981901273039798324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 68725987057755) (lf 107764488331332) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 1098997067475222566) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892706443) (lf 8043735258429244735504) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860077) (lf 123159932829786) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257863) (lf 1098989367538212938) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 118760812396592) (lf 3522833) (lf 3522833))) (node (node (lf 1261025489527685128) (lf 1008901980485435436) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12175328513094792527882) (lf 860278797688422412) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 7231970428395444469768) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 1098981670956793916) (lf 3162443) (lf 3162443))) (node (node (lf 1368103) (lf 1135026961187029036) (lf 1368103) (lf 1368103)) (node (lf 64327672045651) (lf 122610043371558) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863572) (lf 6936723450620822208532) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3539321))) (node (node (node (lf 1188959098322862084) (lf 7822203192758487072784) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64324987412501) (lf 8855419040162426601526) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827023) (lf 882810542942093372) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 846777896424407082) (lf 1007727) (lf 1007727))) (node (node (lf 9731956873) (lf 102258474057752) (lf 9731956873) (lf 9731956873)) (node (lf 1564855) (lf 8265123246295321624660) (lf 1564855) (lf 1564855)) (node (lf 1621361844068098148) (lf 127550328922204) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3260711) (lf 1099008059235991600) (lf 3260711) (lf 3260711))) (node (node (lf 12684845205) (lf 927841584031383596) (lf 12684845205) (lf 12684845205)) (node (lf 1613965) (lf 909804096918732812) (lf 1613965) (lf 1613965)) (node (lf 70926084153393) (lf 9003074032256896827400) (lf 70926084153393) (lf 70926084153393)) (node (lf 3490135) (lf 9003074065242245660740) (lf 3490135) (lf 3490135))) (node (node (lf 1908921) (lf 100067235512366) (lf 1908921) (lf 1908921)) (node (lf 134704470319253) (lf 882798991828877354) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 909828289731313684) (lf 16577880247) (lf 16577880247)) (lf 107212047810576)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954858784151855150) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 7822347324439237607470) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116164807) (lf 122609103093808) (lf 135804116164807) (lf 135804116164807)) (node (lf 136904835801273) (lf 1098959680724238356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 13624369291) (lf 8264961079325340647440) (lf 13624369291) (lf 13624369291)) (node (lf 16711622839) (lf 117660629778496) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 1044942878508122180) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 107764488110128) (lf 8658034753) (lf 8658034753))) (node (node (lf 7748434236364146507923) (lf 1116988373152940056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 1004393985495842824) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 828743704423596040) (lf 16040943819) (lf 16040943819)) (node (lf 3408183) (lf 1044942878038360132) (lf 3408183) (lf 3408183))) (node (node (lf 1564833) (lf 981890277923356716) (lf 1564833) (lf 1564833)) (node (lf 15101190289) (lf 122607895740436) (lf 15101190289) (lf 15101190289)) (node (lf 16846332147) (lf 891789696731316236) (lf 16846332147) (lf 16846332147)) (lf 3342691))) (node (node (node (lf 4630683653) (lf 79168327057424) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 1080966172666970164) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 122607895986226) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 846777896155971622) (lf 16980598971) (lf 16980598971))) (node (node (lf 1140973579) (lf 8855301925681393827856) (lf 1140973579) (lf 1140973579)) (node (lf 102816351084699) (lf 131955220676686) (lf 102816351084699) (lf 102816351084699)) (node (lf 1908965) (lf 1062972120894373958) (lf 1908965) (lf 1908965)) (node (lf 3211529) (lf 891820483057057840) (lf 3211529) (lf 3211529))) (node (node (lf 5838675991) (lf 16643981336) (lf 5838675991) (lf 5838675991)) (node (lf 98531217821735768159698950) (lf 105012488011784) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091627) (lf 909801896485978120) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522881) (lf 134152767570012) (lf 3522881) (lf 3522881))) (node (node (lf 6509830161) (lf 963886874261880876) (lf 6509830161) (lf 6509830161)) (node (lf 133605361361107) (lf 105014500917286) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187077582389332) (lf 7231970430594467725324) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3506545))) (node (node (node (lf 10134560903) (lf 927820693310373904) (lf 10134560903) (lf 10134560903)) (node (lf 30240126951443) (lf 1135026961187029044) (lf 30240126951443) (lf 30240126951443)) (node (lf 1567305453124927572) (lf 122609103994954) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 139105067245805) (lf 9003074048749571244070) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7600842263877932630150) (lf 9150548910053085855760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570810925) (lf 131956428636256) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577781959) (lf 122609640112210) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 1044950569250865200) (lf 3375385) (lf 3375385))) (node (node (lf 3959644171) (lf 100059182432300) (lf 3959644171) (lf 3959644171)) (node (lf 15772278987) (lf 765688908842614796) (lf 15772278987) (lf 15772278987)) (node (lf 16175194287) (lf 8707709954294892953608) (lf 16175194287) (lf 16175194287)) (node (lf 3293515) (lf 8707773037675025088580) (lf 3293515) (lf 3293515))) (node (node (lf 12282355879) (lf 1117024657037197356) (lf 12282355879) (lf 12282355879)) (node (lf 64327135158293) (lf 1044957720237375526) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 846758097833033748) (lf 2023543) (lf 2023543)) (lf 3391869))) (node (node (node (lf 79174032212100) (lf 9150368766067990708240) (lf 79174032212100) (lf 79174032212100)) (node (lf 1387172460931489812) (lf 105565599039546) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 12987084341976450695200) (lf 122608163717180) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 7231970447087142141994) (lf 2056431) (lf 2056431))) (node (node (lf 720655664502898824) (lf 116553870049304) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11806492703664705601584) (lf 9150593983432754987092) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 136905372803301) (lf 134155384815708) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244331) (lf 1098979476094484530) (lf 3244331) (lf 3244331))) (node (node (lf 12684894349) (lf 1008906378532012076) (lf 12684894349) (lf 12684894349)) (node (lf 1695823) (lf 118756651819020) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209264) (lf 8559955859918876213260) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3244381) (lf 134154915053660) (lf 3244381) (lf 3244381))) (node (node (lf 1400875) (lf 8855256906177794457646) (lf 1400875) (lf 1400875)) (node (lf 134704470204565) (lf 122610043404330) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150697582724241866934) (lf 1044936278552674324) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1116999919636250640)))) (node (node (node (node (lf 1597573) (lf 15033172035) (lf 1597573) (lf 1597573)) (node (lf 59927477723149) (lf 8265123225404600696878) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798002144061472918) (lf 127550328660016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531562716496056) (lf 765703199339659302) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 9887652990688889487364) (lf 102264245534736) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33539064487979) (lf 136352327729216) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 1062957271447494724) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 14497022000) (lf 3162371) (lf 3162371))) (node (node (lf 29138736029701) (lf 123151745187864) (lf 29138736029701) (lf 29138736029701)) (node (lf 1459221259480481796) (lf 860285394489851912) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 747672308155727880) (lf 15772246187) (lf 15772246187)) (node (lf 3359035) (lf 1062958376059502662) (lf 3359035) (lf 3359035))) (node (node (lf 1564827) (lf 1135012667535654956) (lf 1564827) (lf 1564827)) (node (lf 1974417) (lf 909808494965243924) (lf 1974417) (lf 1974417)) (node (lf 16577880243) (lf 1062926485121531916) (lf 16577880243) (lf 16577880243)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 9663873040) (lf 13221568645) (lf 13221568645)) (node (lf 62125695688749) (lf 1008911876090232884) (lf 62125695688749) (lf 62125695688749)) (node (lf 138003407855819) (lf 122607492628530) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 7231970444888118886438) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301723147) (lf 116557896908816) (lf 5301723147) (lf 5301723147)) (node (lf 9224227824150619963546) (lf 119860995244116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2007269) (lf 118760812568650) (lf 2007269) (lf 2007269)) (node (lf 3178765) (lf 107758314094640) (lf 3178765) (lf 3178765))) (node (node (lf 12282159239) (lf 1117015860944044056) (lf 12282159239) (lf 12282159239)) (node (lf 1035945575865442498) (lf 1044957718224109576) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177957) (lf 1062924286098276360) (lf 16175177957) (lf 16175177957)) (node (lf 3227973) (lf 7453367414664683094076) (lf 3227973) (lf 3227973))) (node (node (lf 1843361) (lf 1117009263874179116) (lf 1843361) (lf 1843361)) (node (lf 133605361344659) (lf 105015709843494) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641320661) (lf 8707745985290935238668) (lf 136905641320661) (lf 136905641320661)) (lf 3309941))) (node (node (node (lf 13355835527) (lf 1080943082922672144) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 8855274924974350483510) (lf 133603213631667) (lf 133603213631667)) (node (lf 1826911) (lf 12819300444) (lf 1826911) (lf 1826911)) (node (lf 139105000128748) (lf 882798990016774186) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 18143082815497) (lf 9150593946049359642640) (lf 18143082815497) (lf 18143082815497)) (node (lf 16980123837) (lf 138554572243056) (lf 16980123837) (lf 16980123837)) (node (lf 1908841) (lf 1099000918718709842) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 127557845188656) (lf 3359007) (lf 3359007))) (node (node (lf 1269899) (lf 113254932578348) (lf 1269899) (lf 1269899)) (node (lf 129207314800843) (lf 122604942131212) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 8707754990291166740488) (lf 16040911023) (lf 16040911023)) (node (lf 3457359) (lf 118760409890884) (lf 3457359) (lf 3457359))) (node (node (lf 15503646887) (lf 837765192095268910) (lf 15503646887) (lf 15503646887)) (node (lf 64327135043605) (lf 1098983323579875366) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 81370034864148) (lf 8121147447) (lf 8121147447)) (lf 3383707))) (node (node (node (lf 2885787659) (lf 864770297587728400) (lf 2885787659) (lf 2885787659)) (node (lf 11437512784544503480342) (lf 116560715481146) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 843877) (lf 1062972120223285308) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 8707746001783609655338) (lf 2023647) (lf 2023647))) (node (node (lf 5570207763) (lf 136347495268376) (lf 5570207763) (lf 5570207763)) (node (lf 106115557171361) (lf 9150593986731289870426) (lf 106115557171361) (lf 106115557171361)) (node (lf 1117024664621465828) (lf 1099005860212703327) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178801) (lf 8707908135768241799218) (lf 3178801) (lf 3178801))) (node (node (lf 103364831690900) (lf 864793387331960876) (lf 103364831690900) (lf 103364831690900)) (node (lf 12322920488879339945998) (lf 1044912086343999500) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194345) (lf 6936723446222775697420) (lf 16175194345) (lf 16175194345)) (lf 3375457)) (node (node (lf 90068884532266470469812234) (lf 9150422825756193669166) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1098997070629994644) (lf 1098983323848310826) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1693419988264583272) (lf 972885281584218132) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 107214061027372)))) (node (node (node (node (lf 1597579) (lf 16644595832) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122137102) (lf 9150593962542034059310) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 136904298930391) (lf 129755190755376) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389615723) (lf 101166210220070) (lf 8389615723) (lf 8389615723))) (node (node (lf 1206988890263601156) (lf 8855274904083629555728) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 94905178124558541550665754) (lf 9298113881832055013440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 1099000917779185732) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 134152767569968) (lf 3227907) (lf 3227907))) (node (node (lf 10182981059645083369476) (lf 12885426200) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1026937276495052932) (lf 860290892048072712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792478765) (lf 765686706665242632) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506491) (lf 118761350168658) (lf 3506491) (lf 3506491))) (node (node (lf 1564815) (lf 14630469676) (lf 1564815) (lf 1564815)) (node (lf 50033618231379) (lf 81370236551188) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 9002812825677532119052) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3260781))) (node (node (node (lf 13221666949) (lf 1116971880478343184) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605713) (lf 15033172020) (lf 35737416605713) (lf 35737416605713)) (node (lf 1126021967331868826) (lf 1098976173398679602) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727732084797) (lf 8707709970787567370278) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 9731956871) (lf 136349106503696) (lf 9731956871) (lf 9731956871)) (node (lf 35738222026797) (lf 138552693194836) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274535) (lf 1044946177043005514) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 909835981346619440) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 864786790262095916) (lf 13745439023113) (lf 13745439023113)) (node (lf 8486466157489704943750) (lf 1099000913752653832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 9002812823478508863496) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 9002893916859104002108) (lf 3162439) (lf 3162439))) (node (node (lf 352291) (lf 1117010363385823276) (lf 352291) (lf 352291)) (node (lf 8929206032956583854226) (lf 1004410480183771174) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641205973) (lf 9003056020057410568204) (lf 136905641205973) (lf 136905641205973)) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 6715398548333900709904) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133053390676114) (lf 131953610063926) (lf 133053390676114) (lf 133053390676114)) (node (lf 778319) (lf 129755191378028) (lf 778319) (lf 778319)) (node (lf 139104597409980) (lf 93464662769706) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 10035244966473436872716) (lf 9298275985030361579536) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 516151) (lf 9298113889528636407886) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 129756868477023) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522847) (lf 129749620588592) (lf 3522847) (lf 3522847))) (node (node (lf 14698111123) (lf 138546787024940) (lf 14698111123) (lf 14698111123)) (node (lf 1663117) (lf 882782499154460684) (lf 1663117) (lf 1663117)) (node (lf 62129856946281) (lf 1062924286098636808) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277139) (lf 1062957271447470148) (lf 3277139) (lf 3277139))) (node (node (lf 1908903) (lf 1008901980485484590) (lf 1908903) (lf 1908903)) (node (lf 134704738771155) (lf 122606955397162) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130791) (lf 8560090972305744085012) (lf 16712130791) (lf 16712130791)) (lf 3539327))) (node (node (node (lf 5033517067) (lf 981863889644191760) (lf 5033517067) (lf 5033517067)) (node (lf 100617327796375) (lf 138550948364346) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 909834889686761540) (lf 942183) (lf 942183)) (node (lf 1827007) (lf 101167015542832) (lf 1827007) (lf 1827007))) (node (node (lf 10403094675) (lf 837765192095219736) (lf 10403094675) (lf 10403094675)) (node (lf 106115624272032) (lf 9298240000213807661152) (lf 106115624272032) (lf 106115624272032)) (node (lf 7315742795) (lf 1099008066416705644) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 891816092660973628) (lf 3162419) (lf 3162419))) (node (node (lf 270359) (lf 1008908577555300396) (lf 270359) (lf 270359)) (node (lf 13893197967) (lf 1062972117002059788) (lf 13893197967) (lf 13893197967)) (node (lf 8255348851) (lf 6936741460621285212172) (lf 8255348851) (lf 8255348851)) (lf 3490145)) (node (node (lf 128654538793098) (lf 8265006131814288850990) (lf 128654538793098) (lf 128654538793098)) (node (lf 12617996332616565440534) (lf 12819300400) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775554777) (lf 9002920916466635718676) (lf 136905775554777) (lf 136905775554777)) (lf 107214597963820))))))
set_option maxRecDepth 524288 in
private def p25923 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4341e0427585be09d27f6c6990e693efe16d8fbe9fc700a418b4fe188ca3e0c010815503453f763928fd98fae1bc27ebc62b0c5212627eac2e3051a0bfa7e9c2e305fd3f2e316865c9f9318c41d7843e9f831cb43bfc7810efd3efe0d882f49e5300e407f80209e3f189c0a8829e8c6f0b9431b8ee98a921a0223ac46108e91f2e2de865a8f3b1674086825c8e7f03040dc80ee82fb163424c85df0b9105ee0bd818902f91be624386f90a551abe13383d701ea047a350c4c100960cb234cc7cb0d5d092612484af1e49114e27f8f18849309246a184b91e161a642298f19060a126c2598f27062e1cdc350879d09fe12dc7948e970ac614943208f228ddb18bc340469980523f82229c45306023f82229cfe10dda09246a1848f09163ba439986990e7e114c7ee83589e2b18b432b4453885e3c8c25b8f291f7e3ba439b86a10ede12dc79484b31e4e19042294ee989360c5a376c4b71e52126c25c8f0b1f823f4c39b86a10d761ccc34c87850dda09246a184b91e160c040438da7004a02447348fd5037e01c400e84b71e52140478a8fd91dd11e4e320852a849309247f04747800a1cca124c2490f26369c0428e69096e3ca424d8fc10e661a6437684b3096e3ca43a385831dd21214240824900e200747938fe31e2b123478a4793896e3ca43a385831dd21214241848108fe0924038801d093612342598fc11e4e1ccc34c86ed0f2639a41078f1583ee0a5412f4793805a3fb47eb82171e011d1e7e98249096e3ca424d84b91e163f0439986990e8e3c6404880871cd2369c016820f1f911d1e27f824909723c2c1808071003a006425b8f2909361d1c3c2834706de3f1c78a84bd090e1e4c0df8f1f1cd23c0432180850a56085c6d34fc7891e122419d4f1f837e07047348fd71dd11e4e1808071003a126c247848d0f321e7434c86a10e8e1cdc1a48313085e0f0c1e58fca8df31e643e487848dc3158c293469d89fe149a124c6e1091e00d401084b31e4e12e478584b71e52126c24587931b4e00b47e38fef01a23c7c39a869d0df207747198e97042a092410c821b03fe39a278fc3011f7a0c6c6f583cb02063c7a7f7c03500dd3f1e2598fc71e4d1e4e2598f271fde3c047f88fc709663c9c25b8f290c861e4c23c4ff19e0212cc79382131d2d1e4e24d87930f353fbe0b88deb09723c2c18084b31e4e12dc794849b1f7a3a5c39a85630f271a743c981dd09c212fc71946e18dc2013c0268c5318aa12e4785802d005e369c6f58fdf82ca05ac0d146e19fbe39a40288e3309723c2c0298f15097a0c0c021849b062e1ccc34c86e1037a122c0ff821903953fb624d83170e661a643c284b31e4e121c7f585830c863ba47eb8f009fbf12e478584b31e4e14040298f15060612dc794849b1fbe3c0410686431fd70c5c7f4c52b1fcf1cdc7f2c7b90f393f7e0288e3309723c2c2598f270a02014c78a81bd0606126c7f18fe51b4e01dc18b87330d321bb47ef81f49fcb013c0268c5318aa05bc0b481a29fc7082474b4fe189723c2a7efc21b1d2d3f3e7e786ec9fbb0dbc1bd8f15097a012419546a38d461ed42d94fd98382126c2c18487097e3f647194fdb8bda04ec1424fd983ba350c74b80d9042a026a7ebc48d0546097a7eac20f1fa712cc7934fd18e8e3f3e3e487329f9312cc793850109723c2c18084af1e4a0c5c39b86a10f3a3f227e6cd4301b23a5a7e5c3bf1e3d3f262938fc78ac63a5a7e2c019002601ba7e1c0e900dd3f0618083131f7f0f447914fbd894e00bc1eb831a9f7717b409d84148d931e943644fb98bfa1a027dbc6d30f021f127dac18d031608bc33a82869f67153c1174fab85be04b42eb82770bf23e9638687d70f7514b6316843e8a5313dc301868088f314b423c85289f4313fc2954f919e0e076c71f40ff81fe03f40d1400781aa001c7c8836700520da475d4f979f561b827c8cf9706ca00946cb400781aa02cc05a80ad000e3eca116c2e904591d062338559070d001e7c88fa1000d1b8e3c884e2800f00a40138dd1004607140148023000e000c244848f180e302c1af8eb109fe0d1c3a4869d0dc61d040008fa51c463abc0b2816b014a017419e8f8303451bae25784b71ec91aae35586ea8e8b1dd43a24f9180463e427d9c0d51f423e5a7d8c7d70f4d3ebe3e48746800b1a6439f4001800a000425f81ca9f5b1cfc7d5c7c90f213ea63e486ec9f4f3e6c3a4475f8d461d7a7d2c00700023e8e25e832a9f4312e401181c49f3f1a743c94f9d89c611fc2d747038d461c0a7cdc69d0e813e6625c81c49f2f00a40128d8c8e031b8c3e587009f2b1d1c3e487989f2300a47c84f938f961b8a3a7c4af097212cc7b1422985d208a2353c6a70e9d3e460e284af09723ae27c7c3eb1f153e363e486e09f170c2418f46ef8f721bba7c4c6870d2214927c3c77d0d871eb43614f858366029c0ba4f83826a04e40104133826e04cc01042fd85c60bf273ac62d02b610fa53ac2d1036a0bf2179c2db05e529ce080825c8b9b01ac03680208b8f173424685c6931f08541038e7492fb263c16482bd12fa25fc222897a931f3e0c53982c3131e11144c84a7394ea11145394f83931629c61618a709f0304042c9825c9eff062c0c981789efb06340ca8178892f0404010849704bd3dee02a805903453de610b8213041a35ea7bbc1b105e1) (q (ReplayFast.packedGroup 6 0x411a83bc12f028d41d60ad84408fa30d3422047a786a2024a0c2c6230fa2150c0f887a71fb21c5c0c2821c8cc7058c31c84408ae319d420b456b8ae2198c2b550738d260bca838c6c50e5941be060822ca0db1a54179506b8a76170432b5069816a0dda833c7ab0add419631684408f631cbc3d85063a0be11c2830c6d30e5906160c282a0a0bf1dfc3d7505d8a9e08b2813c559045940662a3821ea02b1d7c39c50078c9a3ff63da87789ff70b8c17f4ff38e761b6a7f5c1b51fa53f8e026804f03451a9635286da9f6b061c3c646c781be15b436387b09f4702d40704f9d87963742681cd031a6e083c68f4e619b2a3b8c1078e609eef1eac2b64ee98a9e08aa6c2c10d0b3a097a3efc64b09461932113c2e9044d1f7618690148fb70c047f547d9893e3e723ebce011eb91f561088d8488db1a3423647d18d0a3ff23c9c4a30f251f3e01490188f9318ac77447c185c2409a3dcc2db1ff50c6e180831a8f5b0c047f14781805e401a3bac5051fe51d660c78fb48d5f0c0c7d1434b805e1aba17ac2db05e90876170821c83e706fc0f941f7837e07da0fac1bf03e90d1e182834a864f0c0c193432d86060cb213bc2df04ed07360de81cc839306f40e441cb837a072a10fc2e1043d0a76182834684e70b7c139425585ba0a720e0c1c104a91cc616d8f7685e30b6c17842ef85b60bba176c2db05d90c5e180831686270c0418943a5860e0e92194c30306510cae181832a865f0c0c19743a1860e0e821d1c30707450dde22f83768daf1cc436b472f8e621cba390c7310e411c5639887148d8f1cc436341878f02061a391c7810eb11b163c086c48da71e04369400f8e46003a35fc7230d7d1ad639186b48e0b1c8c38246a58eea1a9235ec7750d791eae3d687aa8eaf1eb43ab47618f821d82385c7c10e151d963e087648f6b1f443e747198fa21c62384c7d10e111e263eb87888d531f5c35447638fae1d8a3a9c7d70ea51c5e3eb87168e1b1f5c38647a58f4a1ed23b8c7a50ee1054e3dc81528edf1ee43b7474b8f721d2a37dc7b90df51aee3dc86ba8dbf1f2436f46978f921a5a3adc7c90eb519ae3ef866a8f1f1f64335478d8fba19aa3c5c7db0cd51e263ea866a890f1e2c24347878f12121a3c2c787090d1b7e3c284868dbb1e3c24346db8f1a121a0c3c6dd030d1b6636d81868daf1b7c0c346d58db2061a354c6d7030d054e36a8152801f1aa400746a58d4a003a34fc69f001d1a6e34d800e8d2f1a5c007429f85ba0a7a150c2dd0541100622e840087ff11741ff440388ba100a1bac45f06e90de622f8378868b0c141a24349860a0d221a1c30506850e9e18383a6a08f1164236446b88b211aa18fc1b1208d0c26184831e8a5b118c29642ff83760bfa817c2e5205d40e6187903888df06bc2374fbf8d2a3efa7f8c59d1fe13ef61808fbc9f9306dc23a4fc780a63f1a78fc2dd1e3d1a8618186a09f67118c7e44f8f85d23eca375c4ad1f1d10ee25c86ea84570ba4115423185d208c21c3c467070d0f06231843a86b30c341ac428785ce0a1a144c2e705110ee618783b885730b9415c42b385ca0aca1ddc30f07810cf618783ba86170c2c19e441988ca106220bc465082d1056232841485070b9c141428585ce0a1253ac2e514e90cee185833a866f0c2c19b433986160ce21dfc30f077d104623284108827119420942f985c60be2221c463088510fe231843e887b118c21e444188c6110219fc30b067d40d618790349fff06d47ff4fbb88ca3eea7edc2e71fb5416e25585c4a0b3050c82bc77b0da31f043685055805e0c62829c11f200a0c62828c4930b89413e38987678f021d9a388c7c10e2141362a7857a8b6316c418c87b78e761eda825c1b505f91b2e36587b689a313442648612844f1a0411381a2867f0174269833ea0930324062802086330c0418c504788b21a542364e019c020f3c1e58df69c0338041eb8f50877b0c3c1de504585d203047d94f53879e3d4a81dc1b1207511c622c8470863f00dc18f50438a96152424c50418ef61efe3e087be9edb383c7b083cd1ed940fe3368656877b16741de503d9d7a37741e68ed2877b04341de503b88b21a542368fc105e50ad617282b4a073040c1df503788ca1184213503588c611941dc503389a213343405031861e040c1de502f8c5e0ad2816c501037e083437c502b861e0ef2814c7970d671dd43594fb18616131c19d46f19f621bc2813c0b3043d0ade17282b6a04b0b9431782b6a04705640bc50218a2e024410050138d0616a4325422f85d208ba6dac2e3036a0be26c5c4b7038935fe809901a9af735ec6c28d7f041236d26c2cf79040a36126bdcd7b1b1608346cb498f8422263a80fc4a109c540762ab855309310c561808314a03706fc03b81f69f9f083c7e7501989420c6280bc1db050a076280ac37d06b1404e7d486b6a02319b430b500f805a0c6e252831a9f9f12942808301037e01dc01681f71f9e0c6a39dc7750e75403625b85c48d971dd4365500b80760712804c4b10caa1712803c3011f7a1abc802c73d0d9b1c8c366463b8922124c31d42fb85c606ec17d500383760bf2800c54305c208f4059821c9fff0b5c17e4ffd8a86148c2b64ffb8d120bc2237c4590d2211ba7fcc301094a0c5a7fbcfd70d013fd6185846708ca0cfa7f9c07f03e91bfe3e486fe9fe3) (ReplayFast.packedGroup 6 0x12743704bb385ca0b9c134826317ae2ecc89ec59304b544ee89b818f032e05d289bc4b320152eae85282e705ca27dc5d9803d0ce60ba417181c5091612cc0fe8bd1175644dc89cc65705b144de28c8bd70ce60b945dd865904ca190c89ac297146144ce0f3857aa26301dc04f512f803a0492896c63d0b95448601f9120a257183414951298b22449e25585c8a24b02140fd425384a61b7a891c5f105250cb625e8049065940c625e901e9233101481849178206049248ac917122a111c48c4309896a0fa41845121896a0fba88fc5912071287e2a18a1ea23b0b7431187889457447451982c11455447616282cb14dd446e3868724a2331a4c0d6824521010ed6249833b076a106288bc4f50af5165e2cd8596a15b02ec85651158cea15ea3abc1af016a1d5c2385113815206cc0bc5111808e00a40348fed0629443e0b18639087d209e3438826a0e341c417a510d8d0e111c823510b8bb604c413b51098372441e1488fd2a20b29d48445103825e1754200478f8e221c6a38cc7190f1d440623890ff0e2a1e0a794c0851e5117ce2eb85f2a1ff04b42eb8276a1fb04ec20c50fb8c421bca87cc5d50be943de096812f12d543d609690f0a1e7042c08381a2a1e31a34846c1ab211943be0d490ed85961ee2875c2e502b2068a874c159056d0d4e0ad83530881439e225903aa1cb422c0aa8020a1a3073c11847b7894e0c5c3db85ae8f4f055c06387a6a17b04c4872507d857e07c483e506d82da03fa150c1f1057e189c0a8906d05421c6439350b5810a409283cd0d1062d409628681fea0470b548125007836241b2800c159205d3ece0db90228c9b189c3264f879f0e037a6c9cdd702e2364a361c6c301bd3d1e1d484149197232c0af82589e3f12c42e24ea7808e0732333c5590ccd232e3ce88cb04b53a16246900a9ca314541004a1f847a15b2087c10f152d232e2cd843e8fa700cc037477d9fc601ba3abc3770eae1df20aac155024205d2087c63d1486043c2e38a1f11b6232c2d687d305a2400c46b844b1e8d1f4e45087d3107d2bde1268f1e8fa7188c2d686850236216429186490fa62a16385826e94d7112c0d58826943f29d450f481f8262207a50fc10f1fa618f42e38a4315aa0a2c4d282430a462af42d68ee11dce0d9475e83c51da61e748038e8a93ef040412c49378276105a413d0471ffa192a087c10f117d207e22e82dd0bb6093417fc275030b1c54335410f821e0e247e4841b05c60bfc80182d115aa209c4d2881f1416061453e481f821e400c16882e305fe207c0ca815703b6422249ac3bb07e9207e171810f05fe3f2420d838915aa400c4d2852305a2209c3428461211624d440f812102ea02544978ab1034e42f240fc937103e412249bc1a3027a00640e89088926b0b8c087828b05fd209e521824313063a1447b89ad051627140d380b512e6054449a410f821e22fa379c68720f111be0e8822e821f2b542378fd30de629d4087471da09208ba087cfd30d0a272c29189cb04862a141718a43051624dc535824d025a1c7457b8fb31d12209c0ad810e904f272c5428a1f03e2424c728410fa116209c087471d9396090c5428f1f0e361c7438887ab216a09d2379c447134a090c29186f305a2408c1b48eaa8de72694565815b1d4e422c8008243035e1a14171828b0de6439c4fb90a308e1439e121818514154006187830d08793a9e0ad8121076205d41af843c9d0b056c845880905c608f44a5828b021f3ecc3798121076210f421f810f204219bc0cd822c8de7118c82481a30de619bc2a990e30042080402c82288de708b4117902103a210f41d4813c8ccf0334117464d83e2400433382a088df11bc873864d0de63a9a326c68505a2272c54282430a46188c32687cd0e2e0a2c5428a4314d6093478f8e851f662bda873c9cb04863a62237c46f134943962ed8274a1c70d540b08440a1c3090c4d2500794fa0934530493588b60b741268f1f0e3e061c096813112693dde1458fd28de7090c4e546678e321bca237c52304861a1c23790070efa199c7bb50df9f3e1e1286dc1cf045608a433a90daa1370de41bb84bd21360d2286ec1cf045e436e0cd82869f67096c12c81091f654366269805d0615409e0669026a1af0c5c86ac09b21a71afc39e50d189c6433e7cf8734a19b01840e384d703d942ae17290aaa19700cc7f18020a193133c18543ef87de3e2a863c1010249431624584950b91430e257900aa18300d485fc4b303890ffe097847107fe1d943bd50bd8a8242ee05a86c6a1731d8c3bb84709fc305540ab85cc814f029c7f050b782aa055c01046d982b605e2361c6c30db140960ac9024a16b19a42b650b382aa04840bb505788e2415c0a450a38a8602cc3bb877d1fb21b0c3d590012146037a858c6bf0f4542be2f28680a15b151c1bb50ab8c660ad42cbc5970d0142a62a3821ca14f06d481150a5807a362a851c20f0ad9428601e81c4a13f1cb484ec77f08e1426e35386daa133014c03750978166150c36350958d0e411a849c50d03f942463da8726a11f18b43e8c15b0fa1418e831856ca11b11c482b8146a11702ac0918174a00f1a44803846ea11308a411785530401421e0998286a10b02ec1bc50698a8241a2841c23901664206179907101bd41fe3d8856ca0fb054431382a0a0f7049c0d15079a00e))) (q (ReplayFast.packedGroup 6 0x306c10a88f8926733a48d18cf90322066463981790c8a44dc67a88f90426306a48ac19119d2468c0cc811102ea33e41ea891504ce30ec89b900b234e33d425c864107ea24ca48ac46108c624528d1c671032206648d191a90cae46ae89b8174a353468c8ccc191033212dc8cc51a788ca118c8bf51a585120a4a8d1c671234345e48cfd0a50cad1b2e36585b2a33b10ac66e519b896e42940c881992333402c0ba51978c2610aa854c0bb2151465629c839aa32703bc1cd51918ade411a8c7c5390af5419e07b85810d49417e83382f48adf417c2b7518d8c4e1c6457b518b8d260bba833d0670e55457e1b48cf4a1771cf435a90bb22bd462608183baa30b11942319184a30f164481a518582060cf28c1c73d23031b341a5517f861e3fc25b2c4e116ca019a8bec46108ca45ee2f8842aa1771cd47cf873d0d6a1ccc00284bd197e012427080670a82090c0d390baa2f312cc850516f80a60ce28b4c63902c60ada8aec5890c4607028aac4590896169c2369151a08217d28a7c47301da0e6a8a3d0cf09c144fe02581ca85ff175c17f513d89020e9a87ed10f06b1406e03c809a9f4f01d434b4e85885a17842124cf1897e011c0e5429d80f20a7265fc4bd00920caa14ec4ff053932ae280820f203532863178658993712fc7534c5f897a138a625c5ed21f92fae16a8fb2979b1bec3724bbb8d1e0bc45c0cb4d0be92dee25585910c12172207dc0fb0b160e9a5bac4b10b952da600581c096cb08f40e54b618582254a5acc60d0b912d4e30685c6969b1cbc3e34b41a03e1e5c59cc73b06251c160e087050db92cae34782f4964f10c41d346ab8d561cf258dcbcd0dd12c2659c87a10a55080e17282e7166a096c246820320162e02101c2e505ce096c2468b270406402c5a0420385ca0b9c12c825b091a1254174801d040615f458d8b2b1612402c5ae4b0987ae402c1808051037a2d645a681e503ce14045848b750f9e12fc7f94b1b966a2d8458d8b5316f60b941738e8504b52d4e1808bbb00a22e1c89b8b69169a0f2c5ac81e503ce2c245ba8b53008e1f3c25f821b0e663e340e54b2b9656129c2518b1b96362d72595c2e505ce2cac252913d16c32e0489b8cfa96731cec7de4b3585ca0b9c89e4b2b8496326a593c2e505ce27da590c5010f251e5603c85050f292c3603c879588620d22150c233054101468bc8b0d00a2312c3ca8b7503ba009459a4795961a07740288c4b16722c3489f8b21004a2d840ed84bd16a62fac3ca8fe51f4e140427f8b6496432c340288c4b16422c240ed913f164e0c4459c851922f219f40cf818f01de15ec589856319421e547f28fa709fe2caa625c051189600a462f8b0c9673014458681dd19562ce41b28b21964200a40128b5c96432c840168b0896732dec0128b3899570d9c5868b1b0052317e0ed916e96370da464a405196360144625cb0d06ce45a2500c235047e280258dc05122f22c3489f8c4b03ba2c6c6478cab166a30646788b750092036410a835b197e01e404d8c0d8d721a640334b1b8cfa45e4586857b033e063c0ee80ef03b6317c58d850109fe2d948a38bdd229e30328a3c56316552d965a6914f16c92cae58681dd228e0364590835b1655451e0ed915522ba30b258dcb0d03b62c6c5ff8fa7893a2c342b18527041208548928b4c994312f45f5c49d22a12c6e58681db03ba44fc3d0879b0d7a3e7c7d38b1b17fe12742b1821518b62c3489f8b2717d603648a7809b00f232827d3c49d16a62d842b18c5b897a138258dc7a10d7a2c340ed8077041e026c5ff81db03ba036458d4c4b80a20d948b48b0c96233e9c14e4051961a07741889179161a316c6258b351626014418b87330e7a1cd47d486bf1f3e13842b18b39170e0d741b48b1116562c24282807f040e026c11e81f498972c34188917918b61eb439e86b50e6a3e7c8a38c4aa2d708f4122890098972c3489f81db1895451e586831122f2316c1b49147227e076c8b5517983be2c328bbc591205545d625583e91f1545ce30484f6a2e300a418c8fed00cd457617282e71106227c12688909897312c5ff8b59009245728b7c1dd163545b649c823912a545ae62f8c4b097a4542892c2e505ce0ba40fe912503f5316e0ed8c5b094245a60ed8c44a2cf1c4436a516581d21f4a8b1c12f21f245867db814293fb091411e89fca2bf0124034515d81b2019a8adc4950b8945662c8810307ce40aa8abc011003604928aac2e505ce0ba412d82590926006c0ec4c9b85ca0b9c64d913d1865454e03b809aa2a345345ff4051a27e0b9c17484bb097a07640288b268d8f090c363514f85ca0ba428b8091040545362b184e0a297437c27151498a021b7a84ec50505391c4e84e8712a28f076c62d514588be02ec0c351439f361a6a89fc2e705d244ee269805d03b14496248801903b10c9e25e8326a1271014029830a97a301fc2828348979b1cec18c4bbb85ca0b9c086859d04c11bae01f86ea976f0da42bd4bb385ca0ba48924baf80822eae25c8f8a970f0b941749092961b19f45d58b8722762f445868bbb17662ebc1098bb7179a15ec2b1895c976f079c5db4b0d975644ec89f8b0d168f19cc80584b70cad2c365d7913b17a219f40cf818f168e08545db81e503ce2c340778bcd0af603642b18856a28328e411c89e0a27f0b9417182d897af) (q (ReplayFast.packedGroup 6 0x2fb419f8bac890719042d7436b8dc200fc05c849d037e19fc241847f0afa324c37c8c8506d61b8a37cc47f093a00b483c467f97f21b8401f80b9093a19c433b867f0cae184437c8cdd15d630ea37cc501041e06fc24e8ca5191a327c32088290df119fe28081bf093a19fc6498c41195612fc25e8aee8cff14040df849d07fa19fc33d81a1033a19dc2318467092612542c8859306b200647fa8c41195612fc25e8ce099570c0428081bf093a1e147cf901e98833214652830722952fe610781bf007e02e424e83fd237a2fe46748c41190a0c1c1b587991972302a620c0b9007e46f45fc8ce9093a32ac66e857d214a335c1e2858b1f9e310414a836099d302e425f84bd214a32ca670cbc1045a405a66ec02d0602140410781bf0f0e334635d9130995742946774bf98a0206fc24e8bf906022e5461d8ccf079616047f9900e97f3140410781bf093a32146528bf919191b8601f917d0dc12fe6183864117df160437c46e187fa1b845f78c8919b62e5618083d116423f9c80746e181720ff4852849d193e2fe40168317041e140439b8fe50dc230aa01fd121007e0fac671803f07d60ff45f7803f07d646cc05c8ccb0b020c1c280820f037e127462a8cdb03b619045e384bf0df10fbe05c8ba7007a2e5424d84a1093e32641f78cfe972b13745ca802d06b632625cac0b9174e2e5418b8c99186b12e48504b958e6a3e7c5ca84e322fa33825cac46508ce12fc25e8b9486d714047d486df1956162c2c08295186a0dac64f4cb999322fa428086e0995f0c6462ed0d3013d2eae25080d921ad00fe01f8baa890b121439a4b95995e0cfc5ea4b898a1a080218fc1b10d2a0bd47e0831e89bb02540c8819909ba05d248ac46508ce12fc25e8b89067e2e52353c46508c60f748da44dd89ba317448a8cb919a21a9c8d986770c22118c66584311595334662e84dd122a32e48d980b919a23374671849f199616041e180b919ea2bbc25f8ce899eb12f4674c00d09fe0d946704cdd99c619c42318ccb078e10c41b28657236e3382668c5f107d640da65cccb90d4f0fac8d7400d88620c14586874d0d4e1d7c36d800d074d32962328467097e12f463ecbbf067e31f2577c46508ce2f1c19f8ca495d700b4250846108c611fc25f84bd196633441e883f106322bac5778739088e46b2668c02d08ca119c8c283c306321ce43d285af0c82334419f9179195d33468bc8bd4996711942338bdb067e32ca649c46508c6462262ecc5d19262452660c46108ca10aa649c3eb19b531768d78cda9877119423384bf097a2fd65e5833f19512e8e8d78c8896f3143429e4915812a45e41b6476988c22ae226ec095032206648528174890b3e7c26e447b8dc22e321b5c59306c3040412f40b981720dac48a8c3b192612145bc802d23620f0c05c8ce919ba0f7c66880f708f60c64399873d1f5e1d6c35f83a70ed212045fa8b0d06c111ee8d880b9122a121466e83df19a203dc61d8c9316f200b41e1847b18ba0e9a48ac91519d12cde25b86d6922b245405c846508c610c4668859107762c1e00a8d8a922b30ec649848516f200b48d883c301721194231846719820ff45fa8077160e33442c883bb003a0c541ac873d0a161afc48a4b07998212145bc83fd17ea01dc61d8c93005a46c41e183150e661cf435f8769174645e448accf5041e027a3b4c48516f201dc0df8c3b192600b418080b9122a03dc89880990d2e083c0318cf5166e12c436bc03503891616107913121a60c6a242d1b10172337467483df19a20d7c660843106be330461d8c93017246c466e83ed174600bc1e183150e661d6c7d7891519f204bc1ef8cd101ee0c04583846108ae118c1d38481090a16148df80b7069201f47c484030ed22b1c0d586d69f1346c41e180b919ba0f7c6688c3b19260fb45d1802f19d20c54399875b01ee0e9c24283010e7a33e48df8325001e161c23d8481122a2c1c22b807d22be0dc639b8fe50e721dc422781ab1f120dc28dfd1b1078602e466e83df19a230ec64983ed174600bc18a87330eb603dc1d384811f5e0d0c8df4cf999f246fe1af8cc0a3031efc3c54cf99876324c05c91b119ba0fb45d1802f19d20f7c66880f7078610c41d18c5d8ebe1ce418a4c3ba36202e41f48cdc86d742945d1436187fa3302195c04b09820caa05cccf90ce2118c05c8c931876337467491b107ba33441b0836b198233d432b84310c822b3261dc0b9192606440cc8cdd235e0fac0ba40b999f230ec1e180b8987730ec62e802903ca2cda61dccf9094e0c6439c87a5187616048c085af19f233a432091bea33b083c89851818be21184232919c987733e425383190e7a11942318cd1061e3fc461d91811746040c1dd848d214146fe8d58cf4a37b0f848c251bb9fa20c6a8dcc4ff0eba1d7c3a587390692000c18d40b987ae0f2c05c8ba2a36f190457651b5867a40d400a848d1f1545be232846722dd46ce1f291849643083c5904fb5892a0eea1fec46308ce0fee048851706b10dce2c9825e86e30ff41fd837306e23ed28d8ccdd235f118423284248173461466840b7816e02e434b51ad8f4a16ba48ad19b122946ae0c88199235345e48d551a3896e402a639c50d040224ce00981c4922b33a467c8915174624cc320917919e9306e15182d8926724cc48a8ba322f233d48d1817116f2) (ReplayFast.packedGroup 6 0x19047204fdd9aa219046a54fc393a23f0c4ae82cb14ea264a7e7c7bb0be93e2661184bf1f113f0e4e889810582412c4c94b658052308c02387330e7a1cd47c686b51f3e2d927ccc23d09c13e268678cb8975700b45d54e75894241e267cc1ab20ad11be064846e99eb08f484b4ce98486428a671c1ad21011f7628787dc8f8306b43e044838946120a670c02d062d33763419154997312748a64cb3888e43ea535c68714d532ae0d69082978b130c5e245b1879216c2652c4a120a91bb617286ec994700b418c4c93894a3e825dfc2e1228911b622c846c826f04dc5df491987c22462644c1b70db131f6180900e8f9f0c043e74775837e1dd2398c6950e6131e61f3911e98df10847e44bcf88c639d2006c00d179d310616c8c3b82b20ae2615c0172085308e25087ac980b12e48054c01894e0c625fcc033024924de2f68936898b130c262868097df175c13a4bed895e07b25f4c085010208b25efc3a917b7056c21f43b58c620ed25eac193031605d21dac15b076610fa09ac01b026a0ed25e3c50f06b12f1628384a909312f0e265833a9783015c0d14bbf83aa0a1a3e0c23905da3f743e04bb9836602fc0d14bb5848609144c34bb1897e072a5d6c59704bd2e8e23380c303452e360d48142971704c42ed824d0802413c85e4b858ede1d725bfc1a70356235a5adc55109312d6605a854106f12d5e0dd8474969702141004b458cde195a594c1af22192c9e34690f896071e0c3978fbe95d71a340d590b9220516c607b8b268b0f16441dd437186e200340ed8c548903164c2e243a380623f0a1b8c3a306e200340ed8c4887470fa48d7437186e200341d181db16b50e8e41484a109ae00fc0158aeb06321cd47cf917d09c50dc61b8800d03b644dc63143719652128441484d7010e2bac01783190e6a3e7c27085631801003626b8087179600341b88bda801b16c45e2800d177e12842c08aeb09ae2d5c18c87330eb62d641d383a3178610c45e543a395d60cfc0068bbf09ae2d5c25083190e660c0c414846308ce0ff45d681bf07de1b7c5ea84f909662e121b8caeb067e00345df84d716ae128418c873d0d7e1b34399875b1f5e16c45e28b591606115c5a28b4b178610c41d183a70902161c1a4834300fa0da45ea837102392d2e57585b1178a003426b8bbf16ae128418c87331f5e1d6c39e86bf06be2d165ac846308ce2d2c5a284b116fe2f0c2858b8592660d625bfc431227a2c325a2cb4b17aa0db41fe919d175900362d88bc515d62f1c4148b4507d22f6c5e5849f0b020d9c5a5835b06ca2f0c5ea84ff00192d168d78bc68b632bac5e384d70d4e2efc2508b570d4e2efc2328463061e3fc45da84610b620f7c5ed82670b062d122d8c6a7177e1194231830f1fe22ed42308423230e40d42f88bdb0afa099c2d84b5988ca118c07b80f5178a45fc5da4b57805e021a575ca1b09ae2d5c5758b5907ae076c5ed4b5983b62efa575c3c316b22bac6444b5987860f5c5758ce296af2d5c1e19187178a076c6284b5794360f0c1e68ba296a312dc5ac4aef87aa338a575c46108ca19dc309842694370f0c5d7433f867e24560208f98867f119448a8301067e0f0c5758a1b0f9e1cd47cf846115de2d442154b45a2f616c219fc4d7010e2d145d7833f12292d165d7891515de0c045758a1b0f9e1cd47cf882908c211945a2842696a320a45a2c5f1203d2ca63068cc0922b11942338c7c867f0f5c1e68cb3230e0cfa414c829097a12fc25d81db122a2f02587c111010d2bee39b8fe50a4920a625f84bd10510cfe2328467178a0cfc6514aeba2de07745e04a1b88ca119c594833f161d24562328467066d20a62328467189a0cfc5dc47db9f1a1ab237cc04709c63e5c0e546e3810a07fa370c60d07da40da33fd0df09c111ee00286a087df06fc24e9148810f19c41f7847b233e11ec1f7803f010e429433f8b8519fe33bc323817118f119fe33f86410c8a2dfc0b88c768cff2dcc676864302e231ba043c47b07de00fc04344dd8286418417840878cf615ec05c8087180213742b18c6289bb31640c88fd30cf60684230846313a22bec57f8aa5088a31541198af3237a0fac512867f07fa08b2043c03d1b1619ec0d081db214208bc24d848b091a12e40f28c93010e33b460a8cef179632345998ccf0ac6011c1e589d1144a08d48b84087834219ec11784dd010e30aa26ec1a10cf608bc0438b571846302c5d88c1102e2029418084bf0b0230140ff902d17bd021e231846709ba19fc1fe8359010e2dfc5a885630412274233fc19106da16bc0b880a90ac60bf44e888dd047e2a922d7ccc50862335226ec9c715f608dc50d447b97420fbc5d3847b175219043388657007e2d140548ba7017219ec0d08191171a15ec2b189d111ba08fc11a8aa5144a3f4c0ed822e88f700fc8d18b4487df00fc8bc9137168900fe26e835d007e13741fe8b8b07de2e8423d8ba9172a19fa23dc0b907de00fc26e83fd17162e7423d85af0cff0d6c5c945af896e14041078915093a16ba23dcba10a02083c48a849d078619fc5d483df07d22e6c5c98307201e1cdc7f2847a8cff140410781bf172a19045c983dd17360c1c5f745af805a33743ed857d225900fe1f7803f09b90dae867901e807f00fc05c83fd0dc20dac5f4802d093a119423383170e6a3e7c83c9031097e)))) (q (q (ReplayFast.packedGroup 6 0x25644dc85a9136d2e8e0f281db057612dc5a28ba3134e0abe08785a912a906960f281db096e12e40d282af1b823fcc79c4dc18cde392410c80431b82091442285cd10b137063378953132a17362d48dc0855f07940ed848b09120abc7f9855b01863fc2157c4b7095e19d430884b90cde392410c8559008617346e041a58002070c0ed81a5055e3bac79cc9410476261a720c2d901463902775c48f091619ec15b80c116960214720c16f21d604cc14942af83ca076c25b82bb1c8205bc5d182af108a16a442c42af848a0abc0874ba3896e12e424d8b659ece393c5b28d66834b000425b848b091219bc14781a50ab6392432b848d091619f433782d902b205bc5d180a303fe352e6a582b89c93392411e823b1095392649f82451085069625b81a5015239063378dc18cae35864cb8d49848a216a0d2c49b096e076c0f285f1043206942ac84af0cea184405485cc916743cc1dd45cd8b9a1be6210839a8b9b173412288450b5a21422e6c9530b5a262a0d2ce4f1ace12fc37c40439ece393c6e08d6701b23472000c001008606942e68213116517360008043034a1732552c13b039e0a1a2e6c66f0cea12dc25786590c2617344e889cf154a12dc72445cd896e12bc6da848f0cde22cc6b08997047609144af8d491e66253442d826904ca37bc77590e90202088c0fc85cd17d9358625b84af11662a963218f32916712bc78241a5896e069235dc48b091219f46a880ef174603042ad40a18d761b9204ec5d70bf1000e0508003013917ce2eb8184844b00a445941a58cde196424d84b9095e076c0f281a504263d2c79d8e3d1a9a00a4023904b0be60894552823f1165089610982249167019c389cfed0f5917ce10982151b660904121852311650696337865903ca3ce46b085650be6190c4af82651c820a4480182fd0516274c47c89cd034a25d4096871317dd17ce2b28f3903ca3cfc720829120060bf414589d3139a06944ba85f31e8741042384e41932e08ec1228e411e6e216a7a0c1b3015203ba79fc4af1e72191c7b94f39895e269c7a582258c823d0a021c001096e010c2578f308087000411280429c5f46042fc42b7818208a2157c5a912a508963378659095e3dd41128211055e36f4120824320960adc459c0a911650ade16780a910ed089625781e503b6123433e866f0cf635848258d491c5e08ec1228e41056e089479c895f10b609a41328e111dee05640d98a7304f2068a79cc2cb108a3cde0548ff2856f0adc0ca82289c8324e4165894c9c5f265c4a9826904ca16a47088ef7132a0a3c53945698f5615a2021c4af1e91000672080431e6e12e41048213042a158c245849b1dfa3684733808503fe086411180011c5d3cde25b8f36929308e44a44f378ac6135c33786750cb2184c4e889cf1ac2158c724c95d0b523c22720c4b71c82010c33786591b6a3c1c1578241146639161678a989c83010c25b866f0cb236d47838d5f92aa261c16589a69a9335244bbc97705960af44c2497792ee0b144cb4d578b5a16ac4e94d51831206540774d4b820a09726a4c95f12a20b0482589529a3b00a4689c04719e22bee3ed80668f2f014c19d4001897e13843c887971f1a1cec000831683831bfc0e045678b0603d40e040439a26010c10a82130412126c25c84b703b607942b38daf1aee2d9468345678ac6122c24d835f0ace2bec6a38f3f1e723cdc737864109fe021429281ff0f32086459ccf8d19e12bee2b1848b09362d946a88d491a963f7469083d109fe021429281ff0f321e8410c8f8d0e76000418d45679c6e34647208e39184613fc57d40439a26126c33784b9096e076c0f286591e82084415780431b6e35e480f8d0a855f0abc16782cd209628e2157ca550592412c5524043893612e40f28f41040a084433784b70cb2070c0ed848b0482159c12182371a3a010c7af8f671cee19140428b4b055e221451d80eb05f90abe247848d0cfa19ec13282691de237ec1578a7302020a2c13c8021177222ca021c48b0936407c6b38d251abe0f4404281ff0ab2010c59c86e880872ec4021804b1786355a68ec48b0936393c68e8e431c3639241e88c230052021485d917103fe3914021855917853d0679e8f9116ca353a689cf411a26158c6b04f99805a3e268a383169ac319bc25b86591f85344e6898d611e813d861c6855a9ac319bc25c84b703b6079432c8d609c970e045e14b65897e2d926b0c48b09120db41be855b04323e646b08db71aaa3d7c7b380d90c8a3fcc42d4d61897e358461186ab19e13586246849b1fea342c8078d671abe257c1e88265194634f43998a731f1a09c40e44d139e8219bc1b3865d1a26158c4e886430c8e12dc0ed81e51ec2392c7c48d609a2719bc32e8f41091a12dc0ed81e51f860d9c7cc9035203e403c6b3895f04d20994689902d1a7940d67af8f670c8a257c13482651bf63bc4816ca730516265c12280a910b5407e023802918461ccc39e8f8d0d6a33c411e80669f33393c7248645134d3d067a08f4d8ac6268a7a0c4b91e813d1625f84e09e83126c79e8f45096e07947c88f4d1a9e12fc1e88c23008e1ccc39a91711f1a3e7c7cc8cf11762353c0258f411f8f0e047e3500f9ace19146af4ff59a16359c6aa8d13005a0f5c7de82690e7a1b3435f811f0016027a7f9c0c11fe306cc0774e419c76) (q (ReplayFast.packedGroup 6 0x6ac3fc484b940222bc119886c90931fec1458291117a2b545678a5f125a29040d787f98bae04b434687f88ff722f411f8a948ff311c43bd87458da21c443df87448fc3188c40f47c390e620bc4408a430f7b04b42eb90f50d2206ac238877b0da21c443df814321fe17e40138d128e8b2fbc0a182670be91bee02181db0e8a384411b82430df51d3e1268bee8df712bc25b84b910f219bc45f86fb0cae230237dc5230b521bec6b38e4f1a3a3d9a3a2c291008609041218e1111491c1608d85ab04dd1bee29185a91ee91aee34185a90be9173634681ab08e115a688e87ba8acb3f9c18d443b8dd21d1435042af83962f3412341a5891a06946cd429b81fe432a135c1b1163507ce1c0805d067507265da884c81ab03544ca40dba1fe446c17840d58476252a061c2a9011a4222021c043134502de0d48b1a808702dc7f580b7008615a425784b70972030c06a80d112aa3ccc78785ab015236a463e873d0d7e000a06ac4af096e19d430989a4818712bc25b86750c2619bc1c28d9d04d63cca05bc0430ad2000406180b705ee079414881c303b6255435d84af096e122c244838d0ab6123c245867d0cf6030415b81711696021415182a90876068c1ca8f83085502de145829105ee07940ed84af096e12e43378985016e359468d80db01aa238a06dc1bd1aa60c04246848b0936122406d85ab0b5207cc6848c7d0e661ce439b8f8d0ee23f94649852b1ab211f4280837d1a46156c04882190fba07246ae842f21ea11320f9c1711c6a34441338d3a81b7159429f8845129e0abc0d3855912ae02d414d40b7816e23aa06ac5ab0b5223bc83588f8816f0bdc148828b130a0bac2b284af096e123424d80d5016e036c0f9838f96ca21320f9c4af096e12e410c8db91ee23d6406c85ab18fa091c37d873681b70aec1c787c50f761ef43bf86d30e1a1c240f9826f0b5616a42e680db05ae216a2e6c471028604bc096896b12de106c4b441f3827e07cc06c88470b9a2fba0f9c1111b7e1d3c2d4826704b62fbc1698974816f12bc246853f02e238d438280b709161b8c2b284af096e0e3c3e287bb0da61c340f9823d108e04b47d58bef0286086c1338e7c83e707cc42140b7895e1c1429f82190ab202da382c0db0282211c6ef85cd849a0b44424443b9ee238241338ef4816f0bac2b2838f0f8a1b4c39181f30fc61f844238247109e04b47d586f70286011c7c680270226072c05b84c106f107ce1c787c50da61eec031806512ca1c3425784b70916126c16f85d7025a3eac0a18bef037a046c0898267049a10ec67b830106321e2439984fd1f521a5c0f980711cfa0b44100438f8bf2175c4b240d58aca14fc3fd87f9108a253c15780d501b615644ab829b88be04b42eb82df0bf23eac3e287bb0da61c8c0c3870d0f12050c5ac80f317de13f42c484c105361c12135c5ab0b522eac8358d608187000402181c303ca12dc6a585f104d6030c474823b1c9a2382061c26b000212dc02181e50386352c2f882bb091612244c3823b0352030c7f9855b071e2c6c4a340c3891e122c244866f0cf61f0c2ad80c30b9909ae00084b7008615a40ed81e50386352c2f88e410aca12e46b185f1057619d4149884b03520bc439486d10e16214c77b826b04960a2409381429def044408d83f71755214e17887290f7e091458d85fb0bf221542d585d51756106c429484b976a212a720cd9d12a608ec72689389a97159425784b7057639046a54e4d8f863fca720c1e51c2302a46cdc1b30d7535be82c84709a9719d41c28d9d0c220a3c6a58d6391d209144154d4b976a212c42381a916360bc409688550e52108436888510236050a3a7cdbf1ade099c6cd45699e9a010e257800100863cc44d1856901a212bc0f28d6303b63934023874f093608923e1c48f0cde19ec06085cd8cae39022b4c4af03ca358c0ed8e4d008e12dc7ba874f0576123424d866f0ad236f406c88450b9a0a4442c85a90cae216a2e6cf75109617341c285ab22e11736349828f108e20ac09681a905e21ca43688b8d07ae45c22b4cf750a7e173417b8291051605c470889850d1638d477b82671a9615a43e14e3585a2096a6a5c09d129d17367ba866f1a960e142e68d9d908a09144a94d4b9c9215647ba86750c2205c470883d70df22eae428824513151aee35d8ba3833603ba021c04313452c6e34a909f0e61089e8148066808712bc25b84b90002126c33a80430c262eac6a2822703ba25544d289871f8e03a411d8f171b563c4479a8e35009600b42d58b1b1761089e5d58d45044e3ce45f684b904462e8a113c4b7175635142468bed1e7219bc1134d4583723f4a69ec4bf1ce92eae7f584b7095e19d4309866f0cae0e146b08987048a21142d48f3497473c446a28e6b1b5601dc5d54385932a091442c4227839e195c0d2c2230cde19ec33a82d902b205bc6a5822680870004245848903ca069417b8ba300861cfc07783850ab52d9611e8940930b0bac15d82d71e7d010e145829105ee0bac0f281db096e12e415d849b168a3cfc02182af16ca16a44a6823d10b50abe49c823d1089010e15d82eb096e2d1479f84b9091a086402182af0b52216c168897504b626141268d3d01b2367279fc10f13a50abe157895e974700040d2829105ee0bac5d181db091612247b0848b056e3bae1688b4a9b83) (ReplayFast.packedGroup 6 0x14fc47688e5105623c416f81310bae06bc05a84710eae1dec3bb83410eca1e243548401086a052c1ce844311e5192635181ab0d2211c43bd87bf0eb2154c2ab8219000219242eb8ddf0ff217d421d87fd0b4217ec24c46498d2206ac87b8d6f08e21dec3df896b129e175487c85f904d2158c324475985163ddc0e787588d471a8c4abc1b5220d202600881c48d4726942f889a1154a19d435182eb0ab2086447588090f871a2c0d584710eee1d4c3e148479bbe43d4866809c8f87211c3fc895716b21f0a423c84716b2259a552c9a107f2086421d868b0cea1a8c4758ddf12c9202669d8d448d63202424c46a385162a922fdc5db026219bc33a87650e2217ea330c5b90cb518fe7d5877b0f7e1ddc22c812f0baa198487c8d6f0bf21e24358849f0c7e09a435150cf825e2bac87c83cf1add42ee2c886108cc306ac7d5877b0eca1b442ea812f080643c40a18325004e019a2fdc401217a0e74125859e8bef17ec33085f6a17342e41198864a17327ec11a88a4a147216411c894aa06b250411c884c9fe73fcc42a49ffa06a08d44ff509f82b60efa84bc0cf034511ae2d4868d08d5420e34685d70bea1f143dd877f0e461c34238818102fe0de43ed827690cb219411f89fa8e33093438c4fe58bae3f92840c5ab1b8111ae23590798ef61de43df87b50bea1994809506b85aa196282cc08903fd415e56c8abf0b56291282ac1930831289e5108a2713c61fe44f8504f8b5a290a81bc7bf0f6a3d662d48f58a03f0f7420c489d8b52169c4ac4001913a0e5c00044b9897212dc7b3500f835633742d3866514d52276807889d000221342a7901ea06b22b4816c23310d540a641682331069407e452823310c9403e44e80010a9e403c80f4943931208e44a1501f930e08e44a0500f847e08d44fd4ff5929a08e44cb4fed9fe623847f680b7130d2386470823911d13fce4c88239128d3fb616589869fcb44747e74fc7a2c217d268dc2a303f9227668d88791a36227441b4f918bae447244ecd1b000213c47e3889d117e12dc7a5489d87260b842a6853f14ea3ffc0da8fd305163f74461888f113a236422f812d0bae3e427eec7f911113f1e000854f1a3621927e1c45b1ee53ede4f6824d13e5346e00083931a3608d42a781b51fa6441c1458bcc9f571a3423842738e1a09ca68dcd1b11d53e5e34189ab12fe25bc17fc45f0c46093409682fe84e71c5c139821b04a9346e0008955072626840da8fd3220e0a2c68d89a495ff04ec1444a838bae0b7c29f8a751ffe2a0c57f8f91849a188c3418185830a2fba021c53f14ea3ffc44e88d90c4644742d480428c9306ac3fc84710ef21ed453a8fff12c225d42d486230c913dce16f918c939f236c4e748d591aa27227afc237048621723a7cf5f046a27bc3a789f49ebf224444f874f825a1d3a7acc6490cca17d246ac8d5046a28727a6c95b0b5227327a5c6750522184a79fc237048621ba08bc803022d3cc611b824310bd0e3e1c78ef7846e090c4324ef59dea090c11e89469deb21ac11b88549cfb438445f4189831210fa38cc71904a9393e0968bee9c9b019c720c6990d3538d63468dde9c2341845c64e098baa100a6efc1ab220136fe34884709b73264447481ab1b71000625980009b7323a44c88963132a1a448804d9d9096392442b89499292264a6cdc8531e72268a6b3c241123d35960248d63844e316a07fc0ff027922be238877b0eee1c443a98379115e26b26b0c1090345051e7db81469abb191c3218f2e9ab310b41d4842a9aa7264411d89469a9713041974d3b930e2684884828b11d626944aa8d1b8ff225924c2c13b050d22be87f896690c72fe400d806e909f2624122884e822f20144cc884d12aa259408b89a68cbb19bc16a865c8f9b1fec3e647db898244fa3e6c1c913451df64b18245108d0dde084898485371f6c67841a588363f220a4c3a9221d05160a4817f0289010e3e68648800300040218377034a0a6c6a28ffb09161df44318fc5073615640ff477d9a8a1df214dc1a506ee010c0008d1b053510ee260804b0876072a14dc4b703ba22bc07380ed10a6218c24780c30cfa19ec5a282d902ea07e414d48af83ba00d44258249115e01ba68dc1a51a360002691c2410486229a68dc0e90ef9288e7c68bb091b7288c11a88da90c7218c6d582071cd5218e10a82091af906961bb8feb06ee010c0d280009097212c1208243046e218a0d2c4b717da06940e78852834b214c3fd866f0cae06921bbc1e506ed344e0258bb09a23289411a88dc915f19f433d85590186453c7f147fb915e1fea3bec1690cfa19ec018816f0ef934260278418992721b45204bcd940e282c48189db0ff2279a429c8531757090411b89fa8e1f058c15c47098e121c3a5b2c4bf19e23e5c27040db8d1e06a406d4b1b808e0892457c24304822292424c5a922a211c237dc5a921f11b4e0d5869f8bae33721bbc6fb109222bc1ca8389096e0a4429f8b450516054a061c195018608a2087c10f1601054e45e8ad514be24b440c881b14822abc56b811785be04b42eb80f38b521a0c05a845f034e17d43e287bb0da61c8c0c3911d0f12050c0a3837701e601f4310811700c6054c34f4a01910608d44f04985854a097a457c8490df6010c1ca87fa90db1fe452f484980861bec708884890a72a541198a088ff3))) (q (q (ReplayFast.packedGroup 6 0x3ffc4e885c312ba1a0c08d839510ae0a2c0d3866112e11aa61c986a88dcf076c14446b39316251411c88508d53035402286a392920e5442b4661825a175c7e3401f803e0e5c208c0d51345100e1d98bce87b319bc20843798ad243e200fc01f10990dd687785a9170109ce0d58fab20821aa200fc04504e6100c33083d91fe606ac06a80010a7e25242a68943016a3eac3bd87770f7e1d4c1bc801f06ea1aa411c8962803f011400f866191c220aa201d0a313290f66426827307b20a4a1bac1ab1f561dec34687f71276410c6ef837508750f66022801fa2da01147f980d5129200041ec801f057602dc400840320863fd40c2c5390309007e02280d51292000400f8661047209ac15e893c8cc30f6402280d51292000433788012086100c3308ff4880701147f643d9808a03544a4800108060f6415d801e87b3011406a89490a9a1a340d5866f0a7e3eac3bd87770ec21efc3a984030d4608e4059898b1312046c2d590cf0eae0de44c683410642312c83a839d12fa0f62351c93d057a24fa201c1ab1f561dec38580b70e0a262a00fc5490cde056487482b503fe095c00f427388061a8c42c8feb139623dc022894b0cde14fc1458973148604b47ff904b14ea274c15d89830d0e188c126881f04e626fc3bb8bdf16522712351c9a10d463faa354c68d108d1a8e201895520960aec53a8fff0d1a1164337853f0d4623e4473828b0c46239440f85d711e23dcc5ef88f28d47412c15d8a751ffe1a34337828b0dcd007e00f9042882314e432b44039ffe412c53a82bb08061acc47b4403836a3f4c82582bb14ea3ffc06a80450a7e100c4e4894711ea27344ad854d05c20a2c7cb4403880620ac47788f911ce06bc225862311c616ac41344038d1a0a2c35140d581aa23aa13bc2e10ea602ec84290ad0d52012403e8e4c81ab011479c80d5221209da0c2c66f0b72195a06ac277008a0354249855d092a3d8206ac045030a035420886fd008a100c37b8d52880701143fc84028dfb24ec11d8962830b061437bc39504ed170e44e908112bd061613b81b905fa0aec2088045000219bc29f85c31ffe29d42e2825b030a252c4e5897313a6260c5218691035604b4311824d103e09cc4df877717be44344e2418594ea3ffc022853f0d160614345827703720bf453a8fff057619bc29f8459035611c43738777129e257c7c889508dcf06ac23887f90ef625d437387bf0b522f7c593896a8dcf25d44b0896d0b521b3e3118447104d1ac6283853c8b8709dc0dc82fd0576104402280010a7e3ffc53a85c304b61ac4359c9cb136e274c4c18a430b5a188c53546b18d161a8c0c2c94712fe25bc4ad89cd1e9a0b841268623025a175c61f81848d4706ac35189b912ea19244af46a388b2227480789691fca25ea324c12d0bae0c9231fc5110dc515fe82085f68a0719bc32d4443a0f2411a208c411008a3ce221ac4c309ed104620082768807254c11d893888030a2c6a2438f8aaa2d6a13bc045071d070633a81c083931a0c2d385f4822f1f143dd87230e1a0de421d8276808b01142a789a2808b01141ca8045022e07241d7c1bb220d0e161d78bda822f01141ca85590a7e072473e875911d63ffc08b43758f7e17ec2d090f8864b046c2d58fc6838310740e04323839e0a6409d879705120abc6254045808a2682187c5db025a19bc33a86cf0da21c343b1872904ea1004877824b073a27342da859e853303040e7900b038a03bc009818b2112095c1444247839e0a3c0f64045808a23aa0e0c3ab026310542088139067501160988045000206ac6df87830e5e154c2ab8987100e09ac24c82bb12aa19bc87789a70b6a196a022c375061e43dc09881ab0d2211642a985570ab2000429f8dbf1ade1dec3bb8711048e26541c289bf12e61ac416d824504d6176c85e857d008a10d43c480f505320704356424786ea06ac6df877b0f7e0c3c87b8691026242342a985570ab20864000853f064a034402282470d5a0b6c1358f8d0646377c678809c864706ac3ff896712d60c8c24c4325835636fc3bd87bf0e221d943bb86911ade11643be832505be377c2eb87f9013a2fbc57590f9219e100c3c484db1a2603d42c086e70f4a1c0c8ae85b2886b044415d82bd130606cc0ac817686eb0fe418781ab0d2204c42ac82190a7e0c940688965134a04b46ef90f50bae3eac6b780470ef6009c3df80670bf2288c35642478d22091c4b18db90dee43d459c809c864b06ac3488459070a213c3be85d721ea0b7c0968dbf1bbe35bc3bd8777037a10ec02380270f7e1d4c3c48b5906ea019c04e85f50afe140c3f186ad09b6136436f430f83561a4409885530aae1564000853f0cea073c4c3880713322ed44d282db016e12647d5857d0ef61efc192830f13390c9609d828904ae255415e8978864715f4187d0cf0c7d0abe187859d093104c64ab89a10d4615643ac82eb043214fc22c8691026226fc47b89ad12e604bc0d582df0bb611c43bd87770eca1c443c4840108060e741928323086a0abc885443588b219bc29f80b50eae1aa41a084350296110c4e241318d221a8c2ac875905d6086429f813101a2091c37b86fd1f1a1acc02288ed11ca238c84185a91ffe23e2022c1ab21ee42346b7802700ce01140248047115d04c634886a30ab21d6410c81310c921f0a098c4590cde) (ReplayFast.packedGroup 6 0x22c2022c0450726007c0e48235026e22f20e4c045026e010c1c98a08808b3ffc0e481f9008a0bfc2008a75147e2b4c2a6853f0d06078217fc01f046a22ea0e4c045026e010c46a840114d2072422f838d15c901160fc813700860bfc2a4854d0a960e5c02242c38b521a3422140458d1a06ac22c801f046a0004337853f14ea3fac14580450fe22214451889509320b0c2eb812d1ee60c9446983851199011634681ab08b208d4170804510ea21cc43d87e70c46175c096869f017612643c6887d030e0e140a8887e808b1a340d5823505c20b3c02285a908861a340d58459088e0c8c2eb81170f16188c44c87eb061e226a191c7e911162234187c38509310bfe346845905c20c3c0dc82fd057629d420082ff14aa1fe453642ff8d1a06ac22c853f05fe28bc51486230bae1e243bb8faa85ff403c0d585a90ff2295c367800114ca0bfc533430f803e08d4170853f140223740da8a751fa6227c14586230e9e17cc44841f99ffe010c09b81f9072e06e417e82bb0002287451281ab14ea403c4fa89e11426188c2d48827088e286417fc15b211607120fcc1370086007c000866f0a7e07e413b82ff0a9a0c3c4088a21142227b4821868314ea412c22f85d7070a27cc4ef82bb1ee6285a187ca270d1a06ac337830f0fca217442f9043059e045c53a83850e36218457b8868861f1a3422c853f14ea412c15d830f0bae1fe44eb80d5223a1dda187c66f10162754821838508d6111c4f542ff943a28944f7845903561a3453a82df0bae27d43118a01022e1e2a14ccc2b038907e609b80430a7e09dc14c854d05fe412c15d81f910d628844f689df034e1a0c2d386a283f31a340fc42ff90ce20344078a1513d2283c16f85d7025a03cc4ee4299943a289450986d313dd09de0da8f76826f010c09b8bab003d04de7ff8043003e08dc09b8a0a82a714440fe4137826e010c1ca8152826f1574021801f10a6054c345801f046e04dc510840113da277c2eb812d0b5217d43dd870d04ea29d47db4137803e08dc4ed81530802007c11b8a2703561a2c00f81371f5507e60d5900f13e219244f141539dee007a087c7670e59010e0218395021d030e09785d50649010e02180c30a9e2b3a021c01f0482010c061810f072a2a4a087c01f0086153c3fd40438002010c0fc8d448087153c08780431259043e14c804385d6030c2a7804302a62bf480181bb05763ffc1ca810e83f3402c0f2873e82a7054c1ca80c300862b420a9c01f048622fc021c0c3008607e41ca80430a9e3ffc29f85590eb2054a0fcc54f0ab22b9422f81c90eb229a20e4ca51025a2a0a021c0c3008607240218759018629d47ff868b0ab214fc1ca81e194f22b4c52e8aad05ba0bfa0e4c395147d04562d386608087007c12180c30ab214fc7ff8a750eb2010c43c868b048604540d28889118222e43f08896822b090c44485d70d1622d446088b7022a225a09ac2431111045622f85690391010e82582bb1ffe1a2c461888f1102236422f85d70a46010a061c2770a9e24b406182771ace007a061c277125e000413b830f0fea40743ac81b905fa0aec6a280c10cfa19ec1cc806b00da078415b80c30346045409e801d2209045648d85d712261fd42ac89250d1a116410c866f0a7e19d41fc81351f0604540fc85f504b224742d085ab1ee6167c49383a912510c3e2a78277125a09dc14cc01f048620da13bc2770a9e2b5413b801f04822a5c13b87590d222984096829900c2423214cc29900020e6214cce7d04ef007c191830f04ee153c52f8a950262290213bc54f04ee000421a86750822170c0f282988b8700042a78323103a4072208c1cf03da01b40e24323803e0c3c120827701a2086419187bd14b10c8e000801f04ee0c3c20882410aa6155c2ac867505320c8c03090f1025e2a3a208c24110264072187c27703720bf46a280c100020c3c1ccd00b0e7d0c3e33e867b00c2078487880c320f509de2a7801f0ff6153c13b8759192509de00f82430eb23f7443c41c18382084c1028e6a8383399c1048f0682ff263c6bd41378ef21ed43bd87bf059e148c7ac413183561a3408b82c90e521cc208bc12d0bae1d1208ac7c50efe11c40c0817f022d01160d586870896411c3bd870b059e046c2d6826e803f104435483991342000400f8411008a13d42a585490cea04542e18612822b23ac208854b0a9a007c022800112ae0a3c13b81c1130e16dc337896512aa26742fd87290e6243bc15d87cb134d0116000801f082213d433a80450d5204c430b82770732109427a8114826323ac27a8957051e09dc08a899b073243dc4c8895b12de26ec0d4811b061e050a08ac54b0a9a268433a841f217604c2022c001008a007c20886a911d615242a6854b0dfa11a427a86750c2e109409b8957022904de33a81371fb604ec5e182af08311bf64758957051e04564cd89870d2a03442a6853f035626644a0880510062594096811484ef152c2a482768d53011400f895706f1170e2db8277900e12620f9c7230e59046626581f2822b11642388d6f211a1ddc08a811904ed03560d78470803f23ac4d2801f0b86069406a86a886f340d44c340d58a7e03547ff8a75072626f44e8898112ba11742ea86830b520de22e1c01f0726170a351c11b0cc1170e06a80450b861a8a37bc493092a156a2e1c9b51ff6)) (q (ReplayFast.packedGroup 6 0xcda0b0c161115d0c36455830d088122c60dc82f885e742441794357915612641ab84408a17163c2c88bda82c7058c31c82b4861b0c34258850a915f057c010409d813a3e9472748ab8c6218d424c48a988b6116456348a78a9a10d201bc037213122861e88cea913b0f4466c489b8e9a22563b8844e8a17142c24c488d805a21fc7e88316868f2dac4468b631616124c44a407f88be116c03f8505068d22668bc8b90912b424c5b7487d868621f4441489388be1174554488f8e720c4a43fc45f08b621fa446cb6b16862d8c48c8b6e9107116c22c888291170c6480a83a188b611742c083a0910b116c22e8581078e22145c283a0910b116c22c8641078e1132440c45b08ba0f2c2c088810635220e320844c910340541d0434388be116c27f8342864f117c22e832690ff01e41a2487d9f5e1daa43dc005065921d60248328869313fc1a4486f8b6a16ec1c744d380ba134a277c4ef09d21262435cf7b03b1134e269833a90d3269c4aa88678b522692432c5e9082d217e1558e5090bb415c2cc8a3d0b522af22ccc5a7209d16562cc85950d0117962f286810b32106242bcfb1098e015c02e8f8e8b1b163c2c686808b8b1a3c2e282f4909f12dc2e5484b8242048c824484981764062423cc5518a6068a420c4a909ed20fe2ef85dd093115b62a0856c81c306b4070483d8baa17e2070d07101c120e61228718906704bc7044831a0c21c6206ac69101a920b623c90b1000520ae2f084168b87129c1a585830d9508e611c85c2904f133c340481d898a13da15eca2b057911b674c8e9d0c823a7a221c46d0885204e5e7862d22b2195a17fd0d9045e156417f458787ee161c1f94811835a0bca15eca99057a29fa378c5430ada1bc410f480fa0e2037a406c4ab09ee124c893480b8b220ee2120c2411016091411f89b48483090445342bf901a0afc4ac82bd12f50afe16482bf145920364c58a7114690906464824110a1202e4c58d2315391d9e3b38eb4900f357c402c80514660b345224805859239123ddc7bb1d6e3b841eb8dd690031224248853c8fff25dc4a88b6112bd1ff675b8ecd079a375a3fbc5090a79060e39487250e221c5c0c182748feb19bc2bd47f38cde15ec3f8c4eb09e23f5a1b8c37101711fbe349907f05dd1fb60248563093a358a3f5cfd3031a3e3a3f4c4c322e51f9e2528ce0876b1a2c1da44b9896612e23f2c54721091f8631690748fbb17b44c243538c6a0d4a3e5c2d520011f0e0298d088f7b14947f383128ec71dbc39b447b88f61cca384c7630e1240f23ddc7bb1bba0f446e847bb87aa0f4c75e4797818203ba38ac7150e311e3638a90728f170f4418c477d8e0a2a4a38ac7b10e291a9603f909c8097012c352477b843634723bccee707ae376a3b3cedb07ae37523b1d03d079e0f5c75942a1925623ac48f891d12060a8449447618d224642111c2230289167627f8e5a821b1674086474f9caa083c755474584163de47314721885a407c21545f78d1e17dc17a471fa1e60cf238dce03079637e238cc69305e91c56349856c8e133e746e947058d22418a238c1b10d2a11c47e090068e071a3442446fd8d1a3d0c59346d385ba175c126866b0e2a1c8414fcbef0307060c14f46cf8b4e112c41346a99ffa404a2fbcb4d0bed1a8e5a686ba81e7175409780f28d3f012c0e64649950a1ca20a3c12f028e43e22fdc7091c9d17ce05a80b3142117165a690f8847327f454e82391425170e45388c90476219a2b4c1b108e1043608683be8a7f015c20c45118096352a266c03100dd110e221885c88db4504122823d13b1110e441823b10ed1046208916b106a08ec4164411924620f411c890c8807040c1f843db8cfa19ec0828d60876b1a343478aa28733129458d43859e4e158c7924325895610d2191c4ad08690c3e00e825e85ff132c19b425583162e8a0eac26b04a9017e00c801103aa04cc02f425584aa2b3a163c4a5044904de33e866f0cf604da12ac23b140d08ce3ee836c83f3164c8064083810602040d141e19b76081c73c41858022004c067405780ae0cea0a2c51103fd04de81981d8808b130c26681ec808704dc00f804310a601146a280450002071480590a103ca35447c2414387e60fdc2c885c4826f0e5c022412b8c460b1c53540458086007c02280c31ffe04ac022801f046a08dc41e883f0086030c42086830a9a20e422f82e10a7e29d48258833057620bc13b862303e220c42eb87188257010c022801f121e20b4121890d02560e4c485412b8002007c4168243121a030c7ff854d120a1a3422f87f3208614fc4888a75209623fc15d88fb04ee188c47e881f0bae241c7b983b51211030e8148235047e2402022c043026e04ac02289cf0726000406180430256011400f8143046a04dc4e787ef2086237c2a688c50a7e2dfc46b868714ea412c45082bb148609dc31181f11126207c096824d119e09541da871f11a205445df4143808604dc0958045139e0e4c0218277179904ae00f812b046a08cc452412b90ca007a061c0c3003e010c7ff88648187007c0218fff0392212c11a823301860e4c45640c38002007c119823510961fb48218877030a06ac34685ab0236030c454840311561114236877b0da21d843df8143028a0f6c2fb812b094208920c2c185114d07260e4886f047e280a0e4c2350466) (ReplayFast.packedGroup 6 0x13bc4c6c4a90a79016e02d8bc0931308fc67145178122145c0ff498581960082367c1af0d9d0f9e1f39128930715ec4c0c6750c2523ce20d847503163d1a273c11b025e384417644e589ce11dc27248278996209a351c6a321d9005e00b88f291fb005c47e45bb802e16ea480c01712011c7600b871c8613005c18448b5802e22d2186c01706190d5e00b83569157005c455419f802e067a0b0c01702c11fce00b87f29097005c42540a7802e029a4bfc017216d1fc600b87f0907f005c41f497d802e421a437c01710dd13be00b84ee92ef005c7f0405f802e017a1c7c017071d25d600b8bc492e7005c8724971802e3ca24b7c017203925b600b90ca92d7005c7fb417d802e05f24b3c0171fad04ce00b813292c7005c7c14021802e008224cc0170931236e79f88da858300b4160831892c300b418a47e989561fa22b4c6950ad125762a786ea8d9b129c36641bf836206fa41cc1ad107124fe00b904886eb1a241ba4525894a1492326c1510c991a46348893e91873e1c82346d9836a1b62070c0b501c10ec60d683b08507230c14149438a82250a4a8c5ff0d01253e8b2804f009a3f7a4a5c5750b1925261e983cd1e41242633a8610858b2adc53b8abf156a0b1452d47d79c0224243eb4947947e0c7c519404b8982012a4a1c69320bd20c60d48831171924fe0d78cf492471a54491493d870e0e6a49dc4f50c251e161688db48e2700a4389461f8c3e18743c249398bae17d2497ce4100d124a633a8418924b32fc7d68c5e92472c0c2b4491d808615ea1b8c1af06e1246e0978b8c876315041d849138d120382325c6210d12192a488d0050629243e0ac82b283d7178c0f5487b90f61cca486c4a50f591c4e3898068921719b430a469f89821a7a484ce0d079a3daa247c4251d0a106217cc1b505ae0be200bc48f002e07120c9c193031605da483cf691eae0f2c7b74741819a1d02482d13702f50a3614685e3050a062c7ea49018912124c274819e91cf239c17e48ff8d0210dc47d48fd896223ca47dc595077d0ab60ad82ad0c7523de1b9828891eb141c28486808107020c84b48f3a03a1264286822c91e3141c286906e91db122c8ad48e790be1a02472c6750c2d16ee2da85bb0931238618984bf228d237e1178f8f00021ac2044c50d011123760cd822e91b300bc18b48d79c66086c73448d5894212fc7c441f7852e2da40fb4089971207f4044822e91a700bc1e9905291a3030411748c9835e3eaa3eac53920991d1615d8d7b0faa1d12462c01f0af522be2f68afe86d70dac611478f9dce36641078e64858b0b141268af70f1e42f241dc37b09a51fb6249848d09ed1ee61bd833a8f1b001465f46eb839e08ba36ec12d22ce393a366c3d119451b0e10d8cf08d3711948574659922a0db22c5c59704c10ec6122878c82bf057c1d8843c8303394c73f82971d19038e25881c481bb03740c080e28adf02d488c429f858a0a7a22bc23d0a860ff6348856f01a90dc63488ce901a90c2627684f3093103fe07f81a28583434c04c4253894a12842538f7483d713d41478616833f410c2bd409b81b2026a0c7cc4503ce0c24603818f04760b9417482c103fa125417381fb003a0984619834b192a2ecc5ae8215204231fc18284f900a206f433e8c8f0af612fc5eb849d12e226041298798831f301c1a58c9505822ecc5ae8215033e063c17482e306e2158c7248c8f03d603ba1b8c2e3180e0d2c64a82c117662d7410a867d2266264a184c2e9180e0d2c64a82c117662d7410a82e712760b940fe849503f600741308c3307fa24f2160c34b192a301c5f2830904120b0463382e705d224ec172893d06e230cc1fec24d12710dc633982e505c62cd489c42c185d20b9449e82e3127e19cc15d82c1052e25346198b350cb10d2e0c7819723510c26028821b17c906fe0d481ad1075003e0df858b010e003c64683c311a20f341848cee837f06fc59981e518b106fe0078c8d0b1602e42508087005e0c5c39987b9060223241a58cbd07fa0d7c5f98b73037e01dc34b434b9192003c646858b01721284043802f062e1cd47cf87331f1a1ee44148301160a115c1a58371037a44440e58697044a138409f8141016601e403e823d0d850d2e39e86cd001e32342c58087161e11842328cef069630dc8d38cdb07ea10922c5c1e718b10cfe25790a08613461c667400f86ce0d6c1b28b73197a33b4182807909fe003c05c833f004a0c2219fc041067e33bc8ba8cda867f22bc65484a3118a077c5e584c100961ee45d086eb19b50c260f48b32801f0d94676835b197a13fc1b38b7300f20c1426b8829093a021c3dc802b001e2ccc8b78ca9061233bc462804b03ba2f2a025c1bd00950c261848cda801f0d9c5b984d7010e00ac3dc836519da1274414835b197a13fc03c830508ca118c23388c90fda32a419f81bd066e0ce434d800f0926006c7c986dd0776326c66782710b16097461b47ed86ce2dcc26b808700560d946768c1501b21fb2457c46508ce22ba468c3d70796336c5d091bd199d233e86a87ac91931194233804700922fd23dcc0f701ea1ee2462c5830b021ee661b91a7199d1c3633d83650af51c1e34487b90e5240dc39343cf81ee0f3c1d3c581074d0a7e12686230b520a7c383826c853f1c3438b829e9187062c7e948b58b7e16dc24c48af898e))))) (q (q (q (ReplayFast.packedGroup 6 0x119c24c491189d612a42e1849891ff040401048fb9afe454a47ac1b302b205d20b0c161087d22ae45583c091cf19cc22040fb9d22387c74e81bd09823a7c07d8e98919b007438e47878b2e0972243c51306b10c16455844081f73a4c74a84a309fe0c1421885810f0e121c3a5875f01f5026e012809a916713d4826486b836619c22eec29109ea24ec7a585df0bba1ecc88b405580b201540d148518b02264a423c3d3194920a61f48bae904f05940d1471b8e36209c70283d11be9209e1e283c71bf91c6e38d8e0e904b06d40ac82d102e5190e4bf81a2801b0034321405b801a016a40ec00d104d202e006894e8f9300344a54769801a2542041c00d01051cc600688f48e3f003447f470d801a23ea376c00d11cd03fe00680fe8b1700342c546e1801a1c7a2f2c00d0bc91b4e0068bac8d8f003440e4595801a16522c6c00d0b191a9e006886a8d0300345dc44c5801a131233dc00d0dd9165e00685968cef00348364671801a43aa31bc00d12e1189e00690f28bb700344b645c3801a42aa2d7c00d1fc514a60068fde89bf00343e44467801a40ca232c00d12d5118e0068fb888c3003431b4411801a14a21d3c00d0d01068e00681a2869300342ca88b2833b20fc30a4199801a016c19d40b98a2e198a043c6e30916402a01fc58107dd003e208811b047100360078199161e00fc2328463033a00341fb8b070b0d003601f83c30332021c05c800d033a312465287351f3e1184232842b0be200340ce8c49033202e4414836b163a40c41a4419d8332003401f846108ca19dc0ce83e9232d0d268b78c4c833306641b2800d18c60e9c0cc8467069200341ad8c4e88cf067401f819907d20034631864118c90e9e0ce803f033200341ee8c508693067401f819907d219c428c865708c610c45664199867e0e9c006803f06920fd45c791a7001a319461784a703310e9e0068c48869306743048cc0833b00340ce42f1815236720d0cfb506b1066601f83c323060c4a006c1db001906460178911023d03ee1a4800b074d00360f3800d161e0662006c1e703ca0034178867b03220684023803f01720f0c33883690cae15ec07d80d108ce12748b88c0b0ac62b5c3208c9e88cf33fc64c849f22e103ee0f3867b06d215ec07d439f84ce170a0d0cb0f007e0fd48d38087167e2c943c08b1883230684230819108ce1c341b3919285e3079c5879198833306640c88174833b06740d081910332211a0d8c68b0da500fe01f919b0c4e33240d8867b0ce2313c8d581e70cae331405c8c0f0af619042b18af28307122c0e2403f833206444db8175234606640c889b702ea02ac232846305e20e7c3538199032226dc0ba80a9012a00fc33d867108c6119c8d5900b0cae12bc0c1843115b6231c57681af0d0e176c2bd8ae8830706640c889b702ea402c25780b91052126c33891ab0cae30143538305030602a401f8cd719aa321432084ff1f7a209452588cd0e6a1cec36d8c111f3e169412184de873f1a9c1a08199032226dc0ba867108c2118c573843123360e7c66b91ab0b5e195c3208af08d4f06640c889b702ea468c0d8c18303622bba2edc0b50a82148c3634183833206444db8175234626dc2ed8b9b030606640c881750ce2118c5d48627173210c41b48ba70cae46da313c9b7033206441af81748bb706640c889b702ea0e7e055846508c60bc61dc82c9891a07120c1c199032226dc0ba80ab08ca118c1648b9b1016060c5ce42c9810e0f1c1e28ba9173a45d45c941b1936e060c1ea83c907a6335c3538c9e83072ea41e383d117361a9c5c940fb88c2119c1cd403f807e060c1648449036203ec15d867108c206440cc846702ea02540548855135627341cf82d7132215bc4e485390cae461c5cd83d306ce321201fc1b1030603ec230811102e246141cf895b16da00fc628846105e2272c3078cca85e316ac66586e119ad0b260d8846108c6270a0d8c183088a118c4cf41838306118c55b4183859226e423080fb13660aec0d084650322066423382d505ae25644bd89a9135e262c31381b10d2a060c4b482f102ea02540548851016a446465589b512ba2512178c0fb05760b5c4c584611366044423289af0e621ca4368891b11dd0b26223876881f7118c2ed82f101f60b244dc844713610b262258445138d03ee0cc819102f205dc05585db05e203ec4dd844b088a06442318a4f05920bf455049bb833206440bc81770156176c17880fb1376111c52582c905fa2a7a4ddc46315da0b3c52340fba30a31b41b3835f06d231a46358c77078a10c48dc80fb218e30c2178c199032205e42308463137e0e7c4de836706be31a41788c6a873f118423284631376270c1cf89b2937b176c4df89bd08c20b3c4e28449149127162308463149926fe2ed8191033205dc8c2817908c231b44df836706be0da464285af0c8e2bc41e890a519ad26fe230846313862be41678a4c937b1184232846315ea2be41cf8af08bb706440cc81770ce2429432d42f188620f1457341838bb609340c182f0936f42842578b0e935b06ac37e47b38a6214dc24c46ff8a6614ec41f464385c616520fbc5830946190c28085b30f663ea437f81f6932703dc1e683a489c73e347cf8c9b04e2138a35dc8af052518c62ea86ba89c7448c27143b78c620edc5ed498f8956172a277cb750c22) (q (ReplayFast.packedGroup 6 0x3372402c54f05d2445c259850d107e0e9c15582d8848f04d4826813502ba143416c83930546091c0f681c7039e0e5c098c15d057604c411f8804826322ec41b882f114a22fc0988888905f21dc521887301b620ba123c1db0526091c259904c900b29645498a971c6a247a3fdc1ab106903fe239841b01fd17ae2ca83f4826b057409a87fb0bd61d6409ec9570279082673682091e691fee3fd80c120de26f47f847fb806a07741158001038919ee2dd8980826b05742f582d1026a00d40ee867a826b17ac0ae82d107221cfc4ab8fff0eb204d2356c3df16a119ee0e2848b000223341004247848e081c02188dd051117ae0bf87fa87230e44805417f81823cdc01a81dd02fe07122e1c627205516ce6d382151e4d15f62be83d307aa3c4a2becf0d07ae3cba2abc3d11bd914a625989330c6e0b4c5c444af87ae0f547ab4477903a0cea103c5eb0bce126209ec2d11ffe04d609e8135040e23f414f8a7b0486225a130c49504c1102e28983a68723122c5a542c18c020e9a154c08904550a6e2868498826b04d452f413d917e090c56a40ff834610a407f813d0c4e0fd2113c2f702ae05d2109c2a9011b02345c442079482090c43c42058ca60e9a0e0c607074d05fe000822e82bb070410381e704260574102817f0382081c25781c5002607fc248814503ce214c27b88b10b65084620583a6840f07040ae820502fe081c01a81e5038a122c0ff821121720e5c429421191623f12103c1c1040e076c10882139b6a0e5c85c4211840e076c0e08210840f08140ae891513ad081610281e7038215e41084205838212cc0e28013204a00d40ae8915040a081c4e389f1044e26dc0ed82130aba36d485c80d1072227ac4f64213840a05740e084b3038a004c8128915040e27c401a89c7044e26dc0ed82119b6a214a102c1c1096607140099025006a057448a89d503b626fa0e0c15d040a07040f389c2838308140ae89c3040a070410c815d122a076c0f284771391081625981c5002608440ef857d0422077c10282128423057410289bf02ba12cc0e28013006a08140f681d30422153c2ae81c105d224542868b89093218cc6d0869b21b23bfc7828d411dfa03644f54211840a155c6da84b3038a00d40f681d3002645e40e0815d122a1f34068906f1aa223c45c48637205e0e3415784d31291081625981c5006a008c8bc81c10432057448a81e703b608142a78ee91f1e02240ca855d06ba170c16087b3097627cc1088d4709c23532108c0d9053508160ed8667042225b20e0c15d0382270c25981c5002608140ef85290afb3ba47c7850d171206544884529840a077c0e082139b6a1f34108c0c111e2237a102c205038236d429c8804840b070425981c5006a07b40e9917902ba24542be41c182ba24540f381db03ca14a40ed82e90966071400a81c10a9e3ba47c78089032a063417e88050d5a19ea0e0c91502ba084c10881e703b607944f2821901a22344060855311be36dc6de8d791a3a342a0aed00b226e122c0ae86e3040a07022d9d1171b6a3672102d00b0916057437184af226e24540ed81e5040a27a42d989cf044e27820aed00b000212bc89b857b02ba267c0ae81db13cb199c4b6415da01600045f4803b11a2071c0ed81cf03a200844f283972016122c000906f1696057445880c105d212bc8d1913713fa03ac0d1810513720ad24fecf071e0a158c54a8a5f15aa036c49649e5a016122c000906f169623440ed88b1234644dc6508804910f279411a888693e736cc6b689b51b5d27b626989ec840f36bc1038e6e93e336cc1038e7293db36c41038e708d9719f42bd411f8d96047a4f5c029094235924a4c9491dfe01246a049dd907e184a4ebc52913ba27244eb82151e92089c79e49e99ce608247a44205840a084c70d8e7b1a4a089c73b49e19a9e082469045b39cde082479e447793ba11dc2d989d693bb353c10a8d0688ef0a6c23b80251b5d275e6d982271b5d275610282111ae6360c68082271b011ab6356902e858334646bb8e3d1b8e38dc71d8e3901b212841e9807905810a6e023847700ce0a6c79d4529842608446858dbd1af236dc113c529046e089a4e7ce19041238fa4e4cd77042a38fa4dbce19040e35da2abc557136d271e69082071a0d18de2598b788b6b15ec0008043053216d44c045b3842a03646a7457d842226dc25989bf1b5234146d18d6b04422de425087ad002e18dc31e87390afa36b43d283d704d216ca4e1c9c3042608446d549c592f614f24dfc9bf040a08446be4281838e01442cb82810e6212624e1cda1042a3c1a4dfcda1040e399a4a4cd411e0a3bf46f084a1129245c2353c1c700a2068c09986a6937b000480549bb832a06340bb49b98cda184a4dbc6750002010c28386b10b76184a4dac02f12a1237e46f822f0cde010c2ab85bb0cb526a6262841091fb23041218ad68c6f0ba42c688fc8a53089c1218d1c80b314a40b580590c6d267e6da87cc9327011c033491b8a6a1f24327891a92f720fc232496d92da0e6a4b8c4bd12a125b680187cc8d5b09ec3c34477808e00a403386ad0d6a3e3439e81cb08ee1eb24b5c40d067125462508f88844f011c25f80290942089a270c4a11f31089e5b284e1046a089a4a7c3ed0b8d252e37b8974922315cc488494589ea40440f5846703b124ee02984cc9237) (ReplayFast.packedGroup 6 0xf147b548fd9d3e37341eb8e8e879b3a3c6e683cd1d2923d676d8eb507a23b52478c48d0a7900ae6c6802b1ba11216250848506310166892805891cf13d44c141f784ca07da08ac6830229237e0008e6091bb15cc4a548db8d1e24e2462c00111890e7e1eb839e8b0b00b42c248cf80022f5a187c2a3091a122c187820088cf071c23346dd8052233a16fc2df0db913760d484dc803f000400f48d1819e068a466cf571eba0f546fb47d58e660c6224bc03d092d0f261e487d51ea922ae73c8d5b1ee23d74723877b1db5114e45584531e4d042608481a29163406c858869c91573c2c6d38f271e32129401685272162406a44fc79d07e922462ca88aa882b258c20a4887920215ec2a485bb121104d67b681351ea61c6a162c2c51479137e27a84df110e21c226fc6cb222a24044c184df0b75221e0e380510a6a14bc48d89dc90ef23ac4d089a504e709cc4b24871a18207b2141c1c700a20a0a211c423074d21b60d4870785961c1a1edc3db04b11fe647589a512ca26843fc895490d72684491898690c320fc09e864f074d214e215842d07c2312a369c2a70da520de43582d8814704e405147eb8b1a449a177c68f05dd1f5e4c384711341119e02884668f7b261c13589a08f1f23d416c44e78352139a3a7c17902f600cc4bf4745832e239a2f6c68109a117962f28865093117ae2f484d48b970fa42e345b3894a0f4432087bc8a533ec419b8011083a3e2a025c3030095145628a83a689d7016c4b581a28877362474e82171d19104e3a280010e9e35ea141c1d70a5e14d44b38804842b0fd421641fb9cae36341078eba83f3128424e8eba83930004681415d80021e3a098c0010187394c74e820f1b1100060fc800103be079c0618229031a3f4c0e440c38186057400081310826367417189570b6907e60ae8413018604c429487cc83930724098c0010af2030a006c2e3001a16341fa40c383f6030c209813105221f32098c1f91ff6000409881df0cce104c061839a84130f745d741fb8002079c02181310002077c117818d1fa607e606181c988261f32098c0c3082636744ab800103ce030c20988db1b3a00040ae81df1ffe0b443eb8891030607ec2d4829f041220dc0fc828281870e4c00081e7018604c400081df0fd504c600081e70392030c00084f5008610ac09885ed21b904c600084f5039210ac1fc85cb01860864275841303be3e3c3338057026210ec78b82151b4911862c685ea847f056416c40c38b9600040f385b3072600040f38feb0185072600085cb08c1030e20980c3000213d40e481df02ba079c15d823f085609cc05b87dd110d1a6e25482aa8bf31a2c2fc44138d363514209470f89561944363469b83ce000231ccbed2015172e00084f189e2402a2dac4a91082200432986c689a302f44b9446183ce16ca209c00103d202a41cb81b301de03044294401968a119219dc2e5074e0bde230869a830b18cc15c413d907e1842000c185000204f40f280351b16260c48e42ad8caa12c4155c7310a79029e26886130bc60762051c0a3014d0a6628a82aa851b18e4387425789621f242e54235897e12f471841e1896223b429e41378a7614cc10340898b1a3c7a000c089027a08d40c280010b6a15ec1568042800304f40c28235011205740f0857b00020ab414c85490cde26042c981c503da0044009813703fe0a3412b42c382da1002156c2912171078609e891d030b0b0c7f5813d05860e4c1c5835d0a720d942ba83690a6e0b8c1489179038a21b40088015030a0e9c83a847717aa104a0c2c08902ba04f429b81c50026409411a82c30716061400882e3052215d429c886d03b645e417b836506d219b419d84d5055a0ce40d1840d07ee078219dc66d011204f429b81c50026409400882c305c60a442ba853910da45e41c9838b06ca0da43d9833b001a2f5420c83f508560782155c2ab03f90b0e0448235217108fe4ff823f2059090e0d582c2846f2a6451985a9152d08d61cb813c83f707ec44f823513e907ee121823710c1060e0fd81fd0026060a41bcf3110ed1f5e6888243046e21c209ec83704ee04f2200d0a102ce1f5a09ec401106e04f40ae48919ebe280243bc891046a27ba436c58d2019078642e81e0880321b4200883690db0e5441b8089221221dc45888cd15aa21b449648cd846e240c4f387f9141522c65038237159d21de4ed8237148121ce0d98174906f0224429483581d603940d1482f8a5e14d43298805840e0e9a12bc2d904ae30ea3ebc4890331036e0e380da8fab0f4c38d41358e360f5c7b640898112413409a4089811204d482e870d831a06548d446ed8a121a6e319849888df2b4c123c24715b1108e34d85e90931091e52289310ff2298a044c089026a153c01a81dd0e3a411400d8fee844f12541004089826a153c0ae82470af612cc04482d318e502262a7857b22f212cc1c9875905d20d941c580891fa61fac0c5818d038e074c2698017001a1f242f283f50bba108c3eb8abd14b62ae471a89268113153c2bd84b306ba0e2c1b4836522f20e4c17481db05220bdc1138f8f0112071423786ed10be066c331801508ee104c3e4900888271f5420983f707ea101c21544139d0a1c344938413157a217455c89ad15691f561e18e850e1a1f5a123c1350faa04d40ae8805048d1b3e0d786cf0cca))) (q (q (ReplayFast.packedGroup 6 0x6e60f381b889a309546a881b30bda3fc20dcc68105160e540dc842d1ffe292a0dcc0a90d0206e407780bf1aa21342340c0a90b8603441ca81db007a0a4c340842d175e162c0d98ff10cda1e5c0e2848b20b222ac8d0885c8d03170c05482551aa21a047f880bd143118d627f863494a724d42144a2d82660a4a26ec65314590a3634984dc817302e41464979a0ca2004182429f92aa269c4b2829f12f1170e0548a4e881310242e1492785161fe23f7c2b50cda249c8d2477d8fde1df2528c0010ff1073625f81cc8b3b14042ce4a4f9aa221ca0eac1d5130d293678a84870cad292e42e87f900023b6a406c6091019207640e830a94932a3418f8ab88bf341042fc49e38a0218d24dbc9b71571257e42e8eac8b3316646ab895e8593096412d8015059125ce1ac849506c111c654a8471159d2486569847115311ec633c84188e2b43141ac425384a61c547b284a31ec51c5624e849f1ecd18d62518b0886ab0d541b644398e2a1f3a047c10b011d06863368972811f023c21c81a084c30a8c1308d1a8783278c52a823b147508068879021040218d41e041bf837e1ec2456c1bf1242069c4564a479d763b9c74487811bb524860df87b1124128e636280de945f39dc03b8db6882b23c45ba43ad803a0eb420a495992b2000451746eb803e1bac6ce4a37839e199a51ac4a1062528be51a831f149128b629984229457007c6ce82e9074d1fee6b48d9904ce361a3d8c1af0ff51e1e3d88786945338b46e182671c391ace00086b2878b0f441e28ed2944f116422e845f15c1289601c8124942f049448b8a16942b3b341e58ee090ef2854670444590ee11145298449149907de10681f68f4f02943d34a2385a2429a07fc42101fd14a62638528861b12c418646d38cde1b4a4a8c02912a121de43b8a48811b429c04681789443198c31690e3171127464cb8d4913a12536000894d10b608f44e8420b8002082a50ec80111e2005a50cc1230242008250bc0fd0831276600f82a91b391e3600f822b1b391c563c687328e0b1c544ec8705146d28560168c5c942702cc16f4a119d1a3a7c1328e7e941f3a3474f82691b9922463888e4e8127055c049474589261d144484a0386ee05d2500c16d02ce16ba4ffc4bf13fb12845a0427b84f60a9c1d347b185ca096221ec7b12191100e2158d5908790bfe1f884030775032617f80c9019a0ce249ac41b126916e60b585b893eb1a9468f49f389521c6c27b46c78c9e1b1a201c40307ed27c649f822893df1a342fa49ed9d663af41e38eb68ffb1ff476583c51d691b7600486dc90af215c55f47058e0a28e2122ca411466091443c49eb8a1e17224f2d0d91f7644ea468ca3504d6292213ec05504fa234235dc6bb084d263e7548d2b1d42263c71046ab8d56326a4efcd0d1a5a349c3c08d38918f2b6c4638a9b07622ba24dbc26b1519261642e8eda8b1724f4092813302020a221f9cf810f3a0fca063c0c713090416082858a8e2b248c528871513bd259e2a187ee927b004c897490792ce196a2cdc9f714e6166c87442b183460ac44db490382660a2221ed0550879043e08788328e3f1c7c48348779496111c523471f90ee0f4438f487792063d72222c4450896293a2b5c56b0e31215e2238ab68e2b150c38a4843825a20c2416c15b08791fc61ae893c8f6319b433a84228ad71ec42b546798cda19d433c84228e3f0f1c7a8452793ca149a35ec0011b1118e61c181988acb388c34f8eae86f300041bc44798aca11e20f8ca1503e22a022f0cfcd1b4d08461c982108afb1fc432b4557880e1c7a108c21103d914962ef85e08a2b19443b444f59aba3cd43228f2c842313d4108447b8d7a000a21dc525063508460f685790421082e6c48e5304163a32108c21103d90a662be8de30aae37ca108c29908760aec3de843b0aee18e40008e971d1e2ffc70f8e9d1b1210b4215821107860fe4333885718fa11ec748443b8c7210ec2ae851508561f7443b45158876350c7938e971b4e3c0406c882d1e45114e5d9851516950a660f6845308561f742bb8fd3031a3e3c6da82e30c7221dc108c3f9000204c414c82111d1e34a470f8e9d1d2211ec48644539fa606347c78d431d2e00041cb855d13d2369c06c84531086145c46b49e98492402a4f3c4050bd61eca4f2cfe7062d27860c6884b02e927760bd89d7a14a197a26ac4d5067516e6090816500b60082292cfe70a4916562dc85c109310ee62ca83b893ab153c38e443b800210ea4e7c3a7098a156a4e4c4c509310a1e10382868bc3178418549c78a6612624e1c92d0a4624c24c7c4bf06d511962fe84650b1a263a382c5430e0926fe0008e96937b030482c49b7820a097a1dac71905ea0ed457e48f1892a23c24d6ca991526111c54842bd94560af4522499f888a112c566497f82de05a40d1471b89124142084cdcf1d5a099c7404105820a0422321c54b09a90f2613e8642826b04d438d83d5079125ce25887310c9e14f24b6ca3f124628ca4b5cdd91dca099c74348fb9b9a3a7c1338e7e8def1614729450f8dee1632205c50f0815144e2878513038100ae015802f005a35a22f2c50111f515c62b885e4900b0b9c402494ba04e40843a049498002268a416c647105924e60298e4a924f19b4308459f8cea19bc2cf838e92373ab46e783d71d4124463a3832a9207) (ReplayFast.packedGroup 6 0xfe7548eab1d5a39547508ea31c420c4c25f803e852f3c1477e8f071a8208c60148230807f00fc39942038526076c2c541f7852e0e5404a836702e242945d98203031e102417482e306d236746018c2717f6304c5ee8c1f07a207da14bc09506ce080c0c78409214a0ba41718bb302e20f046ce86730cb60b941748c2717f6304c5ee8c0307a2191414b81f7150e228c544869113f10f060b88bb3012a0d9c1018409214a034422190c30ce6196c17283c1184e2fec5ee8c0304ca191489a43c1831e01441e08c39185a2f843bd81e5162d0f060c786730cb6114c1e086450c8e45e467d445380a22f8c6388c430ef6079458f43c185d20b8c2298bf704ca0f02229c05105ca0ba410d829713f1110e1b3818f218601446098bb317e2086c0688ce51a3a2cbc0f28c5687d70fac216443987d62eba204c67d07cf13c45db43db89ea3c2478186411e0d0efe0168cae877312c42b986c687631334216804f009a06dc4134349895220041a484f6869738ac70b8d750b0a388a0c2ce831ba2099c75e410da07204340c242b382b2166c15943498c061a6a099c91502650b5e14082848583131c15cc4ab22e5078632a81e0853712c43fb86b10582078214cc56311a909f6777827d1d16079469f91371b3e03640008c3d0452213213ec2991df6079c77c81e51a7e00a413e4299922a3bca13ece8b0463158c24e800112a211f4293422983ca06e2109c16f0c7225fa108c423103906c643389a6832f1bb414d82810571055e76e8d3308723b020aac03d0a55003e00784428267079c108401b8726006a045ca0302f5006e1c489150036084c32f808b020f468c0bd408380be0a4a00dc10705ae0b5415d821301163f2423983950f9a006c0ba836d032a065c0ab815b04620d645e38a4d0816144c86285a10b9e0a4c0d290d10106261c5488a6f114a2a5432689fa8107020c56a892d0b8a2b0a041c69323161ca439287bf0e2e17d44d28a7d159641f4505401b872a041c16b82bb0426022c7e4809504520d7c3f0801b0842107c3068b45077204d445b8a8d154e15bc55d401b9f9205a41148395014a02ac08382d705aa084c23982930266020c8d18b45207e195c229801a8107073c13e401b851208ac369801b0105041e1ca808b1f9211cc083817502b6055c0cb82d704261f341b6823106b22f1c526848b092a14542e483c30ded041e8d1808b04260b5c8618095057622ac14c8107151a2a9c55d856f072a22da083c2130cae18a4316861b207e2d141148169012a0b5c16a82bb01163f2423981a5112624d41fa879702aa0e741a48107050a218c056834b151628cc54b8a6f14b22a542a081b086970d2c88c89890d1e2b521a5c88910f222e45c588968613195c455862b0c520c22114cb470427022c7e48473226e43040ba8d5107ce022c7e48473226e05d410984b306961c341b2839305aa0e241d88493092a0efc00f855b0caa08a40e781db07b6160a1dfc4950926271426e846108510ec61f3808b1f9211cc89b8175042612cc0e2801506961c3486083650726195432982d705aa0aec1c4835d0fc2146449a83bf026a231c20481db045222dc50283b114ee193455d44098966102423389c6881308a40f688dd13510556239842914a60fd40aa80e50c4d0f9e482808b8cb20d7404543c98812068a045c65906b60e5432c808b046303fc7e582d5204103fe1c483fa811708c41e48bcf1ffe03fc32c8fc9003e101c1749027045a0f9c1d3808b0cae17fc38a4407872636721f3d027045a022c24343c981fe0f2463c90390c52195a1e4c01f02063ffc07f86591f9218b44098657083e101c2ab83e70d9628aa118d0a504610f163b18318846303fc08884690c7a197c32b81710c5a18a481c823106c727b41e28a1484631bac22a87710e721e7c11883631d7a3aec5908e5686c731f43668ee6846336646c684a7062503fe32c81111f9211cc234863d0786069409183eb07da0d8c5f588f305ae059c8108959168a195c339839507260e245268019011603fc19c8271079208c46ce86eb08aa1dac3b88f8d0e7215944b08d8f0d3e35d2375ceb71dbe397c2c28d928793195c33983c90dd61bde74e8d890dee3a3a4acc35d0cb123ce1ae865e86c70d8c465c1710cbd22ae4dc86568147028c7bf4659915645e432c48ab82e20da44eb48639332261c426856f13450ec64cc8987109a0ec44d1443188622ada222c44512b120d65248857157100ce01988628b1b3fac16c45738956193c29785730b1a2722183c79d221e232a01fc307007d1ee632f885f0cad1e5e1fa817705aa36123bcc01f222e36722c1cdcd1d1e39fc3c08e9e823f160c07a811e89bf0a4426f45c583521712340cacf063e2a52295c3e1122d089e0b28834803b096412d801d044d10f620589ce8443131c3dc4189875223cc23a866d031108460ef81e9042101661108058840b191c2954145828a2e1c34084dd040a1de4286902520b2006421e83868ef303243a041458ab224cc0a2468187162de22b3c2670acd17b68bc89048bd710142f544178662105a05dcaad0176281a2e1c7791d7506e62e19179037202a4161c1b31aa205e20dcc1e70372170c1ca838d015217b481f8611007a0b0c2688a17084917b62e1838d015206e488482d9007a30d40e284d1122e0db4245893d21f9)) (q (ReplayFast.packedGroup 6 0x68a1e4c051079109861e9826087ff00044a0884d047a268a1edc19b0a7d0996028843c84c7098c132813885ef19b417b432580a2131423381ec85d30e4c00d8abb157e148c4cd422583f20892173c5910d590b8e02884a90bfa13b439885bb05550a6e1f1813884c30f4409c424f803e1f34837829e8437014414d41ff908e40542d841c18c160c920c7cee51bb23a1c3c08eb88143014411481ec80a324540e08bff03ca070402880a1097e063c17382e31626448c1b540a185d20b8c14f80a11831070617482e3053d02860f38bfe801f382c0078ed880e318342e5400383ce3d8c0ed81e51c86355402384bf0382009c038800304322bec0e54003814239dc03881e51aaa070401381db1c86011c75d8001010e000c6db40a183ca35540f38f6303b6390c75d800103de086c36186e50dde1dd47a780a106be36da038c1c10222079c7b181db1c8607946aa8ebb000201c406c8db703fe021c12741ff9d76007c4dd822e838337ec75d800103ca35540388f3d031e4284852848d097208a401f8db701b221141328ef114e60a3c42c85a90cbe216a038cf5b03ca35540ed8e431d7600040f38f6300e23d9c8d1860d1b6e03640508d8b002611ec3748cf10432060c0ff82d511d901c675d800103ca35540ed8e43031e079c7b185a1045201c46db803f1bf60704127ce7704361b0c37286ef0eea0d7c7a741c1a016021c1c8830f04320a547788cf10e02159a038c18f0b4208a475d800103ca35540ed8e4303ce3d8c06c80a1003e21143f1824f00e201e442f8f4f0382408442c82d50b52216a127c025097e011c0de80970d6e3e3434b8cf11d4e03c410c8271049e098477840a1804a036404a80011cee28bc36180a1012d064613181908007303400141f589f207d21e0c3f910a1047e013811e80cf308c39e86b50e663e3425f804719e2326c4fe91111426019a1ddc36d07160fea1dac8cd095e0f4c7b743b19c420eb625088e0843f150c10f439d9a523a3c7488e9b10f6308a1bcc4a50d390cb62508c5a857f00541d642b5895a14a20d5c44b035507de2f484168313106c0c441bf915a11a40df416b82d607dc41342b39f7e0ed2158c4ab08c902360da808c82bf056c84787d1069a0e241c58ad70cde20b40af8acf0d0e0e341ce83a9056222f45618387035e0c841ff892c8563063484580c6853f0de41cb8d9a835706ac84a42978d161a1456c42818c6e0d74510838906ca14ec23a818b16ae2e1c13c850d217e00f40088013002a2e2431784770ae2161c19e87cd1daa3b1c3fe84311d9509e6860850d137a06cc1b480ee848319e441f842a8303141c2ad416382c61a343478a9282c72b4434a8a96827309e409c8e151bba0604709824102c509fe0238029094a308c25f873311aa0894389836b1f1a15840d38661193504e689b81391a2a37740008d7101b2293c4264239894208e2120cdf303ce090413cc1391a2909066ee824106ce35c2120ce1304820d9470a42418ac6127406c802500020d6c4588dfe84731b74112418183ce37ca0b1c2311bf904e66ee801f000207a409c89a3218215ea09ccddd03d2384c2b190c11c29040620f882a81fb01248a1832c810b06540c6817480bf3f6c14087dc80b319bc5ed8bc6807f42940fb8039067e4284245803f010a1b8c0b2816b00b2017c0f2866701fa040449f802113aa2894882805b0df2020a080d137122a00fc850848b0dc6016402f90a5067e079401c817102ca2d2c0808121056a29d4826866d040617c432f87cd100e263a07ec16b02e205945a5808503ee00e409c810101fa29d43f74139927e008438e910500b62424041405f807e428424586e302d605c40b28b4b010a123419f9137122a42940fb8039030208e42ed893f144a00840d183f10b72017c09c83bb14e6058a11cc65f0202040c09082b502c61c7c23a8db50fea0904508844483034284245803f0dc601640b8816516960cfc85281f70302040409082b513720ec45f64181807e0214850848b0dc601640b58165067e07dc2ed81ec807f05c401f816b05f9020614f89a4807f08e4852913702e2197c850849b067e245401c818103b614ac04081010242243c15e803f003e08ac3bc84070d7500fe1b1803e810308e401c81810a56076c852913702e2197c0b581652142126c19f891503ee27c451283c30102068c13f8d9d007e0af44878279056509fe1e1865f0fea43a415e8379007d020611c8181144a0f0c0ed803913e214ac852913702e2197c850849b067e24540fb819b010216e413f87f5222a0e4c874841908560af43bc803e84ff08e40c08a2500720f0c0ed89f10a56429489b81710cbe428424d833f122a3674403803e8303429448a9137067e42842468171057e2fb40c081f702ca05ac02a81710072243c15990e911fe09fc04082b083030f6c32f8361030200043ff8296857f07dc4054239a14209240ed8443014a429489b81710cbe4284246833f122a00e41e0891708121c7c82589172142126c19f8915214a080c15f8675222a00fc115823888870294852913702e2197c0b581652142123448a81f7007242cc50c83c100aa27c417e82bd06f23a92204c9150be2242430c81db03ca0a441158779057a263a1e0c17103ee00e448791690566431c17f85b9126d0b9639984e30e69060650881811461) (ReplayFast.packedGroup 6 0xc4072803f173d039603f8ceb005e040c1a24031814601fc27180e5005e0c9c59d807f09c600bc193803901d633cc0f18bd300620594656833d062d059601c909881d700c4271802f064e01fc27c909919590396051803900fe039401f8ba481cb138c25388830ee2223a051c4e301fe01fc5be8b7116160f44442888306521dac017800503ba2d2418b83468073138c1978039053a028c07283d101fe01fc5be8b0b16aa07a45bb856309c62214441876d068e3e7c19640e588be11640748b1500020e541c689aa814703fc5b880e9166100e619780ff00fe138c22e803916be325c6458b9101d603943208c09000205c4113865f0146270201cc0ff09c6059419b834d07a20f2c2758b71199a00e4295434d8052138c1948103064e0d161af8cba864f129c19343378052138c44e832902060d7c65b416580fe2e9466f807f01fe2df4610800109c633ac1e880e501d6116c22e833719a60f840b283c913620ecc4d7433789c601fc67583d10052129c445432f865e018419b81b9188d0d0e278833d8e8e3ef219bc02709c6044427584a700c201fc22d83190e6600143ad84f1079e023c0dc8c60811f138c25383190e721dc40818883199a32ec653808f19b10cbe088807f09c60a74275802f065203a459d810306be2cb2194c4e3094e03fc03f8b7d16e20c9e1e28882853b03fc5af80e91645040e8dd834281ff138c19384a3020603fc016888106321ce43b88883199a040c07f84e3064e00b425183190e721dc44418733000a144c65d8cd9011e329c27c84f1062e339c59881e3179103fe14e80ff06520d6c1048cb686530a74081832709c60ca465a83a10eba1dbc4418cba86530d6c07fc4e3064e0ca414e8c8102060c9c03f84e308be1174645864111061dc43cf8b2117ce0cbc07f8f15069a2b8c1d48ade865f22a41a6845f08b2289c1d48adc8653320c4428c8a853b040c271832708be0a743a6877111062454645410389c60f0c1948103113a2ebc645431788be1174288410394360ca41e184e3064e128c64584eb005a220466681030a4e00b4446831719761ccc047800509e2329a194c3c309c60f441e383d5065e0ca45d78c82865f0f441e18baf190d0ca619384e3012a0ca45d7807f18f6023c1b643298c82116c22c8baf172211443b580050206143c024845f08ba32fc1978c910982077c5de432780fe0c9c64b8a1b00fe0c9c64b835b198601e403f845f08b60d143a6877109ea33aa193c07f19be138c253807f064e32b41948cd3011e330c4508512811f10141bd8339144e023c239805a865301fc27183cb07421d7c39c86cd19d50c9e03f832719e6138c67586cd0e66001427881e916750c9e01684e300fe228427c407f86ca1454271835d07ae12a41b48b5f00fe2e44645887f0e9a1d243af8f9b064e320c1e383a0864f0cdc63d845f08ba0c9c19486a1192201245de81e316450cde08183e112321014249848d066e0cf41c087448a2b0f5c27184a7111a1452293cbf91661145603f836922f22d0a254c3d700fe0d941b484e31132129c44e851316dd0f5e03f835d22f22e5a03fc36506ba138c22d845900fe32041eb855a80ff138c1b4835d06ca12a403f849f0a2a14d403f849f0952145429344f588b6116422744a988b611645af83d71f7a155c5b8407f8a7e14a45af8b6716ee12a42bc8fbd16e21ccc39c8faf0ee201fc27a8b4f0c7a2de2294c53f08b611642948c810ab73ef465d8557912a1ce229fc3d70a6b0f5464545298a4e129c289452788b6116443f889b191514561eb851390fe3f44651450f97f22c8a27ccc010e8e0c9a27ac45b08b21132275c3d107ae2e7a271c4e319fa0d9464e8c290002138c67e836906ba2e0c6638079005a21fc3a886bf013d138e61484e309d6331c1bd851908be13d459e893903d233dc2b1857b155d13d627184eb198e0d6c64e84f5170603641cc883b17b113d6275835f198d13ae27f8c29000213ac64e836717060d0c03c87511f5e1afc3cc809b119e2cf40f48cf689d730a4000834309d63ebc2b1873319ee24340f48b3c89d70d0c7ca837889c732c42718b3d03d2138c59e84eb000a1e4427a8bd9098233dc65c8c2889eb138c0ee8b3c89d71174350832717b2078c67b44e388be11740248329000a1ccc48684eb09c62e0a275c45f08ba012419480050e661d0c3a58025053a331c7fc84ea89e3117c22e887489d70d6c64e44e386ce327226ec15905a205da0f9c83903e62d62268c1ad101d11f629a852f08f9119e12588ae812709e41ae8092869319ec233405180a20d221dcc0510771131e0288a0084270144109422980a208a2108c0510421089e02882268147014405144c580a213720dcc051037112e602884d0895f01444f5440180a2100213dc05104f512b6028882e820b0144082449b80a21faa158c05105610aae02882aa834301440d0440b80a2102a243c0510a1d0ab602882ac84af014412b442380a2108a23ec05110c111ee02884ea88ef0144387408980a2022223ac0510b69119e028897a88cb01444a2405580a201520ccc0510331016e028805a88c701443e4446180a21da2229c0510e61111602886e0888701442cb443d80a219da218c0510c4d106e02885da882f01442d7441180a2405a204c05108c5101e0288410874f01441d341a380a2)))) (q (q (ReplayFast.packedGroup 6 0x4cc2bd405b80b2003c02d9117093615ea02dc059001e024c00d91a3096e24544ee8651074e05f41b6834f0735016602c80930036016c2bb839a80b7003c02c84ab10de229a02cc00f00b215542a8859500b601fc49e80a5179e448411940a5801e16441c78559014a1f2c0a984b50f4e423c11940a58cba361203fc00f00b201fc2c984b7071d01fe007805b17aa01642aa886f0ab219d47ff84b7038a004403f8411234901fe02d807e80b3003c8d1805900ff003c25b90a5003e19bc33a865d17aa2cdc6c58915064a07b40088013002a088c1b9841112de16441e686f680b319d40078fff00b6197402c85bd052642940ed8d8b17aa005447b4059801e362c02d865d001e00541b980130cea3ffc852891503b62f541b682890816016414985bb22ee0b9c265886480b7468c0074019882e1332007c01900fe003c0498fff0c7a0294053865f168a245416a805b059236747478e9f1b9a0e7c73f40a7922a01fc00c80ab014a003c05382c90b05029e03f80931ffe14e46ce40a5803201fc00780931ffe029425989150156029c6ce801f050614bc2568193050d02ae81182d5216a05ea053c019014a12cc03f800f226e42fc5ea8011002a160c12f8495050e077c053800f00363a3c74c8e9f1b1237342c186cd1b0a1ccc1fa8e951d2e1d6c1e08426814b006403f800f01263ffc31e865f168a245416a805b0306367405090c31d1e3a6474f8dcd1d360e7c73f8d851d2a0d7c2c081ff1d2502863dd86f68033024c00d8019073645e432f816d02ce0b54465807f001e245485081c303060db424487a706fe10f4353841b17d90066099801880ff01fc049801b0ab2153c1cd407f80fe02843f98656814314e403fc0930036028416a80a50736409c4a59021122a199c86c836d03a601fc5f480ab12c5029605082d50126006c32982a903a214ec299821112960e6a050c5ed0cbd016e2be857a80ab10b4075400f801e079c00cc01907b215ea00cc09300360e2c8ca400f80b6197c16a903f03b6015400c8fff01422f54007891500360a4c1448d850429003e0498fff00b62d140ed865f05aa24541b690210456367400c83f7001e397476d8eb51b222e5476a40a180b6197c16a8b45207e24540ed805500323ffc00d803b072208ac17880a1014a28b2050c7bb0576076c4db83f51b0a4692041c4bf05c9016e00d809300aa3ffc48a801903b644dc0bd82d513b21eec15d8bd5052604dc1448d8507ea26da02ac01901263ffc00d863d0be20a3c0df80550a3224540f2913703ce12cc0ed90bf1266005402d853902f61eec38682d52112096438289df12d6020c0c2405b81263ffc00f87870f9614e44ec4055817a245402a828f0be200640498fff0c7a07940ed82c900b61de43dd825313be0284041818e8143374475e8e83030a047a041c9fd005211fc25f87b71c59016e5a2822b045e03143dc40558c5e41aa00cd179207e006402a80bd0c21015600c91790cbe0b5481f88cb1ffe30d4149803d2142076c101848d07e20d84457890306aa462200cc01b01420fac8bc8fff01420a4c32f816702da0b5481f88cb01260db405f81030022006402d8055010614ac48180cb179e25ca081c09322f2232c1b68fff01420a4c5a2903f0036040c2bd803d040628641a8839a8207088442940a1a2f2197c049816702da0b5415d88cb1ffe006c61a8f15168a445c0df811106da4084050877902060dfc0d181270f7a0a84238828d114a2a4c1b889fa82071be449e8a4c81432d14050822c817f131c3e940bd89e613b430284008143409c0628a4c812702a448a81b301263df40bc89771fe1024e04982d5072e3ffc00d80a106da408412740a1803e0aec000839704f241bc0ea40938206024c7f880c1017e02f47be82d50e1a095401e833f1b16428424b80a1207e1224208409380d606cc3a7806d0206039c21e81250786059c16a841b03ca024c1b690210ded040e43989771aa103fe2e3801b085903ae46683b504c2381a03fc169042500c603f91a3006100e64ba84ab108200e424c40e587be2dea051c579077227ca047c15b12f101fe22f845d08b201fc5608389155101fe48a803108be116c22c808f00fe2b1c556850b02b60dec198830d06d901fe03f80a2811f01fc22f845b01ca06dc0ba815b011d039603f8bd50062117c22d8459158e2ab4285815b02ea063425b8357071e12440fb83870f620f7c216843708c1028e0db817502b6117c22d808f87122aaa03fd0a5006100e62848408806303fc01c8b7101fe00e40478b4300fe2df401884e307aa21f41ad8b66811f00e407f808f16d601fc5be84e3110a2dc2047c03107ca2ebc018403986ce00c607f84e3007200c40478b5f19160f5401f8b90811f00c401c80ff09c60f44275803f16e100c6051803100520ca4047807f06be039467581031975039627184a706321ce43b8807f08b61164193844d0c8a05c463a408f814600c4014807f09c6116c22c80e501d60d0c3ad83a1011e3ef42ab8cea81d7028c018802909c6129c3ea40e580fe138c5cf83271749028e07f807f09c62d7c64b80e5191500c607f807f09c600c45af8c971916028c072c87d06be3202051c0311646322c07f8b5f0072138c1ea80e5172100c601c84e3014600c41e884eb166203963e9804f009a05aa018c0a30072) (q (ReplayFast.packedGroup 6 0x76c1d84019a26e153c31f801f072e468c01f855d0032375c6e881391b92376c28085b2803304cc00f854d02d205bc2a581990aba00647718ec31d7612f44da40198a9e18fc00f835f0b3a15341cb816902de152c0998199072600fc00f91a30f76094c15d824f014e157400c82571d6e3af4320846f04ee248212bd1a3005e0c5421d873508da3e7c0ed82591e8a095c68b42599dca16cc76e42578476316c712424f826615ec8d18b44849300a418c423b805223520cfc693033d08e622984ee81fb0c0c07e420d841a3342119c53b098908c611d8966845b083c2f2422184420ffa115c01b11e1089e2928610842b003c16c415782ae3ada105c17f053d070e2ef84e90c8506861a78386832f1bfc1d341959216404427682b082e7178c4be413d825e20c2098c16f02d2105a020c1c30dbd005635e81310002082c7298e990966428402083651d1e26fc09e8e9f0b061b3439981c521823ebc00a81730d6223c440087f7080e0ddc12f825d032e21c20b9c653064a0d7429982af1d261e5474a413d896606840f086550d621182020c00100823a5a071c57908c604f2020c1310aea00042bc8e9b041612cc29c817301c62cdc2318041201216346948e8f0be211841b584bb05ed05ce0988539218204c42ba820b0966428400083650b06110c2c687b3054e0c9209ec0e300224024438813d08c9049e1028d4481b30e5c000884d134e26944aa88eb034e03644c382150a321c1a06cc0011fd60a2c82582d1010102de05b80011396290c1138293132a28dc135822d0596274a05bc22102fe007c00082270526073c51b895d0456066c11680b7139a256c42a89910b520b2c0938c1b01b1049e14485cf024d0366113829302fe08844ae818d032a05cc7be40b782fe089c0df8001016e03643e287c70efe1cbc2e688e321da23a206cc227003e0a4c0e7822b146e08b4000817f037e08844ae819b016e08c460d818d032a03640b9817484630a244aa85cf0e0503664ae81cf0002212c10189ef0b9e00f42c540b78d1a089c1498a37045a08844ae818d032a05fc000899711f202dc15d80d902e700fc0bb40d9800205fc42d88f9031a06540b98111109633e42e3820301b210b46dd422d844204cc0bf91952099089e1458a508443000411082238522249a108c00f042108860bf87cc842b04cc48e42138d120bcc325421180022742063c9630042031c1998929070d0826243900c840b079411491a3071a12dc39f8291072e12e425742038b3237020ffc7ed20b507de22b8a0a83eb1aac3e741e38c9e0e9a0e8c42d012f025c6a182490dad025e4f489bf03a23c940f18f271b4e009403085e11d2e077c099824906ba3c6403c8097001e1adc5bc898d1f5239a446b81f483c701842f089151e16074479281df073238ca0e8c1d109ae3a5c1c2801f000215ec4d141d180c23a5c00083651e160da46d385e10471070e2e8861d0b461a0c0558fce8347059c0b681a28383107c7e4417d8922122c0be41b98f1e05ea0cfc68f0d122c02085c10b213d05f609984f6827b06e48268537027a05f445a9137033e074c7c741b98a6241320bed04d0a9e14c40be853704ae04f20cfc19513c1026e6e681c11ad637b400081b9038637c41ad8de700f213fc0cf81e9175e343c04d86b70d7e3ebc3d18b0d0f260a6c6f441c386ca06e60e08d6b1bc606e48608d0f01b207446f781df038235ac00081b92182343c6f1835d1bce01e404d86b90d32036401689931b8906e66f18df1094a07046b580010372343c06c86dd058d06e60e18df1038235ac26b82310372343a0e0c3691bd60d9c6f18ded1be23734000835f1bce07040f184ff1bc612947d082050c8237840c9813883c71e8439d81e9121a343a0e0cdcd1bde158c11881c11a1e1e6c0748f9f065a24ec6f241c18002158c0e041d7962232fa0eac433177d07460008238838707a46f741c186f20d7c6f341b9833e378c0168df11bde07746e682991b89067e6f78df106b6379c6f684ff175e373446787991f5e2c346f483dd1bd5064e304818f026611dc38d418f82660ae20c3c1b509b906062d6813882fb11f4443405f8fba075c02f4179877a1f743ce416b8a7614cc1a440fb815205ac1c680fb0cde19d40f4839706da3cdc132416b871a0e5c26182790302077c15b4165815212e207dc4c3072e0c8c07d8165116a2eba0b2c553072e0c8c884829f072e03ec0e087e91d2d03ee1b2835b003e0e3433a8397064607a40dc8615056a2ebc0ef8209078603ea09bc955148a148c5204127835a2eea053d1a302660e4c1af8367226e23142bd8983168a177414781db0fea0e5c2ae896d007e1eec0539075113e20d208fc5bf033d030e2678335057e008202dca0700b622ea053c18512d60eb451440a590ba296c51e8a77049a09f2049c41907060f6a00cc16902de006203fc4a70f15016e05984d080b325544ed8a3f10f20dc4520400f801e016432a90a51209016600791a3014e029403f805b00b2024c00d839b001e16f42e08fff122a27741b682d50ca20d3c81088050526030a018c0311c5d019e0188066820700c416f40cb80624472062c0310da902fe0188186817b00c433540ab80621e22053c0a500fe003c02d85bd01263ffc00d81bf130e0acc396877f0ad22682052cfff00fe024c3e6407f80b2) (ReplayFast.packedGroup 6 0x174000800f0101023604483af01150176044875905163fec02e408b80022682044c95708d200041ff88eb134a02dc3ac827280bb3bd456740458b22123a00ac00f024e082c0938807024e011448a801501a2017474e8e8f1a523a3401484a5036602a416c808901de362414a873d018208b435f8e530132145c03c8e9280bb049c0228915072a00541cb80d11e8202b406087d703ce248423880e30a461a143788d371d763b8c0238224808b01741ca808d1d0a01142298397001e2632022c395011a1094742800d0116351413c8015072e01141b4841510020d7412a8d5113721104047883705b206e40868092811f00541614045801a005430981e3008a05aa046c00d002a022c046819506d235440cb8d452226005412a870d106d023600680fb11c9022e006839503a102263f387ad1a0901b606d8a5c80d7032c0558a790c42198c563405d802a059202ccf2b1d32158c796404985de1ca43df88da805700044d18d9d129a3fec2238ef4802b0054010c17f024e0a7a00ac12701d200841ca802b002a21aa015cb370451008648a806b00da03a407380ed071a09e41b6802101220fec21b820080430e341b6809107f6008421881608047046c0c04013802604cc304801b03fd004e26b8609002604cc0c780230056012402e8acf155a22ec11e8059140d0176000884d0002268c2d0857f01a901265588ad5117e2b4402c81f6805704cc009802a804704cc009802300570dbc1cd4023804602540c98609085a0fb40bd40238046039409982c10c12004c255843502fa0e6c1c3819b0f6210aa011c18f02660b04304842d07da0f0c264891503d60d7c6cb8d8d005635d46c789110635004e00983971019004e0f5802303d2182425583e907be468c0e28d5106da004c296817d071a0d62011c3970c1207fa008c6d10eca1efc08790770092004200fc1af1185004634482db107a20cc2e285d5093e316c25e85a30f223e7c00286df0c3e1abc2a280bc801b076c00685ed003e00441c585750a6e14c4099802304f6081c457833909a9008e02e801f072e0e2c1b480110a6e04cc49980cf001a29d40ac85ed001e14c41b285750726157414985f1107e0e9c19d84d5054e18cc25d83390112089c11c80c300460a7c0518e751d69022625d82930be20aec895841d0bd611ec0b681350d6623440158185090a25aa006c5ed003e00441ae800f0a620d941c58575072614dc02e821505220a2c00b8089085610b41208423011624cc50c800c8117134c0ec84030c7501761b4801f0a9e076c8bc8085045d004600890be80b3074c333400d8522007c2ba8133002e10b4215800d13ce0fd200fc1e503ce022c047839b020e0d741b2836900ba0a4404680c9003e0a44145822107360dbc216842b018e10143ce83e100b21fec052896a818f0fd43d381230242031a064c00f0c6d0236148835d06ca033481387410192005c202840d085a0fd40d1808c80bb023c3e6808f0116003c1cd805d0c6e409a02ec08f0116003c28c880708e2038c1188543152622940d7805c81c727ec4918a06814b029439980e318463ac472b8eaf00f214140eb40e39a7234cc3668d2c814b00147d780a5197e27d469740a59d7e1a9472c408f820e08a2045c3950036086c48a808f020a08ac045836922f206ec0ba810b0269022e08280e3011e0a44115828b011629cc53a80a48117023c08282910516038c0dd822b06d2209404580a4820b006c7e481050526181c1304105811e0a3c082813b0286006c0a287cd12bd050e00d81050276050a0a2c2bd036e3ecc33882571375050e16c81b70e1a19c2082c1e7011e0a3c214827103ca0a040ed91790f1a34c43b38eb51c4e07d476b408f8456023a075d17907ed023e0d2835d01d612cc04782fe81d70da4210801b22f20154145825e80ab06dc02a40e381c614ec00d85390522081400f82fd085606341cd89070a060cc43f840e38a76006c29c8915040a0a2c14882d3003e10ac216839b04660e3c1d583f513ee167a02ec77d08e101560ba823f02f5005e00b8291002e2d5c00f85390a6e0d942ba8a75036a02248bc870d0516050c02a81050149007e0079179002e24541b4821b07ee03ac0c388f1036a05d40bd83770516029200bd0c1122a3f4c0c68d4509662d5c00b819d0a0e14c422987f11012149200bcfd3031a35142598b57003e124424a85070a6205f422980170fe207b402e830b081e279200fcfd3031635146da84b316ae0d7407184750a7a0e6c0f68653064a07140a284990022409c74b81d9003e179c16b40e3a142038c1fb80eb137e266a0cec259033a07ae255813303d607fc2fe82aa83d704cc17183b883c316b408d864921dd04ae2d6812a821f06a40878b2a83231b9c142405587860152051c0a3214a07ac75481e11d0e245475c8edd1bb20f4c07a819083d7041c32a81eb08c63c7a0f5c60d1dad078625881070b26245429c848116ea18340f583f2820f078430082ad020d07860f08107a14a041a051c60b014500de01b872084cb158c4a442638856025a130c4b30555097e40088f1096617bc1554259907e185a0bbc1b502b61b640bb8257815200fa127c2691b950666131810882df0dec1b6416987ce00661b391a30cde00642a7863f21d2003c825801f02660e5c01f855d057a3aa4750891b1d1a))) (q (q (ReplayFast.packedGroup 6 0xb62ae805d222e04cc053838b00420224472803703da134c414802c81130174473404980ba04cc4c1813300ba16dc08f4045808a0e5c01181bf051e007c007838b007e008440382ed0e5a01243918aad158e297449590ad025a0752024c0211246007a022c397004606fc00f800f004201144918ad3157228fc49585ad059643b408d8648808b10bc1cb855d004606fc147801f001e04cc1c5803f00ba22cc2f880210786010456988bb0be62ab451f8a5d1256113c344891309a243b409687730eda00943968725177e1afc7cf8fd900ea027c27290a9041e3b8a020c0211245007e0078133071600fc011805d11660e5c4528a8b15262a642a38687014e007c22589ad151a0d4c020828f060e261c05c82d903fa104a020c757068241d41b6882d07c626e200fc397004622940d7802107162a2c54c9095007e1ddc3a990ad06823f6485480b30d0e007c4c38807041e32cc3798a910c3641d201fc05d1166008c010839301c5008e099805d09be441c148818b037644542bd8901006e260430b838b0a9222d40f684d3008900464d1808915ae24b401f804900222aec0108a41059e008c0208a94804701240118ffa8113006c024cacf125a0224011801115760be43c28a4100922b5a044c01115762b3c010868108960222024c9a3025629ea01fcad50022008c0078ad7012e10a4216804905f62a54046803e809300440118097085a10a40078ad715aa0aec01f8ffb152900fe0088abb0b4e008c01082ef00921c9452f8fd90fba071c1c48aaf1092073c50440238042008c567808f152a3efc396877f00222aec49681ab0111008e011803f0576004455d802105222a544968a410083139c0e08ac28047268c008801b0b8e2b5c56a8abb148216ac01f800d004224b4011816702e224f40208b571dc20574224815510be10fc5644041802224b456a8abb148216ac40c881b00422a540d483750bee21b42e985d1093a147c33f403f807e004449680410c1a03fa020c08f152a29040088041157500fe5208011157624b401f808f152a01060498ad70046095c0204093801a197a020c1a900222aec01085ad0596439c0208ace811f004455d8a41125a046c0078ad70522081445e81a700222aec56a81150516297a020c01115760084644801b15922b5c2248212807f004455d8a410042003c56b85c712ae2a5416590e71f922b3a008c089134629040208011159e24b401f8ac9088e0b3c121895715a901060078011159e00fc5648ad7088e2a5401089a3059a40ea008c92d0042206c40c8c6f15aa010454a801b15ae00440d28ac2802306a40088b2a808331bc56a803f159200840d2892d072a2b0c45e812f034e0e2455780b500821b0406f8095144629ec16e81510189010600d8ad70d061efc37d8a40807f01040478389155e02d40c48ac30042006c0db8c6f15ae24b456a81a70d0600fc15d809305a2290453d85a90df60b748b181470f8a00ec51c409395aa1a0c49681a71032206c0108a9510220046394872f002100fe00d8ad7191205dc04a803f1529023e02080d102be0e6a046c2cb1481010600a88bc807f268c16686890042023c671403b822204fc04640038042245400a803f23461eec8618021226e468c02c802b00820a2c01081db03ca44dc86191a3122a094c00a803f00fe000c0de84bf02723af469c836b194a0eb401d87328007076c805848d122a44dc01f807f037a12fc001830106260eb44fe873b0b52168c36d851b1bb63b7c52388d301e20972001c09300050106010802b03b6079489b90c3234624541298015007e1eec02c807f0082000c75e80938c823ada03fce2b1c5a190471440599dc63b943208edc808306f4189873b0e660c0425f83ad13fa00ec2d186db0a36020c69b403b86023b9c612855f008100ae805848b122a430c89b8015007e05a48d1809b015200044d1835f00b2024c01d80ab1e223c74017807f0e663ea47d780b71cd6003c01540b782d200547758210815700041328f0f0c6a3c6a049cf3504ca3cca01dc63d002a430c89b80a902d200044d1891500760d7c02c803f0136402c24586411e223c74017807f0e663ea47d7802b1cd63bac049824504ce3bb2015c0010eea2f4410c802a8153005401f900b091a122c48a9137234602a47758e531d1e23f474f8e9d0136003c168846d073e39fc4f18d8504b60fd486d81f0815324547478301002a00fc8d188fd1d3e44dc74e90c31d36026c129803b015234a412487810e661ce439a8e7f0f4a1dc47cf80931ca61404007846d1d321f642d9845509b2248c1f785a5147502a609883a2814b04b42ec80ab0b1209d2020c51b0081028e4cf8856813301dc252887681270c3c0e24091800207ea01bc09102d20e5c099805d222a00d41c9806f009e098c04b87c3085a00dc6ac83c30776008437b409180ba04cc59b8982811f02d41c48aae811b02540698175029602fa045c00d012d01760b48133122a003404580210aba00b66c48e8f005a0172045c13307160034269887080bb3a4474d89711d1d010e3fb8c408043008402e80430f9902260078ad680bb010c14f81330a9e463c000880707261ef2021c95700850116022884e808701740998043123a00346da8089095a0362044c05d026624740068ffb14a10176044805d01160b44801405d811a) (ReplayFast.packedGroup 6 0xfe0ed8439002a003401390a5001e044401f89971316254c2d680479d7a34e413f8e2c807f055421c90a5001a0d8c491802705d226ca01cc007214a003c0888ee5087205541018eb9051e3b3c14883cb11de262c4218968800f001c4d14035800e067a017c007026d00ae00389c2805334e43208d32803b3b143208ec0803300640f38a0f005600740ef8029006a009c00b808b005e108401f402f8056135c017803e806b1464050402f800e2aec4ab8035151a008c7478d891ca615ac107809880530f0c0bc87088033079c47d4009922a3af40288ee5094204e4017830100a6283c0268ead001a076c12580271c5a06f400481e506be34e47648047121a00e43898733034e044c08d869700fa00a2004c0271dca04e475e802f097e12846cc87e7042e138469e87330e6e21dc2af8f8d041a002400580731762073410e87bb0dea224400c405380a6006c013405380ae092c02982bb122a3af40288ee5094204e4017805b005607940ed8d391c5a1eec1368d3d03ea17ec888405b9cca146475e8d9902ba01dc43b405784fa04e474f81e51a72003401380531cca245475e80511dca128418081db1c5a12fc3dd88d903ea1ccc12883ee80a704e400e827d01ea3a7c0f789151d7a014477284a1027200bc180800d03ca009c69c81db1c5a06f402388d911aa34f458d87130e66157c2b081a702363e3434b81f519e202bc08b86f5043901460f38e9e806f001c01b404f894a3fa418d404d82120664127827c804f009c0028d36804f009c74e8ed90872076c0278e2b004e095c6cb8ee31d7607e40268b1a804f3a7401381e71dc5009e029891503f2001475d83011d3a376c69b802711b21ccc7c680570b86016c0ed8e2b037a011c69e8c9b19e201348888271043202cc6cb814100a2021c081869700f6398a02dc9151d76376c02b87811dcd015e2d0891503f2001475d8ddb11b21cf435a87331f1a014c1808d37004e307402b8e2b037a011c69e823b193633c402680690d1609c42eb82190166365c09f814100a217d404386970f8a398c03d80be80af076c74e40539d3a076c48a81f9000a3aec69b8b1b1c55014607b80f51d121e74768404f83ce3a72026c4bf01a6035c0128047037a30740fc8ebb060239d43d688d50e261a2c3998f8d1936072c0968a1f0f521ebc38880bf1c9e03e47d3401d854600740c187590429010e1fe8dbf0cd217e201fc05d08e9008e0d6802280730c4411240298052019a019c02110d5006e0199179226e006c045801708e617b410a82a502e9006e00680171ff6005c89b84b322f200e402e801b008605ea01cc05d003618da019c017001a3fea00bc00f00ba00cc4c6850d009a00dc813891500a2005c47888010072135c47a804f007e017455d8ab9140a150c1a980a30ec1013e007891500ba23c4400803300720144075404d801e0174019898d0a1a014400b8d9b204e00da019c033009a017400788010706015a026c033001e0034025805d023212cc50e804c8067003c02e88f1100200dc1b4803322f20212019c4b300650136006804b22760034025805f21b1012e00281ec8093163c4dc40459d6a3b5c4ff8e26806712641c781a0802b0054019403f802a06fa01bc015073500d600a88b6805b0054460401f802a2132002c01503ca00dc0108005005a00540f280351f8a077400f8173004201bc0268053009e040463781b7175e455c20b867102b60b1422283cc805b007c0f28035217e2cdc184401f802a079401b8021003e00161cd836f006a01bc02981e903ba3a6c70f8e910656001439989151d1e128451a88d90786455c04d401f801e00840f289151d323a3c00f83c307a2171c74f401f802a079401089151d1e00d403780531d22077470f81e91d3600dc51a8733000a3e3419587db06de086400f82091d3d007e008829703ca00847fd89151d1e08dc0ee801503ca00d4037805303d2008474d82351d22387c0308a3513fa1ccc002832b01c221e42d488c0803300bc08e86c90e72329418d8ee280230044003c39300320084491800f15a6006400f82eb02c600841cb88bb035a0bd4394870b15a204cc02e8a3f222a0b2c2d4826f04da044412580f5000e02545ea819115a600fc56840078032007c175816300420e5c45d81ad05ea1cb43628ad1102e205401680dd19c6001c05680af01623e3c4ae806d125d00fe1758021124625b435185d714b900b6010805a8047069c48f40198726003c00c8023003e08dc010802d0b8e10b476d402d95260e5c45281af046e2a5c37e8a8f14662a64016880708d62a5a016c1491359008e00f800f003208dc5198a99152e0e5c452813300ba29bc15e862307262a4c36781af151a1fd437e8a8f17be26b4354909480330e4c01183c3026601742bd904d003e008453a8feb04ee054c3fc8019026601742ae88df122a07940ed81c9069608ec0484023803e008421685c71309007e1c9803f00460174459838b001e007c0168049051e01141cb81bf05c201740108947063e029c45d80bb155a2b4c52e892b1226151c34490ed059604b403284d10e521cb439287270f821c4439180bf1fb21ed40e380a5215a1f940a58075043a0d04282832106da070c18e806b060a199456387df029a012a016c393003e003c0118021005a01144a3831f149224ac56982cb03c1)) (q (ReplayFast.packedGroup 5 0x8400281e7000a0004003803503b6261c00f80230e321ca438587bf001a0a4c4d2800f005a06c4403863104da119c4ce400d800a00d4009800111d617c4147800d02220052006c91503b600340138eb5008a12943b3811b23460042009c00b000200d4009886b001e005c8d18054802f00040d88008802700140008035051e005c00a4005806a001474b800b0025001604b804b0002001c01a801b004e00644358bfd1d36001448a855f00560e2474784d313320e741808803003e23ac07989a48033000401a8019002f00cc21088eb0236266a009c013002d00460028d0d1bb235a46e880110fcd00a60078070802b259400a812d11d500761b6838906b1006604b800b0135005e48a8018802b001c4c3883111d5002e0108257000a002c19f81110872005c852815506c6005401b803906de055c00e8025801e00b200ac017214a10e40058111002a003c0168001003a21a4770401d801a001401380290c823af413f81db00fd005e007802d002e253c00d846c802f005c007843904ae00f42108125005a24f400d838906da11b4017884e802f10e412b800500160cfc00b803700720db40fc836f06fa00942f8800f005a00741f6884f0092118200ec0270052249400e40258872095c19f8005007210ac1fc839c8017001419f8d351dba305c00082570872365475c8025007600348528155004e094c02c8ee51d9e0d8c18d804f08f21604399873909fa13ec3ad87a509061a2c01885d5074a002c1df403b867e3a6a00ac60f0002108401080148073005c0b78036806b00044aa402f892a0edc1ac401183b6020c6e1400180360004013800f005a148c008402d805a00ac569402d805a255c0208a98805b091c016801115b223243c1872f0eee3f640d780211f7e010c54c84d705161d6450680b3006a087a015c00f005e00ac56c4035838e012a015c02b001e2a641c4800f005e00d401f8021036e004401681a905ea1cac3d5872d0e461b14394876505b6208c4108ab3016a3e8c0f9894320d215b4268806500c6136c26c84ff007601e401c80fd025220c201fc00f126100e609785c52206419c418402f801e24c40158a9918de2afc0088021148a00bc0e08ac4805f046c09e402b80423fec006802720060b4415d800f05220a2c0168039034a269c56c83890056069c0088ab3158a00bc531882314fe0a5c41085210a3a150405a85d5022e093440f8fc302061d5404e8625029e426a01cc00f1ff60a4401085c715b22d5c7fd800d004e00fc01c802e807f3fec00682e9004d00e62d58009122a05541b14015807200540068027214a003c088843903b600fc1488203008d) (ReplayFast.packedGroup 2 0x940108005001a2d5c002800700260044000800f001a006c14580350016005c00a85a9001200a447683df000612dc4998081221e007200bc007001e0004008800b16a6080c0044015802200044d24013801a400c002401192ae0012006c001000a088c003cfeb000b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25923 : (runProg 6 (evenMask 217) (s25923,get4 s25923 0) p25923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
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
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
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
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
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
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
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
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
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
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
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
  have u14 := (R u78 Z671 78)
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
  have good : Claims4 f s25923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4272 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5461,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2212 u44 44),(R (R Z6356 u28 28) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3101,(R Z7158 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z221 65),(R Z4822 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,Z5692,Z1382,Z1382⟩,⟨(R u49 Z2518 49),Z6539,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z7490 u88 88),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4955 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5872,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6716,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3555,(R (R Z7638 u28 28) u44 44),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z728 15),(R Z5360 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2009 104),Z6098,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2920 49),Z6936,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3763⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4585 u36 36) u100 100),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1167,Z5505,Z1167,Z1167⟩,⟨Z2280,(R Z6395 u88 88),Z2280,Z2280⟩,⟨(R u63 Z3127 63),(R Z7309 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z4847,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1471,Z5746,Z1471,Z1471⟩,⟨(R u49 Z2544 49),Z6570,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3322,(R Z7512 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z492 78),(R Z5008 u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨Z2766,Z6782,Z2766,Z2766⟩,⟨Z3596,(R (R Z7674 u28 28) u110 110),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2104,(R Z6156 u110 110),Z2104,Z2104⟩,⟨Z2965,(R Z6971 u28 28),Z2965,Z2965⟩,Z3816⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4750 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1197,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1197,Z1197⟩,⟨(R Z2345 u110 110),Z6448,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3194,Z7352,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4867 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1504,(R (R Z5775 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u49 Z2610 49),Z6620,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R (R Z7535 u88 88) u110 110),Z3394,Z3394⟩⟩,⟨⟨Z576,(R (R (R Z5317 u36 36) u86 86) u100 100),Z576,Z576⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6818 u28 28),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3644,Z7703,Z3644,Z3644⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5407 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2135,Z6260,Z2135,Z2135⟩,⟨Z3008,Z7036,Z3008,Z3008⟩,Z3861⟩⟩,⟨⟨⟨Z141,Z4801,Z141,Z141⟩,⟨(R Z1287 u81 81),(R (R Z5615 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6487 u28 28),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7408 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4937 u76 76) u86 86),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5824,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6684 u44 44),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3498,(R (R Z7563 u88 88) u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z659 79),(R Z5340 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1957 102),Z6066,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2870,(R Z6880 u110 110),Z2870,Z2870⟩,⟨Z3710,(R Z7765 u110 110),Z3710,Z3710⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5428 u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2166,Z6298,Z2166,Z2166⟩,⟨(R u127 Z3050 127),(R Z7107 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z3985 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4308 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1080,(R (R Z5470 u36 36) u100 100),Z1080,Z1080⟩,⟨Z2219,(R Z6363 u88 88),Z2219,Z2219⟩,⟨Z3111,(R Z7164 u44 44),Z3111,Z3111⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4828 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1393,Z5706,Z1393,Z1393⟩,⟨(R u113 Z2525 113),(R Z6552 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R Z7499 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4961 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5954,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6728,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3564,(R Z7642 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z742 79),(R Z5365 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6108,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2930 49),(R (R Z6947 u28 28) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4731,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1176 u88 88),(R Z5518 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6399 u88 88),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3151 127),(R (R Z7316 u88 88) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4853,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1481,(R (R Z5762 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u113 Z2568 113),(R Z6588 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,(R Z7519 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1787 u36 36),Z5996,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2777 u38 38),(R (R Z6794 u28 28) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3616,(R (R Z7681 u28 28) u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z764 15),(R Z5390 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2110,Z6168,Z2110,Z2110⟩,⟨Z2978,(R Z6979 u28 28),Z2978,Z2978⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4787 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1205 u20 20),(R Z5568 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2354,(R Z6456 u28 28),Z2354,Z2354⟩,⟨Z3199,(R Z7393 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z343 79),Z4886,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1511,(R (R Z5780 u36 36) u100 100),Z1511,Z1511⟩,⟨(R u113 Z2624 113),Z6628,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R Z7545 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5324 u86 86),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1896 u38 38),Z6039,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),Z6831,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3663,Z7730,Z3663,Z3663⟩⟩,⟨⟨(R Z939 u20 20),(R Z5412 u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2143,(R Z6279 u110 110),Z2143,Z2143⟩,⟨(R Z3015 u90 90),(R Z7068 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4808,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1307,Z5647,Z1307,Z1307⟩,⟨Z2454,Z6496,Z2454,Z2454⟩,⟨(R u63 Z3241 63),(R (R Z7429 u28 28) u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4941 u76 76) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5844,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,(R Z6692 u110 110),Z2678,Z2678⟩,⟨Z3505,(R (R Z7573 u28 28) u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z705 78),(R Z5345 u86 86),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6078,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2880 u40 40),(R Z6887 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3724,(R (R Z7833 u44 44) u110 110),Z3724,Z3724⟩⟩,⟨⟨(R u84 (R u82 Z1012 82) 84),Z5436,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2176,Z6312,Z2176,Z2176⟩,⟨(R u127 Z3061 127),(R Z7112 u28 28),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4356,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1090,Z5484,Z1090,Z1090⟩,⟨Z2236,(R Z6380 u88 88),Z2236,Z2236⟩,⟨(R Z3118 u128 128),Z7170,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z4835,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1438 84),(R (R Z5712 u36 36) u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2530 113),Z6559,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R (R Z7503 u28 28) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z459,(R Z4965 u76 76),Z459,Z459⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨(R u113 Z2739 113),Z6745,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R Z7650 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z746 79),(R Z5369 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2066 104),Z6131,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2946 113),(R (R Z6954 u44 44) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4738 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1181,(R Z5531 u90 90),Z1181,Z1181⟩,⟨Z2300,Z6408,Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R Z7334 u28 28),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4857,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1492,(R (R Z5766 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u113 Z2572 113),Z6599,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3355,(R Z7523 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1808,(R Z6015 u110 110),Z1808,Z1808⟩,⟨(R u102 Z2782 102),(R (R Z6801 u44 44) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3620,(R Z7685 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z768 15),(R Z5398 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2116,(R Z6240 u88 88),Z2116,Z2116⟩,⟨Z2989,Z6983,Z2989,Z2989⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4792 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1239,(R Z5581 u90 90),Z1239,Z1239⟩,⟨(R (R Z2372 u14 14) u38 38),(R Z6472 u28 28),(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨Z3210,(R Z7398 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z353,Z4896,Z353,Z353⟩,⟨(R u78 Z1529 78),(R (R Z5784 u36 36) u100 100),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u113 Z2635 113),Z6664,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R Z7555 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5328 u86 86) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1901 102),Z6044,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2846 127),Z6838,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3670,(R Z7754 u44 44),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z949 84),(R Z5416 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2153,Z6286,Z2153,Z2153⟩,⟨(R u63 Z3019 63),(R Z7085 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3875⟩⟩,⟨⟨⟨Z194,Z4812,Z194,Z194⟩,⟨Z1341,Z5656,Z1341,Z1341⟩,⟨(R (R Z2479 u40 40) u44 44),Z6522,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3255 127),Z7435,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z406,(R (R Z4946 u76 76) u86 86),Z406,Z406⟩,⟨(R Z1629 u28 28),Z5849,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u84 Z2686 84),Z6702,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3536,Z7595,Z3536,Z3536⟩⟩,⟨⟨(R u78 Z714 78),(R Z5349 u86 86),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1989,(R Z6087 u110 110),Z1989,Z1989⟩,⟨(R Z2885 u40 40),Z6900,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3746,(R Z7847 u44 44),Z3746,Z3746⟩⟩,⟨⟨Z1025,Z5442,Z1025,Z1025⟩,⟨(R Z2183 u110 110),(R Z6334 u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3071,(R Z7116 u28 28),Z3071,Z3071⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4577 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,Z5500,Z1129,Z1129⟩,⟨Z2241,(R Z6390 u88 88),Z2241,Z2241⟩,⟨(R Z3123 u128 128),Z7296,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4842,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1454,(R (R Z5716 u36 36) u100 100),Z1454,Z1454⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6564,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3318,(R (R (R Z7508 u28 28) u88 88) u110 110),Z3318,Z3318⟩⟩,⟨⟨Z474,(R (R Z4978 u76 76) u90 90),Z474,Z474⟩,⟨(R Z1736 u36 36),Z5980,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2753,Z6768,Z2753,Z2753⟩,⟨Z3591,(R (R Z7662 u28 28) u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2076 104),Z6140,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2955 113),(R Z6958 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4743 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,(R Z5539 u90 90),Z1190,Z1190⟩,⟨Z2339,Z6438,Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z7345,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4862 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1499,(R (R Z5770 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6612 u44 44),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3373,(R Z7528 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5313 u86 86) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1813 u100 100),Z6022,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2793 102),(R Z6805 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3637,(R Z7693 u110 110),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z792 79),(R Z5402 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2130,(R Z6248 u28 28),Z2130,Z2130⟩,⟨Z2997,(R Z7028 u44 44),Z2997,Z2997⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4797 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5598 u36 36) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6480 u28 28) u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u128 128),(R Z7402 u88 88),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z365,Z4900,Z365,Z365⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5788 u36 36) u100 100),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2652,(R (R Z6675 u44 44) u110 110),Z2652,Z2652⟩,⟨Z3463,(R (R Z7559 u44 44) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R (R Z5333 u86 86) u90 90),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1923,(R Z6054 u28 28),Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6860,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3686,(R Z7760 u44 44),Z3686,Z3686⟩⟩,⟨⟨(R Z969 u81 81),(R Z5420 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2159 u44 44),Z6291,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3031 63),(R Z7092 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1370,(R (R Z5668 u36 36) u100 100),Z1370,Z1370⟩,⟨(R u49 Z2510 49),Z6532,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),(R Z7482 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4951 u76 76) u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1653 u88 88),Z5865,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2700,Z6708,Z2700,Z2700⟩,⟨Z3546,Z7631,Z3546,Z3546⟩⟩,⟨⟨(R (R u78 Z721 78) u110 110),(R (R (R Z5353 u36 36) u86 86) u100 100),(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨(R Z2002 u40 40),Z6092,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2897 104),Z6930,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3759⟩,⟨⟨Z1063,Z5453,Z1063,Z1063⟩,⟨Z2189,Z6348,Z2189,Z2189⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7133 u110 110),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R (R Z4257 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4273 u36 36) u86 86) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1075 u81 81),Z5462,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2214 u44 44),(R Z6358 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3105,(R Z7159 u110 110),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z225 65),(R Z4823 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1388,Z5702,Z1388,Z1388⟩,⟨(R u49 Z2521 49),Z6547,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3265 63),(R Z7491 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5890,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2717 49),(R Z6717 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3559,(R (R Z7639 u28 28) u110 110),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z731 15),(R Z5361 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2010 104),Z6099,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2921 49),Z6943,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3764⟩⟩,⟨⟨⟨Z35,(R (R Z4587 u36 36) u100 100),Z35,Z35⟩,⟨Z1168,Z5506,Z1168,Z1168⟩,⟨(R Z2289 u100 100),(R Z6396 u88 88),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 Z3128 63),(R Z7310 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u78 Z275 78),Z4848,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1478,Z5747,Z1478,Z1478⟩,⟨(R u49 Z2546 49),Z6580,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R Z7516 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z503 78),(R Z5009 u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1782,Z5991,Z1782,Z1782⟩,⟨Z2768,Z6790,Z2768,Z2768⟩,⟨Z3613,(R (R (R Z7678 u28 28) u44 44) u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2105,Z6160,Z2105,Z2105⟩,⟨Z2966,(R Z6972 u28 28),Z2966,Z2966⟩,Z3817⟩⟩,⟨⟨⟨Z88,(R Z4784 u86 86),Z88,Z88⟩,⟨Z1198,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1198,Z1198⟩,⟨Z2347,(R Z6450 u28 28),Z2347,Z2347⟩,⟨Z3195,Z7360,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z335 79),Z4879,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1505,(R (R Z5776 u36 36) u100 100),Z1505,Z1505⟩,⟨(R u113 Z2621 113),Z6623,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z7537 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5319 u86 86),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1892 u38 38),Z6031,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2815 63),(R (R Z6824 u28 28) u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3645,(R Z7727 u110 110),Z3645,Z3645⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R Z5408 u86 86),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2136,Z6264,Z2136,Z2136⟩,⟨Z3012,(R Z7054 u88 88),Z3012,Z3012⟩,Z3862⟩⟩,⟨⟨⟨Z146,Z4802,Z146,Z146⟩,⟨Z1294,(R (R Z5616 u36 36) u100 100),Z1294,Z1294⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6488 u28 28),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7409 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z379 u40 40),(R (R (R Z4938 u76 76) u86 86) u90 90),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5827,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6688 u44 44),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3500,(R Z7564 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z660 79),(R Z5341 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1960 102),Z6067,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2872,Z6881,Z2872,Z2872⟩,⟨Z3716,Z7766,Z3716,Z3716⟩⟩,⟨⟨(R u84 Z1006 84),(R Z5430 u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2170,Z6306,Z2170,Z2170⟩,⟨(R u127 Z3051 127),(R Z7108 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3987 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4320,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1084,(R (R Z5471 u36 36) u100 100),Z1084,Z1084⟩,⟨Z2223,(R Z6364 u88 88),Z2223,Z2223⟩,⟨Z3112,(R Z7165 u44 44),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z233 65),Z4831,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1425 84),(R (R Z5709 u36 36) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2526 113),(R Z6555 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z7500 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4962 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5955,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),Z6729,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3566,(R (R Z7647 u28 28) u44 44),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z743 79),(R Z5366 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6112,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2932 49),(R Z6948 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4735 u76 76) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1177 u88 88),(R (R (R Z5522 u36 36) u90 90) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6400 u88 88),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3152 127),(R Z7318 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4854,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1482,(R (R Z5763 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u113 Z2569 113),Z6590,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3328,(R Z7520 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1788 u36 36),Z5998,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2778 u38 38),(R Z6795 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3617,(R (R Z7682 u28 28) u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z765 15),(R Z5393 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2112,Z6234,Z2112,Z2112⟩,⟨Z2981,(R Z6980 u28 28),Z2981,Z2981⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4788 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,(R Z5571 u90 90),Z1235,Z1235⟩,⟨Z2360,(R Z6458 u28 28),Z2360,Z2360⟩,⟨Z3200,(R Z7394 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z344 79),Z4887,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1513,(R (R Z5781 u36 36) u100 100),Z1513,Z1513⟩,⟨(R u113 Z2632 113),(R Z6656 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R (R Z7552 u44 44) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z618,(R Z5325 u86 86),Z618,Z618⟩,⟨Z1897,Z6040,Z1897,Z1897⟩,⟨(R u127 Z2837 127),(R Z6835 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3665,Z7731,Z3665,Z3665⟩⟩,⟨⟨(R Z940 u20 20),(R Z5413 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2144,(R Z6280 u110 110),Z2144,Z2144⟩,⟨(R Z3016 u90 90),(R Z7082 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z3868⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4809,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1309 u18 18) u28 28),Z5648,(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6504,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),(R Z7432 u28 28),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u104 Z394 104),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1606,Z5845,Z1606,Z1606⟩,⟨(R u84 Z2680 84),(R Z6695 u110 110),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3506,(R Z7575 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z708 78),(R Z5346 u86 86),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u102 Z1969 102),Z6079,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2882 u40 40),(R Z6889 u28 28),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3742,(R Z7836 u44 44),Z3742,Z3742⟩⟩,⟨⟨(R u84 Z1016 84),Z5438,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2177,Z6314,Z2177,Z2177⟩,⟨(R u127 Z3062 127),(R (R Z7113 u28 28) u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4516 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1091,Z5491,Z1091,Z1091⟩,⟨Z2237,(R (R Z6386 u88 88) u110 110),Z2237,Z2237⟩,⟨(R Z3119 u128 128),Z7171,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z244,Z4836,Z244,Z244⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5713 u36 36) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2531 113),Z6560,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),(R (R Z7504 u28 28) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z462,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z462,Z462⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5974 u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),Z6746,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,(R Z7651 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z747 79),(R Z5370 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6132,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2947 113),(R (R Z6955 u88 88) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4739 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1184,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1184,Z1184⟩,⟨Z2304,Z6410,Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R (R Z7338 u28 28) u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4858,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1494,(R (R Z5767 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6600,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3357,(R Z7525 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z550 79),(R Z5041 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1809,(R Z6016 u110 110),Z1809,Z1809⟩,⟨(R u102 Z2787 102),(R (R Z6802 u88 88) u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3632,(R Z7686 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5399 u86 86),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z2121,Z6242,Z2121,Z2121⟩,⟨Z2990,Z6989,Z2990,Z2990⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4793 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1248,(R Z5583 u90 90),Z1248,Z1248⟩,⟨(R (R Z2373 u14 14) u38 38),(R (R Z6474 u28 28) u44 44),(R (R Z2373 u14 14) u38 38),(R (R Z2373 u14 14) u38 38)⟩,⟨Z3212,(R (R Z7399 u28 28) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z354,Z4897,Z354,Z354⟩,⟨Z1530,(R (R Z5785 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u113 Z2636 113),Z6667,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R Z7556 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z643 u14 14),(R (R Z5329 u86 86) u90 90),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u102 Z1905 102),(R Z6046 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2847 127),Z6845,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3680,(R Z7755 u110 110),Z3680,Z3680⟩⟩,⟨⟨(R u84 Z950 84),(R Z5417 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2154,Z6287,Z2154,Z2154⟩,⟨(R u63 Z3023 63),(R Z7089 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4813 u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1362 u28 28),Z5658,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u104 Z2498 104),Z6524,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3256 127),Z7441,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4947 u76 76) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1630,Z5851,Z1630,Z1630⟩,⟨(R u84 Z2688 84),Z6703,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3538,Z7596,Z3538,Z3538⟩⟩,⟨⟨(R u78 Z718 78),(R Z5350 u86 86),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1990,(R Z6088 u110 110),Z1990,Z1990⟩,⟨Z2886,Z6917,Z2886,Z2886⟩,⟨Z3749,(R Z7850 u110 110),Z3749,Z3749⟩⟩,⟨⟨Z1045,Z5450,Z1045,Z1045⟩,⟨(R Z2184 u110 110),(R Z6336 u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3093 u28 28),(R Z7117 u28 28),(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4579 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1130,Z5502,Z1130,Z1130⟩,⟨Z2269,(R Z6392 u88 88),Z2269,Z2269⟩,⟨Z3124,Z7305,Z3124,Z3124⟩⟩,⟨⟨(R Z270 u38 38),Z4844,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1466,Z5733,Z1466,Z1466⟩,⟨Z2541,Z6566,Z2541,Z2541⟩,⟨Z3319,(R (R Z7509 u28 28) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z475,(R (R (R Z4981 u36 36) u76 76) u100 100),Z475,Z475⟩,⟨(R Z1737 u38 38),(R Z5982 u28 28),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2755,Z6776,Z2755,Z2755⟩,⟨Z3593,(R Z7664 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5375 u36 36) u86 86) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6148,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2956 113),Z6968,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4747 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1191,(R Z5541 u90 90),Z1191,Z1191⟩,⟨(R Z2342 u110 110),Z6440,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3175,(R Z7349 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4864 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1500,(R (R Z5771 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2594,(R Z6615 u110 110),Z2594,Z2594⟩,⟨Z3375,(R Z7529 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z557 79),(R Z5314 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1814 u100 100),Z6023,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2796 102),Z6815,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3639,Z7694,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z794 79),(R Z5404 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2131,Z6250,Z2131,Z2131⟩,⟨Z3002,(R Z7030 u44 44),Z3002,Z3002⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4798 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5610 u36 36) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6482 u28 28),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3226 u110 110) u128 128),(R Z7403 u88 88),(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨Z370,Z4901,Z370,Z370⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5818,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,(R (R Z6676 u44 44) u110 110),Z2658,Z2658⟩,⟨Z3464,(R (R Z7560 u44 44) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R (R Z5336 u86 86) u90 90),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6056 u28 28),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2855,(R Z6877 u44 44),Z2855,Z2855⟩,⟨Z3697,(R Z7761 u44 44),Z3697,Z3697⟩⟩,⟨⟨(R u84 (R u82 Z998 82) 84),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R Z2162 u44 44),Z6292,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3037 63),(R Z7093 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4818 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1371,(R (R Z5669 u36 36) u100 100),Z1371,Z1371⟩,⟨(R u49 Z2511 49),Z6535,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),Z7486,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4952 u76 76) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1655 u128 128),Z5867,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u49 Z2701 49),Z6710,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3547,Z7632,Z3547,Z3547⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R Z5356 u86 86),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R u104 Z2004 104),Z6094,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6932 u88 88),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z3760⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z5454 u36 36) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2203,(R Z6350 u88 88),Z2203,Z2203⟩,⟨(R (R Z3097 u28 28) u44 44),Z7135,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R (R Z4259 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4275 u36 36) u86 86) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1078,(R (R Z5466 u36 36) u100 100),Z1078,Z1078⟩,⟨Z2217,(R Z6360 u88 88),Z2217,Z2217⟩,⟨Z3106,Z7162,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z226 65),(R Z4825 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1390,Z5703,Z1390,Z1390⟩,⟨(R u49 Z2522 49),Z6548,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3266 63),(R (R Z7497 u88 88) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4958 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5938 u110 110),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6719 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3561,(R Z7640 u28 28),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z732 15),(R Z5362 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2013 104),Z6100,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2926 49),Z6944,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4669,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1171,Z5507,Z1171,Z1171⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6397 u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3137 63),(R Z7311 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),(R (R Z4849 u36 36) u100 100),(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,⟨Z1479,Z5751,Z1479,Z1479⟩,⟨(R u49 Z2547 49),(R Z6584 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R (R Z7517 u44 44) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1783,Z5992,Z1783,Z1783⟩,⟨(R Z2774 u38 38),Z6791,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3614,(R (R Z7679 u28 28) u44 44),Z3614,Z3614⟩⟩,⟨⟨Z758,(R (R (R Z5380 u36 36) u86 86) u100 100),Z758,Z758⟩,⟨Z2107,Z6163,Z2107,Z2107⟩,⟨Z2969,(R Z6973 u28 28),Z2969,Z2969⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4785 u86 86) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1202,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1202,Z1202⟩,⟨Z2349,(R Z6454 u28 28),Z2349,Z2349⟩,⟨Z3196,Z7368,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z340 79),Z4881,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1507,(R (R Z5778 u36 36) u100 100),Z1507,Z1507⟩,⟨(R u113 Z2622 113),Z6624,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R Z7538 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5320 u86 86),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1893 u38 38),Z6032,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2820 63),(R Z6827 u28 28),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3649,(R Z7728 u110 110),Z3649,Z3649⟩⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5410 u86 86),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2141,Z6272,Z2141,Z2141⟩,⟨(R Z3013 u90 90),(R Z7056 u28 28),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3863⟩⟩,⟨⟨⟨Z152,(R (R Z4803 u36 36) u100 100),Z152,Z152⟩,⟨Z1295,Z5635,Z1295,Z1295⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6492 u28 28),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7410 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4939 u76 76) u86 86),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5832,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6690 u110 110),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3501,(R Z7565 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6070,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2874,Z6882,Z2874,Z2874⟩,⟨Z3719,Z7767,Z3719,Z3719⟩⟩,⟨⟨(R u84 (R u82 Z1010 82) 84),Z5432,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2171,Z6310,Z2171,Z2171⟩,⟨(R u127 Z3056 127),(R Z7109 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4341,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1085,(R (R Z5472 u36 36) u100 100),Z1085,Z1085⟩,⟨Z2224,(R Z6370 u88 88),Z2224,Z2224⟩,⟨Z3113,(R Z7166 u44 44),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z237 65),Z4833,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1427,(R (R Z5710 u36 36) u100 100),Z1427,Z1427⟩,⟨(R u113 Z2527 113),(R Z6556 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R (R Z7501 u28 28) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4963 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5966,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R Z6734 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3572,(R (R Z7648 u28 28) u110 110),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z744 79),(R Z5367 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6116 u88 88),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6949 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4736 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1179 u88 88),(R Z5525 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6402 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u127 Z3153 127),(R Z7319 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z300,Z4855,Z300,Z300⟩,⟨Z1483,(R (R Z5764 u36 36) u100 100),Z1483,Z1483⟩,⟨(R u113 Z2570 113),Z6595,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,(R Z7521 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1789 u36 36),Z5999,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2779 u38 38),(R Z6796 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3618,(R (R Z7683 u28 28) u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z766 15),(R Z5395 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2113,Z6236,Z2113,Z2113⟩,⟨Z2984,(R Z6981 u28 28),Z2984,Z2984⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1236,(R Z5577 u90 90),Z1236,Z1236⟩,⟨(R Z2369 u38 38),(R Z6460 u28 28),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3201,Z7395,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z346 79),Z4888,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1515,(R (R Z5782 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u113 Z2633 113),(R Z6659 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R (R Z7553 u88 88) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z631 15),(R Z5326 u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u102 Z1899 102),Z6042,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2840 127),Z6836,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3666,Z7732,Z3666,Z3666⟩⟩,⟨⟨(R Z941 u20 20),(R Z5414 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2145,Z6282,Z2145,Z2145⟩,⟨(R Z3017 u90 90),(R (R Z7083 u28 28) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z3873⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4810,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1310 u18 18) u28 28),Z5651,(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨(R Z2477 u44 44),Z6512,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),(R Z7433 u28 28),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4944 u76 76) u86 86),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1627 u28 28),Z5846,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u84 Z2682 84),(R Z6696 u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3517,(R Z7576 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z709 78),(R Z5347 u86 86),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6080,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2883 u40 40),Z6890,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3743,(R Z7839 u110 110),Z3743,Z3743⟩⟩,⟨⟨(R (R u84 Z1021 84) u88 88),Z5439,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2178,Z6316,Z2178,Z2178⟩,⟨(R u127 Z3063 127),(R (R Z7114 u28 28) u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4573 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1092,Z5493,Z1092,Z1092⟩,⟨Z2238,(R (R Z6388 u88 88) u110 110),Z2238,Z2238⟩,⟨(R Z3120 u128 128),Z7172,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z247,Z4837,Z247,Z247⟩,⟨Z1447,(R (R Z5714 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6562,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R Z7506 u28 28) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z463,(R (R Z4974 u76 76) u90 90),Z463,Z463⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5975 u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),Z6747,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3579,(R (R Z7655 u28 28) u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z748 79),(R Z5371 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6136,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6956 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4740 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1185,(R Z5535 u90 90),Z1185,Z1185⟩,⟨Z2315,Z6412,Z2315,Z2315⟩,⟨(R u127 Z3164 127),(R Z7341 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4860 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1496,(R (R Z5768 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u113 Z2575 113),Z6607,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,(R (R Z7526 u44 44) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z551 79),(R Z5045 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1811,Z6018,Z1811,Z1811⟩,⟨Z2790,(R Z6803 u88 88),Z2790,Z2790⟩,⟨Z3633,(R Z7687 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z5400 u86 86),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z2125,Z6244,Z2125,Z2125⟩,⟨Z2992,Z6990,Z2992,Z2992⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4795 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1260,(R Z5585 u90 90),Z1260,Z1260⟩,⟨(R (R Z2374 u14 14) u38 38),(R (R Z6476 u28 28) u44 44),(R (R Z2374 u14 14) u38 38),(R (R Z2374 u14 14) u38 38)⟩,⟨Z3221,(R Z7400 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z359,Z4898,Z359,Z359⟩,⟨(R u78 Z1536 78),(R (R Z5786 u36 36) u100 100),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2645,Z6668,Z2645,Z2645⟩,⟨Z3445,(R (R (R Z7557 u44 44) u88 88) u110 110),Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u102 Z1906 102),(R Z6047 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2849 127),Z6846,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3683,Z7758,Z3683,Z3683⟩⟩,⟨⟨(R u84 Z951 84),(R Z5418 u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2155,Z6288,Z2155,Z2155⟩,⟨(R u63 Z3024 63),(R (R Z7090 u44 44) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4814 u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1364 u28 28),Z5659,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6527,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R u127 Z3257 127),Z7442,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4948 u76 76) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1631 u28 28),Z5859,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u84 Z2691 84),Z6704,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3539,(R Z7624 u44 44),Z3539,Z3539⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z5351 u86 86),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R Z1998 u40 40),Z6090,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 Z2888 104),(R Z6918 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3756,Z7852,Z3756,Z3756⟩⟩,⟨⟨Z1046,Z5451,Z1046,Z1046⟩,⟨(R Z2187 u110 110),Z6340,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3094 u28 28) u44 44),Z7131,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4580 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1153,Z5503,Z1153,Z1153⟩,⟨Z2271,(R Z6393 u88 88),Z2271,Z2271⟩,⟨(R u63 Z3125 63),(R Z7307 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4845,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1469,Z5735,Z1469,Z1469⟩,⟨(R u49 Z2542 49),Z6567,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R (R Z7510 u28 28) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z481 u14 14),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u102 Z1755 102),(R Z5984 u28 28),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2757,Z6777,Z2757,Z2757⟩,⟨Z3594,(R Z7665 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2083,(R Z6152 u44 44),Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6969,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4748 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1192,(R (R (R Z5544 u36 36) u90 90) u100 100),Z1192,Z1192⟩,⟨(R Z2343 u110 110),Z6446,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3177,Z7350,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4865 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1501,(R (R Z5772 u36 36) u100 100),Z1501,Z1501⟩,⟨(R u49 Z2597 49),(R Z6616 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R Z7530 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R Z562 u76 76),(R Z5315 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1815 u100 100),Z6027,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2801 u86 86),Z6816,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3641,Z7695,Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5405 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2133,Z6255,Z2133,Z2133⟩,⟨Z3003,Z7034,Z3003,Z3003⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4799 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5613 u36 36) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6484 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3227 u110 110) u128 128),(R (R Z7406 u44 44) u88 88),(R (R Z3227 u110 110) u128 128),(R (R Z3227 u110 110) u128 128)⟩⟩,⟨⟨(R Z376 u40 40),Z4902,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5819,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2668 u36 36),(R Z6680 u44 44),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3465,(R (R Z7561 u88 88) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5337 u86 86) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6062,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2859,(R Z6878 u110 110),Z2859,Z2859⟩,⟨Z3701,(R Z7762 u44 44),Z3701,Z3701⟩⟩,⟨⟨(R u84 (R u82 Z999 82) 84),(R Z5424 u90 90),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2164,(R Z6294 u88 88),Z2164,Z2164⟩,⟨(R u127 Z3045 127),(R Z7094 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4819 u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1375,(R (R Z5670 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u49 Z2514 49),Z6536,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z7487,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4953 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5869,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2705 49),Z6711,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3550,(R Z7633 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R u78 Z723 78) u110 110),(R Z5358 u86 86),(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨(R u104 Z2006 104),Z6095,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,(R Z6934 u28 28),Z2912,Z2912⟩,Z3761⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z5457,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2204,(R (R Z6353 u28 28) u88 88),Z2204,Z2204⟩,⟨Z3099,Z7136,Z3099,Z3099⟩,(R (R Z4260 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,(R (R Z5469 u36 36) u100 100),Z1079,Z1079⟩,⟨Z2218,(R Z6362 u88 88),Z2218,Z2218⟩,⟨Z3107,(R (R Z7163 u44 44) u110 110),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z227 65),Z4827,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1392,Z5704,Z1392,Z1392⟩,⟨(R u49 Z2524 49),(R Z6551 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7498 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4960 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5942,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6720,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3563,(R Z7641 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2029,Z6106,Z2029,Z2029⟩,⟨(R u49 Z2929 49),(R Z6946 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1174,Z5508,Z1174,Z1174⟩,⟨(R Z2291 u76 76),(R Z6398 u88 88),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u63 Z3140 63),(R (R Z7315 u44 44) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u78 Z284 78),Z4852,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1480,(R (R Z5761 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u49 Z2549 49),(R Z6587 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,(R (R Z7518 u88 88) u110 110),Z3326,Z3326⟩⟩,⟨⟨Z512,(R (R (R Z5014 u36 36) u76 76) u100 100),Z512,Z512⟩,⟨(R Z1786 u36 36),Z5994,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2776 u38 38),(R Z6793 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3615,(R (R Z7680 u28 28) u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2108,Z6164,Z2108,Z2108⟩,⟨Z2977,(R (R Z6977 u28 28) u44 44),Z2977,Z2977⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4786 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1203 u20 20),(R Z5567 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2351,(R Z6455 u28 28),Z2351,Z2351⟩,⟨Z3197,(R Z7391 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z341 79),Z4884,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1509,(R (R Z5779 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u113 Z2623 113),Z6627,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R (R Z7541 u44 44) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5323 u86 86),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1894 u38 38),Z6038,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),Z6829,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,(R Z7729 u110 110),Z3661,Z3661⟩⟩,⟨⟨Z917,(R Z5411 u86 86),Z917,Z917⟩,⟨Z2142,(R Z6276 u44 44),Z2142,Z2142⟩,⟨(R Z3014 u90 90),Z7057,(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4806,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1298,Z5644,Z1298,Z1298⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6494,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7423 u28 28),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4940 u76 76) u86 86),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5843,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6691 u110 110),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3503,(R Z7566 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z703 78),(R Z5344 u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6071,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2877,Z6883,Z2877,Z2877⟩,⟨Z3722,Z7768,Z3722,Z3722⟩⟩,⟨⟨(R u84 (R u82 Z1011 82) 84),(R (R Z5433 u36 36) u100 100),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2172,Z6311,Z2172,Z2172⟩,⟨(R u127 Z3057 127),(R Z7110 u28 28),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3996 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4343,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1086,Z5481,Z1086,Z1086⟩,⟨Z2229,(R Z6372 u88 88),Z2229,Z2229⟩,⟨Z3117,(R Z7169 u110 110),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z238 65),Z4834,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u84 Z1429 84),(R (R Z5711 u36 36) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2528 113),Z6558,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R (R Z7502 u28 28) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z455,(R Z4964 u76 76),Z455,Z455⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5968,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6736 u28 28),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3574,(R Z7649 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z745 79),(R Z5368 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2065 104),(R Z6124 u28 28),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2943 113),(R Z6950 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4737 u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1180 u88 88),(R Z5529 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,(R Z6404 u28 28),Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R Z7332 u28 28),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4856,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1490,(R (R Z5765 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6596,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3352,(R Z7522 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1791,(R Z6014 u110 110),Z1791,Z1791⟩,⟨Z2781,(R Z6798 u88 88),Z2781,Z2781⟩,⟨Z3619,(R (R Z7684 u28 28) u110 110),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z767 15),(R Z5397 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2115,(R Z6238 u88 88),Z2115,Z2115⟩,⟨Z2986,Z6982,Z2986,Z2986⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4791 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1238,(R Z5580 u90 90),Z1238,Z1238⟩,⟨(R (R Z2370 u14 14) u38 38),(R Z6464 u28 28),(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨Z3208,Z7397,Z3208,Z3208⟩⟩,⟨⟨Z349,Z4892,Z349,Z349⟩,⟨Z1518,(R (R Z5783 u36 36) u100 100),Z1518,Z1518⟩,⟨(R u113 Z2634 113),(R Z6660 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,(R Z7554 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5327 u86 86) u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u102 Z1900 102),Z6043,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2841 127),Z6837,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3668,Z7746,Z3668,Z3668⟩⟩,⟨⟨(R u84 Z948 84),(R Z5415 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2146,Z6284,Z2146,Z2146⟩,⟨Z3018,(R Z7084 u88 88),Z3018,Z3018⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4811,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1314 u18 18) u28 28),(R (R Z5653 u36 36) u100 100),(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R Z2478 u40 40),(R Z6520 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3254 127),Z7434,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4945 u76 76) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1628 u28 28),Z5848,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨Z2684,(R Z6700 u110 110),Z2684,Z2684⟩,⟨Z3521,(R Z7577 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z711 78),(R Z5348 u86 86),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1977,(R Z6083 u44 44),Z1977,Z1977⟩,⟨(R Z2884 u40 40),Z6898,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3745,(R (R Z7845 u44 44) u110 110),Z3745,Z3745⟩⟩,⟨⟨Z1023,Z5440,Z1023,Z1023⟩,⟨Z2182,(R Z6332 u44 44),Z2182,Z2182⟩,⟨Z3068,(R Z7115 u28 28),Z3068,Z3068⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4575 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1096,Z5499,Z1096,Z1096⟩,⟨Z2240,(R Z6389 u88 88),Z2240,Z2240⟩,⟨(R Z3122 u128 128),(R Z7293 u88 88),(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4839 u36 36) u100 100),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1452,(R (R Z5715 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u113 Z2537 113),Z6563,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R (R (R Z7507 u28 28) u44 44) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z473,(R (R Z4975 u76 76) u90 90),Z473,Z473⟩,⟨(R (R Z1735 u36 36) u38 38),Z5978,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),(R Z6765 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3589,(R Z7658 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z749 79),(R Z5372 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6139,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2953 113),(R Z6957 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1186,(R Z5538 u90 90),Z1186,Z1186⟩,⟨Z2338,(R Z6436 u110 110),Z2338,Z2338⟩,⟨(R u127 Z3165 127),Z7343,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4861 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1497,(R (R Z5769 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6611 u44 44),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3372,(R (R Z7527 u88 88) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z555 79),(R Z5052 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1812 u100 100),Z6020,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2791 102),(R Z6804 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3635,Z7689,Z3635,Z3635⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5401 u86 86),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z2128,(R Z6246 u28 28),Z2128,Z2128⟩,⟨Z2994,Z6999,Z2994,Z2994⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4796 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1274,Z5595,Z1274,Z1274⟩,⟨Z2401,(R (R Z6478 u28 28) u110 110),Z2401,Z2401⟩,⟨(R (R Z3224 u110 110) u128 128),(R Z7401 u88 88),(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨Z364,Z4899,Z364,Z364⟩,⟨(R u78 Z1542 78),(R (R Z5787 u36 36) u100 100),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2647,Z6672,Z2647,Z2647⟩,⟨Z3460,(R (R Z7558 u44 44) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R (R Z5332 u86 86) u90 90),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1911,(R Z6048 u88 88),Z1911,Z1911⟩,⟨(R u127 Z2850 127),Z6854,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3684,(R (R Z7759 u44 44) u110 110),Z3684,Z3684⟩⟩,⟨⟨(R u84 Z952 84),(R Z5419 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2156,Z6290,Z2156,Z2156⟩,⟨(R u63 Z3025 63),(R (R Z7091 u88 88) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4815 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1366 u28 28),(R (R Z5665 u36 36) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2509 49),Z6528,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z7451,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4950 u76 76) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1644,Z5864,Z1644,Z1644⟩,⟨(R Z2694 u100 100),Z6707,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3545,Z7630,Z3545,Z3545⟩⟩,⟨⟨(R (R u78 Z720 78) u110 110),(R Z5352 u86 86),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨(R Z2001 u40 40),Z6091,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2891 104),Z6921,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3758⟩,⟨⟨Z1048,Z5452,Z1048,Z1048⟩,⟨(R Z2188 u110 110),Z6346,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7132 u44 44),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4256 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4584 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1154,Z5504,Z1154,Z1154⟩,⟨Z2274,(R Z6394 u88 88),Z2274,Z2274⟩,⟨(R u63 Z3126 63),(R (R Z7308 u28 28) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4846,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1470,Z5737,Z1470,Z1470⟩,⟨(R u49 Z2543 49),Z6568,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R (R Z7511 u28 28) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z484 u14 14),(R (R (R Z5002 u36 36) u76 76) u100 100),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1762 u100 100),Z5986,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2762,(R Z6779 u88 88),Z2762,Z2762⟩,⟨Z3595,(R (R Z7673 u28 28) u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2084,(R Z6155 u110 110),Z2084,Z2084⟩,⟨Z2961,Z6970,Z2961,Z2961⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4749 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1196,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1196,Z1196⟩,⟨(R Z2344 u110 110),Z6447,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3184,Z7351,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4866 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1502,(R (R Z5773 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u49 Z2598 49),Z6618,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R Z7531 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z567,(R Z5316 u86 86),Z567,Z567⟩,⟨Z1817,Z6028,Z1817,Z1817⟩,⟨Z2806,Z6817,Z2806,Z2806⟩,⟨Z3642,Z7696,Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5406 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2134,Z6256,Z2134,Z2134⟩,⟨Z3005,Z7035,Z3005,Z3005⟩,Z3860⟩⟩,⟨⟨⟨Z139,Z4800,Z139,Z139⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5614 u36 36) u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6486 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3229 u110 110) u128 128),(R (R Z7407 u88 88) u110 110),(R (R Z3229 u110 110) u128 128),(R (R Z3229 u110 110) u128 128)⟩⟩,⟨⟨(R Z377 u40 40),Z4903,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5822,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u20 20),(R Z6683 u44 44),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3467,(R (R Z7562 u88 88) u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5339 u86 86) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6063,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2860,(R Z6879 u110 110),Z2860,Z2860⟩,⟨Z3703,(R Z7764 u110 110),Z3703,Z3703⟩⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),(R Z5427 u90 90),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2165,(R Z6296 u88 88),Z2165,Z2165⟩,⟨(R u127 Z3049 127),Z7104,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4821 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1381,(R (R Z5671 u36 36) u100 100),Z1381,Z1381⟩,⟨(R u49 Z2515 49),Z6538,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3262 127),(R (R Z7489 u28 28) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4954 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5870,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2706 49),Z6712,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,(R Z7634 u28 28),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z727 15),(R Z5359 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2007 104),Z6096,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2917 49),Z6935,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3762⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z5460,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2211 u44 44),(R (R Z6354 u28 28) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3100,Z7151,Z3100,Z3100⟩,(R Z4264 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25923 ok25923)
