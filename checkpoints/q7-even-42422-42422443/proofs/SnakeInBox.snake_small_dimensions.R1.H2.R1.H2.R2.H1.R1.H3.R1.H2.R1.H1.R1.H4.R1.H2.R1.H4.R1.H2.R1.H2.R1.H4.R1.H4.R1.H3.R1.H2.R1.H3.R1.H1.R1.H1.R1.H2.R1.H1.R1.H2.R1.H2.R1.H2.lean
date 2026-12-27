import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s25000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087653934) (lf 57349) (lf 57349)) (node (lf 352291) (lf 131953475846196) (lf 352291) (lf 352291)) (node (lf 62128917192721) (lf 1062972119015325738) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130791) (lf 8707628905994274553894) (lf 16712130791) (lf 16712130791))) (node (node (lf 110510650499205) (lf 117661167542358) (lf 110510650499205) (lf 110510650499205)) (node (lf 16107552912) (lf 131954818023468) (lf 16107552912) (lf 16107552912)) (node (lf 104576584825608357357895706) (lf 115455701016658) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 990893080071340088) (lf 974943) (lf 974943))) (node (node (lf 3422724115) (lf 8043744265628499492880) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 1117012567778066522) (lf 66524279136309) (lf 66524279136309)) (node (lf 876647) (lf 7969732107153134878732) (lf 876647) (lf 876647)) (lf 3260709)) (node (node (lf 15944730714125) (lf 1080981565829988376) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489772093634) (lf 972882532268441612) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194605) (lf 8707691946493453205524) (lf 7584194605) (lf 7584194605)) (lf 3441009))) (node (node (node (lf 1335435) (lf 15033983072) (lf 1335435) (lf 1335435)) (node (lf 1026919682161262724) (lf 136351925076026) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6241804309) (lf 1062954527768805432) (lf 6241804309) (lf 6241804309)) (node (lf 17249018073) (lf 1062940778772955174) (lf 17249018073) (lf 17249018073))) (node (node (lf 11476787339) (lf 981902379597906006) (lf 11476787339) (lf 11476787339)) (node (lf 133603213598867) (lf 6863008549512073887796) (lf 133603213598867) (lf 133603213598867)) (node (lf 761947) (lf 7969624018563054534664) (lf 761947) (lf 761947)) (node (lf 8658067553) (lf 990907372917112900) (lf 8658067553) (lf 8658067553))) (node (node (lf 3556974613) (lf 12482723864) (lf 3556974613) (lf 3556974613)) (node (lf 1531963) (lf 8855419057754612645974) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 8707628891700623392780) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 121506840682645) (lf 131951865233436) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053962173398212802) (lf 122605479165972) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 1062930883168305172) (lf 16175194343) (lf 16175194343)) (lf 3441021))) (node (node (node (lf 9463472261) (lf 123156241842220) (lf 9463472261) (lf 9463472261)) (node (lf 32438747488267) (lf 117661569302606) (lf 32438747488267) (lf 32438747488267)) (node (lf 119311441649815) (lf 122610311200836) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250203) (lf 1062942977796210730) (lf 16846250203) (lf 16846250203))) (node (node (lf 79174300680324) (lf 79169132363792) (lf 79174300680324) (lf 79174300680324)) (node (lf 12148170901) (lf 1116992771199598646) (lf 12148170901) (lf 12148170901)) (node (lf 139103322218715) (lf 765686708812726280) (lf 139103322218715) (lf 139103322218715)) (node (lf 3219847) (lf 1062964968028782672) (lf 3219847) (lf 3219847))) (node (node (lf 14429642899) (lf 138546786959384) (lf 14429642899) (lf 14429642899)) (node (lf 16912957620) (lf 12818571332) (lf 16912957620) (lf 16912957620)) (node (lf 7047274535) (lf 891789697402585100) (lf 7047274535) (lf 7047274535)) (lf 3277139)) (node (node (lf 188431) (lf 1135017067730141212) (lf 188431) (lf 188431)) (node (lf 7315529797) (lf 105014366863396) (lf 7315529797) (lf 7315529797)) (node (lf 16175194349) (lf 7969759141945038684196) (lf 16175194349) (lf 16175194349)) (lf 109964250185744))) (node (node (node (lf 11208302727) (lf 927848737836482614) (lf 11208302727) (lf 11208302727)) (node (lf 1351139264859242508) (lf 138555109113976) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 66526426882073) (lf 1004418179181199434) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249050861) (lf 1062950674377506872) (lf 17249050861) (lf 17249050861))) (node (node (lf 13892706439) (lf 810727101253910544) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 1008923970718318656) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 990866690986868744) (lf 1827031) (lf 1827031)) (lf 3375385)) (node (node (lf 84628054252200188107210760) (lf 119852807749656) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 581699) (lf 990896930509520904) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 738671707312914452) (lf 7315742763) (lf 7315742763)) (lf 3473761)) (node (node (lf 2214830097) (lf 13825065004) (lf 2214830097) (lf 2214830097)) (node (lf 131405532717199) (lf 891817740720455718) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712097973) (lf 1062939679261229092) (lf 16712097973) (lf 16712097973)) (lf 117660831105048)))) (node (node (node (node (lf 155659) (lf 13087752250) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 13423263798) (lf 1400995) (lf 1400995)) (node (lf 102158438020456222074355730) (lf 97862910869554) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 7969822193439333613606) (lf 16577880247) (lf 16577880247))) (node (node (lf 109960357789828) (lf 123158725681248) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466419) (lf 1008923970718318636) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 990910678095855704) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 108857020432452) (lf 2105583) (lf 2105583))) (node (node (lf 10403094675) (lf 9150593946049359642640) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542169) (lf 1135030264822464608) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 6272640659568023879692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863)) (node (node (lf 10478164982626875818004) (lf 1117015860944044056) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8486466157489704943750) (lf 105012756545548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 990873288056537108) (lf 139104396091621) (lf 139104396091621)) (lf 3539313))) (node (node (node (lf 7158066364012550996100) (lf 16644595832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 14630469696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973254165) (lf 111057050353732) (lf 5973254165) (lf 5973254165)) (node (lf 1153058410315055288) (lf 7305739408983605051434) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 13624500363) (lf 1117010368419266646) (lf 13624500363) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 9150404814656219037748) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241869853) (lf 8707529810309797806088) (lf 6241869853) (lf 6241869853)) (node (lf 8658034753) (lf 129749620686916) (lf 8658034753) (lf 8658034753))) (node (node (lf 99516339626117) (lf 14362001432) (lf 99516339626117) (lf 99516339626117)) (node (lf 11585104751532957843482) (lf 9150593984532266614870) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 7453313345080875483148) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 10537312397) (lf 819740897712635932) (lf 10537312397) (lf 10537312397)) (node (lf 8634058124478159274122) (lf 972882532805312532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 8707836061681529323540) (lf 16040943791) (lf 16040943791)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 109964250431534) (lf 11074117765) (lf 11074117765)) (node (lf 102816082649227) (lf 136353267253326) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116066455) (lf 129755190755396) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227553884) (lf 828760193340211250) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1171471) (lf 1116971880478343184) (lf 1171471) (lf 1171471)) (node (lf 12416622741) (lf 1008916279908368438) (lf 12416622741) (lf 12416622741)) (node (lf 138553499295962) (lf 7969822176946659196936) (lf 138553499295962) (lf 138553499295962)) (node (lf 3482023) (lf 129749620686928) (lf 3482023) (lf 3482023))) (node (node (lf 963870385950048390) (lf 98960341893144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532543) (lf 860277697908342792) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 8707773006888699510796) (lf 16577781959) (lf 16577781959)) (lf 3408215)) (node (node (lf 1319067) (lf 8043744272225569259548) (lf 1319067) (lf 1319067)) (node (lf 7315529741) (lf 90166329475108) (lf 7315529741) (lf 7315529741)) (node (lf 7986896947) (lf 801730898994544676) (lf 7986896947) (lf 7986896947)) (lf 1008895936393117712))) (node (node (node (lf 11208417415) (lf 927843788759089210) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 819754091852234796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769369) (lf 1062960569982378058) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249050861) (lf 909828285167910968) (lf 17249050861) (lf 17249050861))) (node (node (lf 44531361882121) (lf 900818891184701456) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617327796375) (lf 1117015860944044096) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471084095537232) (lf 8707836055084459556872) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3375389)) (node (node (lf 6107144219) (lf 117661166649368) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 860277698176778252) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 747678907372978196) (lf 15906726059) (lf 15906726059)) (lf 3162467)) (node (node (lf 4362346521) (lf 16643981356) (lf 4362346521) (lf 4362346521)) (node (lf 1071978770998050958) (lf 972882534013272102) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16711983285) (lf 909817291662245924) (lf 16711983285) (lf 16711983285)) (lf 138551552344088)))) (node (node (node (node (lf 1204357) (lf 1638595) (lf 1204357) (lf 1204357)) (node (lf 10773348927599370608674) (lf 136351656640566) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 981902380672499858) (lf 1062947375842844722) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 972868784883269670) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 2885787659) (lf 963883583041880142) (lf 2885787659) (lf 2885787659)) (node (lf 92484965266054652776169490) (lf 1117015860944044076) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9224371956933029675162) (lf 122610311299164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 990902974870536260) (lf 2056383) (lf 2056383))) (node (node (lf 14161207443) (lf 85766202163224) (lf 14161207443) (lf 14161207443)) (node (lf 11511056563710617616408) (lf 8043744299713359953998) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1876163) (lf 8707610877302113878028) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 86322065875085) (lf 100066027552796) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490503816) (lf 860277698713649172) (lf 13490503816) (lf 13490503816)) (node (lf 138554573168874) (lf 909808493958610964) (lf 138554573168874) (lf 138554573168874)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 102259078152236) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 16912449600) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 65426781003847) (lf 6375997508) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255332411) (lf 8707691958588081111082) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946296333) (lf 1135026965952036954) (lf 1946296333) (lf 1946296333)) (node (lf 31339638579221) (lf 927851486481334324) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510321693) (lf 7305649318299359805448) (lf 6510321693) (lf 6510321693)) (node (lf 17249050873) (lf 972888576092667978) (lf 17249050873) (lf 17249050873))) (node (node (lf 98966046916740) (lf 16643981336) (lf 98966046916740) (lf 98966046916740)) (node (lf 12550758555) (lf 9150593986731289870426) (lf 12550758555) (lf 12550758555)) (node (lf 7315693637) (lf 828739304229896204) (lf 7315693637) (lf 7315693637)) (lf 3211591)) (node (node (lf 8117288054694580748428) (lf 7896044218846057807900) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5436432397) (lf 105013293416468) (lf 5436432397) (lf 5436432397)) (node (lf 8855513644349823500462) (lf 747687702660694052) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107212047581200))) (node (node (node (lf 1006706695) (lf 1008913530592428078) (lf 1006706695) (lf 1006706695)) (node (lf 1053937981793255562) (lf 138552827412566) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9076798002144061472918) (lf 108858027147334) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065690716) (lf 97863514849330) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 5301985295) (lf 9664036880) (lf 5301985295) (lf 5301985295)) (node (lf 1482917) (lf 113263120072768) (lf 1482917) (lf 1482917)) (node (lf 138553499295900) (lf 972852292208853000) (lf 138553499295900) (lf 138553499295900)) (lf 3293449)) (node (node (lf 31337759285257) (lf 100059853537304) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564859) (lf 860288693024784392) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 76972793921548) (lf 66528037642343) (lf 66528037642343)) (lf 3391835)) (node (node (lf 1269911) (lf 9150593952646429409308) (lf 1269911) (lf 1269911)) (node (lf 7315628045) (lf 105014367158308) (lf 7315628045) (lf 7315628045)) (node (lf 1990867) (lf 7969822192339821985828) (lf 1990867) (lf 1990867)) (lf 1597464))) (node (node (node (lf 1122313) (lf 1008913531397734458) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 837769590141796396) (lf 11745419407) (lf 11745419407)) (node (lf 136904298930377) (lf 120952655151184) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980484317) (lf 972878680488017976) (lf 16980484317) (lf 16980484317))) (node (node (lf 10035389081661512712200) (lf 109960826978320) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 7010591510958326464662) (lf 1117005970708299854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345474265) (lf 666609715228344332) (lf 141302345474265) (lf 141302345474265)) (lf 3490077)) (node (node (lf 12550643867) (lf 136352864600088) (lf 12550643867) (lf 12550643867)) (node (lf 12027736546106338197510) (lf 860288693293219852) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 801722102901522452) (lf 16846250155) (lf 16846250155)) (lf 3342691)) (node (node (lf 6510092321) (lf 102266258800686) (lf 6510092321) (lf 6510092321)) (node (lf 7583965263) (lf 1062972118746890278) (lf 7583965263) (lf 7583965263)) (node (lf 136355684057268) (lf 1062939679261327396) (lf 136355684057268) (lf 136355684057268)) (lf 927831143905607708)))) (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (node (lf 98967120789636) (lf 113262180548666) (lf 98967120789636) (lf 98967120789636)) (node (lf 6241853523) (lf 101161445752888) (lf 6241853523) (lf 6241853523)) (node (lf 13872528070710259286072) (lf 945847186716491814) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9597722763) (lf 1080977173353726030) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 6715425586424339398702) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510321755) (lf 6051162634893771505672) (lf 6510321755) (lf 6510321755)) (node (lf 1958079) (lf 118753162035268) (lf 1958079) (lf 1958079))) (node (node (lf 7748434236364146507923) (lf 1116978477548142616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630964) (lf 9150566958536455831630) (lf 12416630964) (lf 12416630964)) (node (lf 1892547) (lf 765688907835981836) (lf 1892547) (lf 1892547)) (lf 3277113)) (node (node (lf 121506572230797) (lf 113260167282716) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233317385788735498) (lf 860285395295158292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 945837291111841812) (lf 7584211023) (lf 7584211023)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 13423370284) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 15034024032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311441748167) (lf 118760074313796) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 1062942977796112426) (lf 16980599003) (lf 16980599003))) (node (node (lf 86321394720907) (lf 1135030264486920288) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973740197) (lf 8043744285419708792884) (lf 101716973740197) (lf 101716973740197)) (node (lf 1024093) (lf 6789167505832317108232) (lf 1024093) (lf 1024093)) (node (lf 17249018081) (lf 8117513259410799607882) (lf 17249018081) (lf 17249018081))) (node (node (lf 3691192343) (lf 117653515894808) (lf 3691192343) (lf 3691192343)) (node (lf 16980074677) (lf 9298276037806919712880) (lf 16980074677) (lf 16980074677)) (node (lf 15906676901) (lf 972854491232108556) (lf 15906676901) (lf 15906676901)) (lf 3359055)) (node (node (lf 778273) (lf 963880281889751068) (lf 778273) (lf 778273)) (node (lf 7315628107) (lf 1062972117538930708) (lf 7315628107) (lf 7315628107)) (node (lf 62129722695761) (lf 6789167521225479897124) (lf 62129722695761) (lf 62129722695761)) (lf 107212047745040))) (node (node (node (lf 2617434119) (lf 1008913530995081268) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964965) (lf 136354475212896) (lf 59926403964965) (lf 59926403964965)) (node (lf 8120901719) (lf 1062972120894373958) (lf 8120901719) (lf 8120901719)) (node (lf 2072827) (lf 101160439021624) (lf 2072827) (lf 2072827))) (node (node (lf 13892722831) (lf 113259361976336) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 981897974504865856) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 909801896888844296) (lf 778327) (lf 778327)) (lf 3457297)) (node (node (lf 48932092846089) (lf 1008906378532012056) (lf 48932092846089) (lf 48932092846089)) (node (lf 1441222253865320504) (lf 105012487913480) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1621361843598311524) (lf 8707854071681992327180) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3318163)) (node (node (lf 1564823) (lf 12214255660) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929465358) (lf 860285396503117862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315731) (lf 909817289648930852) (lf 16846315731) (lf 16846315731)) (lf 13423370264))) (node (node (node (lf 1188963496369373188) (lf 117660831105088) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8781505959233624260750) (lf 113263120072748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1117015867454570696) (lf 129755190755408) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1056863) (lf 945857083797553208) (lf 1056863) (lf 1056863))) (node (node (lf 10805715085) (lf 981894679593959440) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 1117010368754810966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9445746397716005191840) (lf 6789140486433576091660) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490079)) (node (node (lf 12550627467) (lf 1117005965339246616) (lf 12550627467) (lf 12550627467)) (node (lf 113812943986823) (lf 891817738975625228) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584194667) (lf 7453313349478921994260) (lf 7584194667) (lf 7584194667)) (lf 3342697)) (node (node (lf 123156108116112) (lf 12080119860) (lf 123156108116112) (lf 123156108116112)) (node (lf 62127843434513) (lf 105014769614890) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147479) (lf 1062939679261524004) (lf 8121147479) (lf 8121147479)) (lf 1135014318951071772))))) (node (node (node (node (node (lf 90119) (lf 13087703092) (lf 90119) (lf 90119)) (node (lf 417827) (lf 136351522422836) (lf 417827) (lf 417827)) (node (lf 6107619411) (lf 105015306387506) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 801731998506172454) (lf 16712130775) (lf 16712130775))) (node (node (lf 79174032212100) (lf 119860190535770) (lf 79174032212100) (lf 79174032212100)) (node (lf 16107552912) (lf 136352864600108) (lf 16107552912) (lf 16107552912)) (node (lf 121510733439179) (lf 122609640210514) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 8707854095871248138296) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570207763) (lf 8265105194513416765456) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 1135026966287581274) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 8117306059743079727116) (lf 942183) (lf 942183)) (lf 3309861)) (node (node (lf 18143888187405) (lf 1117010363385823256) (lf 18143888187405) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 990896930777956364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389500973) (lf 81369229721620) (lf 8389500973) (lf 8389500973)) (lf 3457393))) (node (node (node (lf 1597579) (lf 16107462768) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1638464) (lf 1368103) (lf 1368103)) (node (lf 5570600981) (lf 108864469516356) (lf 5570600981) (lf 5570600981)) (node (lf 17249018041) (lf 8707836071577133973542) (lf 17249018041) (lf 17249018041))) (node (node (lf 13624270987) (lf 1008923975214694486) (lf 13624270987) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 819754092523339828) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8389369947) (lf 8707493781512778776584) (lf 8389369947) (lf 8389369947)) (node (lf 8658067521) (lf 1062964968028782660) (lf 8658067521) (lf 8658067521))) (node (node (lf 3557007381) (lf 524312) (lf 3557007381) (lf 3557007381)) (node (lf 32439015923739) (lf 9150566962934502342742) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990851) (lf 801717704855011340) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 10805813389) (lf 136349911810076) (lf 10805813389) (lf 10805813389)) (node (lf 981897982089117834) (lf 891817739512496148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 8117513229723985657876) (lf 16175194319) (lf 16175194319)) (lf 3506557))) (node (node (node (lf 10000343173) (lf 123158389325868) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622626) (lf 119860592590926) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 135804116164807) (lf 12818645060) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 8707836073776157229098) (lf 16846250171) (lf 16846250171))) (node (node (lf 85771571798154) (lf 109960826650640) (lf 85771571798154) (lf 85771571798154)) (node (lf 1482931) (lf 1135007169977516086) (lf 1482931) (lf 1482931)) (node (lf 123709890977949) (lf 8707628889501600137224) (lf 123709890977949) (lf 123709890977949)) (node (lf 3285391) (lf 990910671452045392) (lf 3285391) (lf 3285391))) (node (node (lf 12282159239) (lf 819750793317302296) (lf 12282159239) (lf 12282159239)) (node (lf 138550948823196) (lf 115461539487826) (lf 138550948823196) (lf 138550948823196)) (node (lf 6912794663) (lf 8707754992490189996044) (lf 6912794663) (lf 6912794663)) (lf 3293523)) (node (node (lf 778263) (lf 7896134290838605381660) (lf 778263) (lf 778263)) (node (lf 5436383245) (lf 90166329376804) (lf 5436383245) (lf 5436383245)) (node (lf 17248952557) (lf 8117333094534983532580) (lf 17248952557) (lf 17248952557)) (lf 927831143100301328))) (node (node (node (lf 13355786375) (lf 981891933365026870) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 810743593928343596) (lf 1433647) (lf 1433647)) (node (lf 8120967257) (lf 1004423676739420234) (lf 8120967257) (lf 8120967257)) (node (lf 17249050845) (lf 891813886658396216) (lf 17249050845) (lf 17249050845))) (node (node (lf 13892968591) (lf 927820693310373904) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 1080981565829988416) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 74773770665992) (lf 1827023) (lf 1827023)) (lf 3424537)) (node (node (lf 84628054252200188107194376) (lf 123151745286168) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 614467) (lf 105012488110088) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 7305649324896429572116) (lf 16040960235) (lf 16040960235)) (lf 3490145)) (node (node (lf 4362346525) (lf 14362001452) (lf 4362346525) (lf 4362346525)) (node (lf 131405532684431) (lf 105014501179430) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980533429) (lf 891802891542118436) (lf 16980533429) (lf 16980533429)) (lf 119859854393368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1335360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 113261912113206) (lf 1466531) (lf 1466531)) (node (lf 133605361377491) (lf 990896933328093234) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 8117396146029278461990) (lf 16577781975) (lf 16577781975))) (node (node (lf 109960827576454) (lf 131954818703472) (lf 109960827576454) (lf 109960827576454)) (node (lf 32439284441139) (lf 1117010363385823276) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407855819) (lf 118754235899992) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 1062958370958917700) (lf 2105535) (lf 2105535))) (node (node (lf 12013707411) (lf 9150666003643397701648) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 1117024662405972080) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 747674508521160716) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 10478164982626875817996) (lf 1135039055815114776) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 119310502125705) (lf 1062954524816015372) (lf 119310502125705) (lf 119310502125705)) (node (lf 1135039063399416036) (lf 1062930883168206868) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3252619))) (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 15033172032) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241689621) (lf 122609103093828) (lf 6241689621) (lf 6241689621)) (node (lf 2056315) (lf 828755795293700138) (lf 2056315) (lf 2056315))) (node (node (lf 7453250302387237781643) (lf 1135024764781297750) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 963869282075672628) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 6272631650169745866760) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 1062958370958999622) (lf 8657969249) (lf 8657969249))) (node (node (lf 810733704834072708) (lf 14630469656) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824107) (lf 9298167937122211463254) (lf 12550824107) (lf 12550824107)) (node (lf 7315726437) (lf 828739302619283468) (lf 7315726437) (lf 7315726437)) (lf 3522881)) (node (node (lf 121506572181645) (lf 6715398554930970476572) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436432453) (lf 972858889748545556) (lf 5436432453) (lf 5436432453)) (node (lf 16040911055) (lf 8707854076080038838292) (lf 16040911055) (lf 16040911055)) (lf 3408255))) (node (node (node (lf 11074183301) (lf 927848737299611694) (lf 11074183301) (lf 11074183301)) (node (lf 129204361715851) (lf 119861129461846) (lf 129204361715851) (lf 129204361715851)) (node (lf 9076798002144061571270) (lf 129749620613188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711438235534573676) (lf 7969822200036403380274) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 3154255887) (lf 900805697044971536) (lf 3154255887) (lf 3154255887)) (node (lf 1515701) (lf 1080973873946427446) (lf 1515701) (lf 1515701)) (node (lf 123160135155868) (lf 8117396129536604045320) (lf 123160135155868) (lf 123160135155868)) (node (lf 3383707) (lf 8707836095766389784658) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 963869282075574296) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 860278797419986952) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 945832893065330700) (lf 16577781927) (lf 16577781927)) (lf 3424599)) (node (node (lf 1319063) (lf 8855401011470265925660) (lf 1319063) (lf 1319063)) (node (lf 7315628101) (lf 945860936114782244) (lf 7315628101) (lf 7315628101)) (node (lf 7718199347) (lf 8707664933691781955620) (lf 7718199347) (lf 7718199347)) (lf 1008913528579162128))) (node (node (node (lf 13355901063) (lf 927848738104918074) (lf 13355901063) (lf 13355901063)) (node (lf 11745452199) (lf 837768490630152236) (lf 11745452199) (lf 11745452199)) (node (lf 123709622509769) (lf 115455096930384) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980484317) (lf 7969903268128231079992) (lf 16980484317) (lf 16980484317))) (node (node (lf 10035389073414974177288) (lf 7896017190651223769104) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135801968418983) (lf 963883583377424462) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471084095537184) (lf 6051198665889813790732) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3391773)) (node (node (lf 6107389979) (lf 119860189937688) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 860278797688422412) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 8707610881700160389140) (lf 16040943819) (lf 16040943819)) (lf 3195235)) (node (node (lf 6509830169) (lf 16912449580) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998018190) (lf 990896932522786854) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980418741) (lf 8707773020082839044132) (lf 16980418741) (lf 16980418741)) (lf 10940022812)))) (node (node (node (node (lf 1335429) (lf 13825761358) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 138550679928886) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1089988771729391762) (lf 1062972119552196658) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 1062940778772856870) (lf 2039929) (lf 2039929))) (node (node (lf 5033271307) (lf 981897979403911246) (lf 5033271307) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 1135030259721961516) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029609626) (lf 1062970471157170268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 111057654333508) (lf 2023663) (lf 2023663))) (node (node (lf 12013756563) (lf 109961631989784) (lf 12013756563) (lf 12013756563)) (node (lf 11511308769138242404404) (lf 8265105228598277226574) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1876131) (lf 6789167508031340363788) (lf 1876131) (lf 1876131)) (lf 3162419)) (node (node (lf 10537361557) (lf 102265050841116) (lf 10537361557) (lf 10537361557)) (node (lf 14497161352) (lf 860278798225293332) (lf 14497161352) (lf 14497161352)) (node (lf 138554371817700) (lf 7748542319452104507412) (lf 138554371817700) (lf 138554371817700)) (lf 3506553))) (node (node (node (lf 4630585349) (lf 107214866432044) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652258) (lf 13826064462) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 103366625961301253300994070) (lf 14965932100) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8255135803) (lf 93463857627178) (lf 8255135803) (lf 8255135803))) (node (node (lf 3020038157) (lf 1080987066810892384) (lf 3020038157) (lf 3020038157)) (node (lf 29140480991253) (lf 981894682009878580) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389402717) (lf 7453223270889304653832) (lf 8389402717) (lf 8389402717)) (node (lf 17249050865) (lf 990902974870585418) (lf 17249050865) (lf 17249050865))) (node (node (lf 810733704834072708) (lf 16912449560) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16845856939) (lf 9150666047623862812768) (lf 16845856939) (lf 16845856939)) (node (lf 7315693605) (lf 8707691942095406694412) (lf 7315693605) (lf 7315693605)) (lf 3293511)) (node (node (lf 270363) (lf 963856087936139292) (lf 270363) (lf 270363)) (node (lf 6241738821) (lf 122605479460884) (lf 6241738821) (lf 6241738821)) (node (lf 1974385) (lf 7305658340891777351716) (lf 1974385) (lf 1974385)) (lf 878287698908119056))) (node (node (node (lf 1543577607) (lf 1135014320159031342) (lf 1543577607) (lf 1543577607)) (node (lf 1053944578863022218) (lf 123159932829786) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9076798001593970114710) (lf 945864786217418822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711438235534458972) (lf 1062947375842721842) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 9731956875) (lf 100065222246416) (lf 9731956875) (lf 9731956875)) (node (lf 1482901) (lf 119860189937728) (lf 1482901) (lf 1482901)) (node (lf 1826911) (lf 1062924286098440200) (lf 1826911) (lf 1826911)) (lf 3326217)) (node (node (lf 48929945329673) (lf 927841584031383576) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564855) (lf 105012487815176) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044900) (lf 1062926485121794060) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473755)) (node (node (lf 1269903) (lf 9298275991627431346204) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 1062954526426628132) (lf 1695823) (lf 1695823)) (node (lf 1990835) (lf 828752498369429540) (lf 1990835) (lf 1990835)) (lf 107214597963800))) (node (node (node (lf 13745036271623) (lf 1080971125435793466) (lf 13745036271623) (lf 13745036271623)) (node (lf 16040452263) (lf 100059853537324) (lf 16040452263) (lf 16040452263)) (node (lf 123159866687688) (lf 122610311200848) (lf 123159866687688) (lf 123159866687688)) (node (lf 1056891) (lf 990893079265935416) (lf 1056891) (lf 1056891))) (node (node (lf 9731956877) (lf 1116971880478670864) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 1135020369217814606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890961569) (lf 666609716033650700) (lf 123709890961569) (lf 123709890961569)) (lf 3522845)) (node (node (lf 14698127515) (lf 138551887888408) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504384708614) (lf 105012756250636) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 8707664924895688933396) (lf 15772246187) (lf 15772246187)) (lf 3178857)) (node (node (lf 10805813393) (lf 13423198254) (lf 10805813393) (lf 10805813393)) (node (lf 5436465169) (lf 860285396771553322) (lf 5436465169) (lf 5436465169)) (node (lf 138554707312820) (lf 8707809048879858073636) (lf 138554707312820) (lf 138554707312820)) (lf 927848736091652124)))) (node (node (node (node (lf 1335431) (lf 14631067738) (lf 1335431) (lf 1335431)) (node (lf 125356406513826) (lf 119859250413626) (lf 125356406513826) (lf 125356406513826)) (node (lf 5973368901) (lf 945860937456959544) (lf 5973368901) (lf 5973368901)) (node (lf 16712130777) (lf 972868784883367974) (lf 16712130777) (lf 16712130777))) (node (node (lf 10403029131) (lf 1117005968225271886) (lf 10403029131) (lf 10403029131)) (node (lf 133602945179827) (lf 819750793988456494) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510321755) (lf 6272523563778688778248) (lf 6510321755) (lf 6510321755)) (node (lf 9445859000902036996286) (lf 120952453726276) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1220629) (lf 360472) (lf 1220629) (lf 1220629)) (node (lf 136351858475188) (lf 9298140911126400680014) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892515) (lf 7969759128750899150860) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 14832345243) (lf 117658213859356) (lf 14832345243) (lf 14832345243)) (node (lf 129207314800843) (lf 860288693830090772) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 972858889278717972) (lf 7584210991) (lf 7584210991)) (lf 3375485))) (node (node (node (lf 2483200005) (lf 113260637044780) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 16107765872) (lf 1400875) (lf 1400875)) (node (lf 135804250415315) (lf 118753631862852) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598971) (lf 891806191687614506) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321394720901) (lf 1117024662070427760) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716973740181) (lf 8265105214304626065460) (lf 101716973740181) (lf 101716973740181)) (node (lf 761885) (lf 765686708007419912) (lf 761885) (lf 761885)) (node (lf 17248952545) (lf 8707854105766852788298) (lf 17248952545) (lf 17248952545))) (node (node (lf 5838675991) (lf 123151745122328) (lf 5838675991) (lf 5838675991)) (node (lf 16980074653) (lf 105013293342740) (lf 16980074653) (lf 16980074653)) (node (lf 1876133) (lf 990868890010025996) (lf 1876133) (lf 1876133)) (lf 3440975)) (node (node (lf 221207) (lf 981894680399265820) (lf 221207) (lf 221207)) (node (lf 6241738765) (lf 860278799299035172) (lf 6241738765) (lf 6241738765)) (node (lf 70926084153425) (lf 765702101170208804) (lf 70926084153425) (lf 70926084153425)) (lf 878297594512916496))) (node (node (node (lf 4765048839) (lf 1135014320561684532) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 138553498501216) (lf 59926403964941) (lf 59926403964941)) (node (lf 5973401625) (lf 111063492853834) (lf 5973401625) (lf 5973401625)) (node (lf 139105067180253) (lf 972878680487919672) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11745222795) (lf 123154966773776) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796951) (lf 1080977167783411776) (lf 31339772796951) (lf 31339772796951)) (node (lf 778319) (lf 7969903241739952013320) (lf 778319) (lf 778319)) (lf 3490065)) (node (node (lf 84628054144109948558278664) (lf 1116992771199516696) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11806492703664705568800) (lf 74773166686216) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621361844068098150) (lf 1062926485121990668) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3375457)) (node (node (lf 1564815) (lf 12482723884) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929432590) (lf 860288695038050342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 90165322743844) (lf 16846315699) (lf 16846315699)) (lf 113260637044760))) (node (node (node (lf 1188963496839159814) (lf 119857706909760) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 16174669969) (lf 117661166649388) (lf 16174669969) (lf 16174669969)) (node (lf 136354476007624) (lf 129749620613200) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007735) (lf 8707809059874974351416) (lf 1007735) (lf 1007735))) (node (node (lf 10805715081) (lf 1008916277358231568) (lf 10805715081) (lf 10805715081)) (node (lf 1515577) (lf 1135024767264325718) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 738667309266403340) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178789)) (node (node (lf 14698111115) (lf 1135020364117164056) (lf 14698111115) (lf 14698111115)) (node (lf 127008023060679) (lf 909832137485139980) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742765) (lf 828743700665794580) (lf 7315742765) (lf 7315742765)) (lf 3244397)) (node (node (lf 1335331) (lf 13423247412) (lf 1335331) (lf 1335331)) (node (lf 7584096337) (lf 990896932791222314) (lf 7584096337) (lf 7584096337)) (node (lf 8121147447) (lf 6789167522324991524902) (lf 8121147447) (lf 8121147447)) (lf 1335340))))) (node (node (node (node (node (lf 155655) (lf 12215148598) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 102266795671606) (lf 1351843) (lf 1351843)) (node (lf 7718232147) (lf 97862910771250) (lf 7718232147) (lf 7718232147)) (node (lf 16712130743) (lf 7305739406784581795878) (lf 16712130743) (lf 16712130743))) (node (node (lf 900799099506311300) (lf 119860190797914) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107552912) (lf 138551887888428) (lf 16107552912) (lf 16107552912)) (node (lf 138003542139091) (lf 1062964968028889170) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 1062950674377801784) (lf 2105595) (lf 2105595))) (node (node (lf 5570453523) (lf 8855401004873196158992) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 1080987069293920352) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 738667311682322444) (lf 942187) (lf 942187)) (lf 3326245)) (node (node (lf 10477894764999764770828) (lf 1135024762163740696) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486430125394151096454) (lf 990868890211549196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824881924623630630956) (lf 945837291111743508) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3482023))) (node (node (node (lf 1335443) (lf 16107724912) (lf 1335443) (lf 1335443)) (node (lf 30239724199943) (lf 13825065024) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241853509) (lf 108858027065412) (lf 6241853509) (lf 6241853509)) (node (lf 16711884985) (lf 1062940778773151782) (lf 16711884985) (lf 16711884985))) (node (node (lf 11476885643) (lf 1008923977362178134) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 7896026217641687826484) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6241869853) (lf 6051198663690790535176) (lf 6241869853) (lf 6241869853)) (node (lf 8658034801) (lf 1062968266563715140) (lf 8658034801) (lf 8658034801))) (node (node (lf 83417800140907063963435012) (lf 1638424) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 67623924949035) (lf 9298140915524447191126) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990819) (lf 828739301813977100) (lf 1990819) (lf 1990819)) (lf 3440961)) (node (node (lf 121506840682637) (lf 138548935098396) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053955576127045770) (lf 1004413777510744084) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 8707809040083765051412) (lf 16175194287) (lf 16175194287)) (lf 3539325))) (node (node (node (lf 11074084997) (lf 878300895061114926) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 123159127523406) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118211661586583) (lf 6980100164) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 8707854088174666743850) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771370446980) (lf 963849490866044944) (lf 85771370446980) (lf 85771370446980)) (node (lf 12148170901) (lf 963880283634581558) (lf 12148170901) (lf 12148170901)) (node (lf 139103053766813) (lf 7305739390291907379208) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293443) (lf 1062968266563715152) (lf 3293443) (lf 3293443))) (node (node (lf 14429642887) (lf 95661806960664) (lf 14429642887) (lf 14429642887)) (node (lf 16912957596) (lf 129755190755423) (lf 16912957596) (lf 16912957596)) (node (lf 16040911047) (lf 909804095912099852) (lf 16040911047) (lf 16040911047)) (lf 3342675)) (node (node (lf 516111) (lf 8043708243428550230044) (lf 516111) (lf 516111)) (node (lf 7315628113) (lf 891817740586237988) (lf 7315628113) (lf 7315628113)) (node (lf 140753663541484) (lf 765702103586127908) (lf 140753663541484) (lf 140753663541484)) (lf 963877532305375248))) (node (node (node (lf 11208351879) (lf 1008913531129298998) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 819750793317302316) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510288921) (lf 111063493050442) (lf 6510288921) (lf 6510288921)) (node (lf 2105597) (lf 891813888269008952) (lf 2105597) (lf 2105597))) (node (node (lf 7600842263877932630150) (lf 1008885487811002384) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 1135024762163740736) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 1062924286098538504) (lf 1843297) (lf 1843297)) (lf 3490073)) (node (node (lf 1269787) (lf 136347495432216) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 1062954524547579912) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 738671708118220820) (lf 16846266603) (lf 16846266603)) (lf 3514795)) (node (node (lf 6509830173) (lf 15033172012) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998051014) (lf 91265841102886) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980582629) (lf 891802893152731172) (lf 16980582629) (lf 16980582629)) (lf 123158389325848)))) (node (node (node (node (lf 1106053) (lf 1597504) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 133605361344659) (lf 105015306682418) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 8707691956389057855526) (lf 16577781943) (lf 16577781943))) (node (node (lf 109960827576452) (lf 136352865214584) (lf 109960827576452) (lf 109960827576452)) (node (lf 30240126951443) (lf 1117012562409111596) (lf 30240126951443) (lf 30240126951443)) (node (lf 9224371956933029675210) (lf 1062968266563772504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 111056043720772) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 10469212184) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 1135039060915486832) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 747674509326467084) (lf 1925349) (lf 1925349)) (lf 3457325)) (node (node (lf 10478164980977407000588) (lf 10469343260) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14497161414) (lf 1062926485121916940) (lf 14497161414) (lf 14497161414)) (node (lf 1135039063399416036) (lf 7748524305053594992660) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408249))) (node (node (node (lf 872488965) (lf 16913031292) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 16107044928) (lf 100617059360903) (lf 100617059360903)) (node (lf 1761367) (lf 5369266239) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 7969822195638356869162) (lf 8389615707) (lf 8389615707))) (node (node (lf 1155085) (lf 1008926176385433690) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1008905279020466228) (lf 1482805) (lf 1482805)) (node (lf 794717) (lf 6789140484234552836104) (lf 794717) (lf 794717)) (node (lf 8657969217) (lf 1062958370959196230) (lf 8657969217) (lf 8657969217))) (node (node (lf 85771907383428) (lf 15033171992) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550824091) (lf 9298239994716249522262) (lf 12550824091) (lf 12550824091)) (node (lf 7047258181) (lf 7969822179145682452492) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 14832345237) (lf 7896017197248293535772) (lf 14832345237) (lf 14832345237)) (node (lf 6241787979) (lf 990896931314827284) (lf 6241787979) (lf 6241787979)) (node (lf 16040911023) (lf 1062930883168501780) (lf 16040911023) (lf 16040911023)) (lf 3473791))) (node (node (node (lf 738671712145571973) (lf 963877534318641198) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 837765199679471754) (lf 123159664394326) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8191327264458147414166) (lf 129757338239044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711438235534573660) (lf 8707691962986127622194) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 5301739535) (lf 7600761199080276983824) (lf 5301739535) (lf 5301739535)) (node (lf 12416622741) (lf 9298122883533751631926) (lf 12416622741) (lf 12416622741)) (node (lf 1135030266232520860) (lf 8707691939896383438856) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3178761) (lf 8707854110164899299410) (lf 3178761) (lf 3178761))) (node (node (lf 31337759301653) (lf 1008905279020367896) (lf 31337759301653) (lf 31337759301653)) (node (lf 516151) (lf 860280996443275272) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 972854491232206860) (lf 15503777959) (lf 15503777959)) (lf 3490135)) (node (node (lf 1319055) (lf 9150548916650155622428) (lf 1319055) (lf 1319055)) (node (lf 6241689613) (lf 972882533879054372) (lf 6241689613) (lf 6241689613)) (node (lf 2023667) (lf 828752495953510436) (lf 2023667) (lf 2023667)) (lf 1135014318145765392))) (node (node (node (lf 13356032135) (lf 963877535123947578) (lf 13356032135) (lf 13356032135)) (node (lf 11745452175) (lf 109963242799148) (lf 11745452175) (lf 11745452175)) (node (lf 136904298930391) (lf 118760074313808) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072813) (lf 8117477220718175928376) (lf 2072813) (lf 2072813))) (node (node (lf 10035389081661512728588) (lf 8264952072126085890064) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135801968418967) (lf 981897981886939214) (lf 135801968418967) (lf 135801968418967)) (node (lf 106390194929471084095471648) (lf 6272559594774731063308) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3440925)) (node (node (lf 10537361555) (lf 123158724870168) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 860280996711710732) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 6789167512429386874900) (lf 16040943787) (lf 16040943787)) (lf 3260771)) (node (node (lf 4362346513) (lf 98967723868206) (lf 4362346513) (lf 4362346513)) (node (lf 8781650092016033906830) (lf 105014501376038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555110080740) (lf 972867685371740196) (lf 138555110080740) (lf 138555110080740)) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 13826023502) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 12482773050) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1089990970752647314) (lf 105015709040696) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66527500640313) (lf 891803991053746214) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2885804043) (lf 981897981551394894) (lf 2885804043) (lf 2885804043)) (node (lf 92487031319405306755432466) (lf 1117024657037197356) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956382669815962) (lf 1062970465587028060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 1062960569982206020) (lf 2023615) (lf 2023615))) (node (node (lf 14161240211) (lf 963856087935844376) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289750364184) (lf 9298122896727891165262) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1925351) (lf 765688907030675468) (lf 1925351) (lf 1925351)) (lf 3326259)) (node (node (lf 121506572230805) (lf 10469507100) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 860280997248581652) (lf 1663051) (lf 1663051)) (node (lf 138554573168868) (lf 8117477200926966628372) (lf 138554573168868) (lf 138554573168868)) (lf 3539321))) (node (node (node (lf 1409392645) (lf 10939269164) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 14362935382) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 103367511432038939215151126) (lf 115461539381316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 972870983906525226) (lf 16980599027) (lf 16980599027))) (node (node (lf 3020136461) (lf 1080987068958376032) (lf 3020136461) (lf 3020136461)) (node (lf 31339638464533) (lf 1008916279774150708) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321693) (lf 738665111048454152) (lf 6510321693) (lf 6510321693)) (node (lf 17249050849) (lf 111057654382666) (lf 17249050849) (lf 17249050849))) (node (node (lf 98966516703364) (lf 98959536521240) (lf 98966516703364) (lf 98966516703364)) (node (lf 9224227823600260169882) (lf 9298240000213807661152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 909804095509397516) (lf 6778560549) (lf 6778560549)) (lf 3342663)) (node (node (lf 270359) (lf 1008892084880932892) (lf 270359) (lf 270359)) (node (lf 7315480645) (lf 1062954525352886292) (lf 7315480645) (lf 7315480645)) (node (lf 62129856946281) (lf 747687703466000420) (lf 62129856946281) (lf 62129856946281)) (lf 10939924496))) (node (node (node (lf 2617319431) (lf 927848737702264884) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 136354072559706) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1777753) (lf 990900782491205702) (lf 1777753) (lf 1777753)) (node (lf 16980599021) (lf 891813885987291192) (lf 16980599021) (lf 16980599021))) (node (node (lf 9731956871) (lf 9664200720) (lf 9731956871) (lf 9731956871)) (node (lf 12148056213) (lf 123158724870208) (lf 12148056213) (lf 12148056213)) (node (lf 794719) (lf 891787498379329544) (lf 794719) (lf 794719)) (lf 3293453)) (node (node (lf 48932092846101) (lf 963870381587218456) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564847) (lf 891817738707189768) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 8707809035685718540300) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490139)) (node (node (lf 1564827) (lf 11677319212) (lf 1564827) (lf 1564827)) (node (lf 44535523139655) (lf 1062972118612672548) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 8707691955289546227748) (lf 16577880275) (lf 16577880275)) (lf 107214866432024))) (node (node (node (lf 9739988966106397196292) (lf 113260637044800) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384971431) (lf 963870381587218476) (lf 131403384971431) (lf 131403384971431)) (node (lf 136354476007638) (lf 12818645072) (lf 136354476007638) (lf 136354476007638)) (node (lf 1056887) (lf 101162049732664) (lf 1056887) (lf 1056887))) (node (node (lf 9731956873) (lf 927851484065415184) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 981902379933450326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564942040) (lf 7969660049559096819724) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359007)) (node (node (lf 12550627475) (lf 963883575726948376) (lf 12550627475) (lf 12550627475)) (node (lf 118211393167559) (lf 76972189843468) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224444023324234301610) (lf 828743699860488212) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625)) (node (node (lf 15100813469) (lf 123156980039726) (lf 15100813469) (lf 15100813469)) (node (lf 62128917192783) (lf 105014769516586) (lf 62128917192783) (lf 62128917192783)) (node (lf 138555109966004) (lf 8707836070477622345764) (lf 138555109966004) (lf 138555109966004)) (lf 963859940924637212)))) (node (node (node (node (lf 1597575) (lf 14631329882) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 123157785346106) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973368853) (lf 990896933730746424) (lf 5973368853) (lf 5973368853)) (node (lf 16712130745) (lf 990883183661285414) (lf 16712130745) (lf 16712130745))) (node (node (lf 11476770955) (lf 1135020366734786638) (lf 11476770955) (lf 11476770955)) (node (lf 102816619585683) (lf 8043600166933097791534) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057755) (lf 6789032397843495747592) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 6979977284) (lf 8658067577) (lf 8658067577))) (node (node (lf 29139004497941) (lf 12080021528) (lf 29139004497941) (lf 29139004497941)) (node (lf 16644513974) (lf 9298276019115222040654) (lf 16644513974) (lf 16644513974)) (node (lf 1990891) (lf 8117333081340843999244) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 88521223348365) (lf 119857237147676) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410416439435) (lf 105013293121556) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 990873288056635412) (lf 7449731119) (lf 7449731119)) (lf 3391869))) (node (node (node (lf 4630683653) (lf 113262784528428) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 16644636792) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311441748119) (lf 120959097602116) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 8707755008982864412714) (lf 16846315739) (lf 16846315739))) (node (node (lf 702640716170477700) (lf 9663873040) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416622771) (lf 981884780365217846) (lf 12416622771) (lf 12416622771)) (node (lf 8389369885) (lf 7305676339897124077576) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 1062960569982451786) (lf 3162371) (lf 3162371))) (node (node (lf 5838921751) (lf 131948911886360) (lf 5838921751) (lf 5838921751)) (node (lf 16980025501) (lf 105015306608690) (lf 16980025501) (lf 16980025501)) (node (lf 1892455) (lf 76972793823244) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 221199) (lf 1080973872201596956) (lf 221199) (lf 221199)) (node (lf 7315480589) (lf 860285396368900132) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132323242064) (lf 7305676355290286866468) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 878300893047848976))) (node (node (node (lf 9597689991) (lf 107214598045750) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 136355548954736) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769431) (lf 111057050402890) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599021) (lf 990893079265837112) (lf 16980599021) (lf 16980599021))) (node (node (lf 13892706443) (lf 136349106503696) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 1135020364117164096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 8707773004689676255240) (lf 1843423) (lf 1843423)) (lf 3277077)) (node (node (lf 84628054252200188107210772) (lf 113254932676632) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1441222253865320480) (lf 945860934235734024) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1621361844068098148) (lf 6272631656766815633428) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3408225)) (node (node (lf 8191210140627507527822) (lf 524332) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717255) (lf 105014501081126) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 972867685371641892) (lf 16309182643) (lf 16309182643)) (lf 113262784528408))) (node (node (node (lf 1188963496839159812) (lf 136352529055808) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1425552) (lf 119860189937708) (lf 1425552) (lf 1425552)) (node (lf 1794139) (lf 972892974609006674) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 972878681561825336) (lf 1007727) (lf 1007727))) (node (node (lf 720655664502898824) (lf 1080973871396290576) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558581) (lf 1008926176720978010) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564909216) (lf 7305649320498383061004) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195173)) (node (node (lf 14698373275) (lf 981902372551442456) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 76972189941772) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 8117396136133673811988) (lf 8389533805) (lf 8389533805)) (lf 3285391)) (node (node (lf 303139) (lf 113261777895476) (lf 303139) (lf 303139)) (node (lf 6510223377) (lf 1004423674591936554) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 7305676356389798494246) (lf 7986667575) (lf 7986667575)) (lf 1597484))))) (node (node (node (node (node (lf 548871) (lf 13087719478) (lf 548871) (lf 548871)) (node (lf 1368227) (lf 12214337590) (lf 1368227) (lf 1368227)) (node (lf 5839151123) (lf 891817741525762098) (lf 5839151123) (lf 5839151123)) (node (lf 16577880279) (lf 828753596270444582) (lf 16577880279) (lf 16577880279))) (node (node (lf 900799099506311300) (lf 123158725419104) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1966224) (lf 1008919572671741996) (lf 1966224) (lf 1966224)) (node (lf 138003542139083) (lf 1062972121699680338) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 909835981346619460) (lf 2105591) (lf 2105591))) (node (node (lf 10134659219) (lf 9298122862643030704144) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 1117015866312949856) (lf 66524279136281) (lf 66524279136281)) (node (lf 942147) (lf 8707601870102859120652) (lf 942147) (lf 942147)) (lf 3162407)) (node (node (lf 85837127537679366701088780) (lf 1080987063388209176) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466154191170060422) (lf 1004423672578670604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091627) (lf 972858889278619668) (lf 139104396091627) (lf 139104396091627)) (lf 3506545))) (node (node (node (lf 1597587) (lf 16644333688) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109418018) (lf 14362001472) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6241853461) (lf 111063492804676) (lf 6241853461) (lf 6241853461)) (node (lf 141303956054201) (lf 828755794488393770) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13624369291) (lf 1080981571400237142) (lf 13624369291) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 8264961099116549947444) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369947) (lf 666607517010395144) (lf 8389369947) (lf 8389369947)) (node (lf 8658034785) (lf 1062970465587003460) (lf 8658034785) (lf 8658034785))) (node (node (lf 99516339626131) (lf 13825064984) (lf 99516339626131) (lf 99516339626131)) (node (lf 11585104751532957909018) (lf 8855446079352376918102) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8929278100447367282850) (lf 7305739392490930634764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729)) (node (node (lf 14832378013) (lf 810733698323677212) (lf 14832378013) (lf 14832378013)) (node (lf 1053962173196812426) (lf 81370236452884) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 8117540251321749930004) (lf 16040943823) (lf 16040943823)) (lf 3359103))) (node (node (node (lf 10000375941) (lf 878301994572759086) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 131955220676686) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804116164759) (lf 14966128708) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 1062942977796407338) (lf 2072701) (lf 2072701))) (node (node (lf 85771571798148) (lf 1008885487810838544) (lf 85771571798148) (lf 85771571798148)) (node (lf 12416622757) (lf 981894682144096310) (lf 12416622757) (lf 12416622757)) (node (lf 139103322218653) (lf 828737103596027912) (lf 139103322218653) (lf 139103322218653)) (node (lf 3449251) (lf 1062970465587003472) (lf 3449251) (lf 3449251))) (node (node (lf 14429905047) (lf 819754091852234776) (lf 14429905047) (lf 14429905047)) (node (lf 16912908444) (lf 860264503768612872) (lf 16912908444) (lf 16912908444)) (node (lf 16040911015) (lf 8117477196528920117260) (lf 16040911015) (lf 16040911015)) (lf 3359063)) (node (node (lf 86441664369572614215221262) (lf 8855364982673246896156) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241787917) (lf 105014366961700) (lf 6241787917) (lf 6241787917)) (node (lf 1990771) (lf 8707628904894762926116) (lf 1990771) (lf 1990771)) (lf 981891930814890000))) (node (node (node (lf 13355835527) (lf 1116999922186387510) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 837765192095219756) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8120901657) (lf 1062960575552520266) (lf 8120901657) (lf 8120901657)) (node (lf 141304224653533) (lf 8707755016679445807160) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1187857) (lf 810727102059282448) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 1080987063388209216) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555800657) (lf 8707809033486695284744) (lf 53332555800657) (lf 53332555800657)) (lf 3522841)) (node (node (lf 3959660571) (lf 113263120072728) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 860268902083624972) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 8707601874500905631764) (lf 15906726091) (lf 15906726091)) (lf 3539297)) (node (node (lf 2214797329) (lf 16107044908) (lf 2214797329) (lf 2214797329)) (node (lf 999912930287337614) (lf 945860936248999974) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980582581) (lf 8707755005684329529380) (lf 16980582581) (lf 16980582581)) (lf 136352529055768)))) (node (node (node (node (lf 1138821) (lf 1638563) (lf 1138821) (lf 1138821)) (node (lf 10773132750418740527108) (lf 131953610063926) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1089990970954113218) (lf 1062954527366152242) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 91264834371622) (lf 16577650871) (lf 16577650871))) (node (node (lf 1138699) (lf 138551888207996) (lf 1138699) (lf 1138699)) (node (lf 32439284424723) (lf 1080987063388209196) (lf 32439284424723) (lf 32439284424723)) (node (lf 8191345281055680184474) (lf 120959097700444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 945866977925742660) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 85764859985944) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 1135043458961997944) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 7969741114352389636108) (lf 1990885) (lf 1990885)) (lf 3522861)) (node (node (lf 10478164982626875768844) (lf 95667980976156) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 118760746303624) (lf 1062972117002059788) (lf 118760746303624) (lf 118760746303624)) (node (lf 131957302051044) (lf 8707754996888236507156) (lf 131957302051044) (lf 131957302051044)) (lf 3424633))) (node (node (node (lf 1409359877) (lf 98960543219756) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 16643981376) (lf 127005875364007) (lf 127005875364007)) (node (lf 48934106587207) (lf 12818448452) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 828755796904312874) (lf 8389615675) (lf 8389615675))) (node (node (lf 24740957921293) (lf 1080983770423492698) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579237) (lf 1116991671687970868) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389402717) (lf 738665110243147784) (lf 8389402717) (lf 8389402717)) (node (lf 8657838145) (lf 945866977925791818) (lf 8657838145) (lf 8657838145))) (node (node (lf 98966516703378) (lf 16107044888) (lf 98966516703378) (lf 98966516703378)) (node (lf 16845856947) (lf 9298276023513268551766) (lf 16845856947) (lf 16845856947)) (node (lf 7047258149) (lf 8117396131735627300876) (lf 7047258149) (lf 7047258149)) (lf 3162439)) (node (node (lf 14832345229) (lf 7896026204447548293148) (lf 14832345229) (lf 14832345229)) (node (lf 7315529803) (lf 990873288258060308) (lf 7315529803) (lf 7315529803)) (node (lf 16040714415) (lf 6789149506826970382372) (lf 16040714415) (lf 16040714415)) (lf 3506559))) (node (node (node (lf 1105927) (lf 981891932828155950) (lf 1105927) (lf 1105927)) (node (lf 1053944579064422562) (lf 136353804124246) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076798002144061571222) (lf 108864469598278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227553884) (lf 97861904138290) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3154239495) (lf 7895909104260166680592) (lf 3154239495) (lf 3154239495)) (node (lf 12148056213) (lf 8855446061760190873654) (lf 12148056213) (lf 12148056213)) (node (lf 138553297944732) (lf 74772159954952) (lf 138553297944732) (lf 138553297944732)) (node (lf 3211529) (lf 1062964968028962898) (lf 3211529) (lf 3211529))) (node (node (lf 31337759301641) (lf 1116991671687872536) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 860285394489851912) (lf 516143) (lf 516143)) (node (lf 1108016365720617126) (lf 990868890010124300) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359067)) (node (node (lf 1564833) (lf 9298122869240100470812) (lf 1564833) (lf 1564833)) (node (lf 7315431437) (lf 990896932388569124) (lf 7315431437) (lf 7315431437)) (node (lf 2056435) (lf 828752496758816804) (lf 2056435) (lf 2056435)) (lf 1335320))) (node (node (node (lf 7305658333200028598407) (lf 981891933633462330) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452267) (lf 1008905279020367916) (lf 16040452267) (lf 16040452267)) (node (lf 136903762043081) (lf 118753631862864) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072797) (lf 8707773031077955321912) (lf 2072797) (lf 2072797))) (node (node (lf 10035389081661512728584) (lf 8264961079325340647440) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135801968320663) (lf 1008919579651211342) (lf 135801968320663) (lf 135801968320663)) (node (lf 106390194929471083827036192) (lf 6789068428839538032652) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3473693)) (node (node (lf 10537361547) (lf 131954818023448) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504854511682) (lf 860285394758287372) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 8707628896098669903892) (lf 16846250187) (lf 16846250187)) (lf 3309923)) (node (node (lf 6509830161) (lf 100067235512366) (lf 6509830161) (lf 6509830161)) (node (lf 6510223439) (lf 1062954526560845862) (lf 6510223439) (lf 6510223439)) (node (lf 138555110080692) (lf 90166933454884) (lf 138555110080692) (lf 138555110080692)) (lf 878304192388087836)))) (node (node (node (node (lf 1138823) (lf 14362632278) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 13423296570) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8929206034056095482002) (lf 105015709139000) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 8707755006783841157158) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 2885902347) (lf 1008919579315667022) (lf 2885902347) (lf 2885902347)) (node (lf 102816619602099) (lf 1135043453861691436) (lf 102816619602099) (lf 102816619602099)) (node (lf 1810525) (lf 129755190755432) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 115454224498756) (lf 1958111) (lf 1958111))) (node (node (lf 14161436819) (lf 1008892084880637976) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 8855419053356566134862) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990887) (lf 7305676342096147333132) (lf 1990887) (lf 1990887)) (lf 3506487)) (node (node (lf 10537361549) (lf 13423050780) (lf 10537361549) (lf 10537361549)) (node (lf 6107553867) (lf 1004396185324437524) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 8707773011286746021908) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 13423108140) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 14631370842) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215052822) (lf 115455096930372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 93465468239914) (lf 16980599019) (lf 16980599019))) (node (node (lf 80999653353768227677749252) (lf 1117015865977405536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416622771) (lf 1080973873812209716) (lf 12416622771) (lf 12416622771)) (node (lf 68725987057693) (lf 8707601867903835865096) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018097) (lf 1062960569982255178) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237015) (lf 13422133272) (lf 1237015) (lf 1237015)) (node (lf 12550840477) (lf 9298276029010826690656) (lf 12550840477) (lf 12550840477)) (node (lf 1941733) (lf 76971183210508) (lf 1941733) (lf 1941733)) (lf 3162443)) (node (node (lf 270351) (lf 927851484870721564) (lf 270351) (lf 270351)) (node (lf 5033730061) (lf 1062930883168428052) (lf 5033730061) (lf 5033730061)) (node (lf 70926084186217) (lf 8707610890496253411364) (lf 70926084186217) (lf 70926084186217)) (lf 13087408144))) (node (node (node (lf 4764803079) (lf 963877534721294388) (lf 4764803079) (lf 4764803079)) (node (lf 24741897609229) (lf 131956428636256) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510288983) (lf 1062958376529264710) (lf 6510288983) (lf 6510288983)) (node (lf 16980599005) (lf 909828284765208632) (lf 16980599005) (lf 16980599005))) (node (node (lf 11745239183) (lf 13422952464) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 131954818023488) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 8707754990291166740488) (lf 778331) (lf 778331)) (lf 3375377)) (node (node (lf 31338296188937) (lf 981884780365135896) (lf 31338296188937) (lf 31338296188937)) (node (lf 1441187619047669792) (lf 909832137216704520) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1621357445551800420) (lf 8707836057283482812428) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3539291)) (node (node (lf 1237135) (lf 12080021548) (lf 1237135) (lf 1237135)) (node (lf 43435743043599) (lf 860280998456541222) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 891802890871013412) (lf 16577880243) (lf 16577880243)) (lf 13086752792))) (node (node (node (lf 1188959098322862084) (lf 117658683621440) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131403384971407) (lf 13422297132) (lf 131403384971407) (lf 131403384971407)) (node (lf 136354006221000) (lf 6980100176) (lf 136354006221000) (lf 136354006221000)) (node (lf 1056879) (lf 1062950674377605176) (lf 1056879) (lf 1056879))) (node (node (lf 9731940489) (lf 963880281084444688) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 1008923977697722454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1013431976714764448) (lf 8707529812508821061644) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3473695)) (node (node (lf 14698111123) (lf 981897974504865816) (lf 14698111123) (lf 14698111123)) (node (lf 127007486189767) (lf 122604942295052) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 7305739396888977145876) (lf 1941613) (lf 1941613)) (lf 3309929)) (node (node (lf 15100813457) (lf 100067638165556) (lf 15100813457) (lf 15100813457)) (node (lf 53331750412305) (lf 93464864260138) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 8707854084876131860516) (lf 2023543) (lf 2023543)) (lf 981891931620196380)))) (node (node (node (node (lf 1204363) (lf 15033720928) (lf 1204363) (lf 1204363)) (node (lf 1026919682161262724) (lf 131953878499386) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6241804357) (lf 105015709335608) (lf 6241804357) (lf 6241804357)) (node (lf 136905775325369) (lf 91266445082662) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13624254603) (lf 1135020368882270286) (lf 13624254603) (lf 13624254603)) (node (lf 133603213631667) (lf 8264961095818015064110) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 630578719991365640) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 129749620490308) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946361877) (lf 12214255640) (lf 1946361877) (lf 1946361877)) (node (lf 16644513972) (lf 8265123247394833252438) (lf 16644513972) (lf 16644513972)) (node (lf 1925315) (lf 765688909446594572) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 10805813397) (lf 123155772080156) (lf 10805813397) (lf 10805813397)) (node (lf 129206509461643) (lf 81370236354580) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194347) (lf 81370840432660) (lf 16175194347) (lf 16175194347)) (lf 3416479))) (node (node (node (lf 4630814725) (lf 119859854393388) (lf 4630814725) (lf 4630814725)) (node (lf 58827026571307) (lf 16913072252) (lf 58827026571307) (lf 58827026571307)) (node (lf 135804250415303) (lf 120952655151172) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315707) (lf 93465468338218) (lf 16846315707) (lf 16846315707))) (node (node (lf 702640716170477700) (lf 810727101253746704) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12148170917) (lf 1008906378532094006) (lf 12148170917) (lf 12148170917)) (node (lf 8389369885) (lf 7453250292487068925960) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 972892974139195472) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 136347495268376) (lf 12282159251) (lf 12282159251)) (node (lf 12483723420) (lf 105015709261880) (lf 12483723420) (lf 12483723420)) (node (lf 7047274567) (lf 1062926485121695756) (lf 7047274567) (lf 7047274567)) (lf 3195219)) (node (node (lf 778267) (lf 1117002669220626460) (lf 778267) (lf 778267)) (node (lf 6241787973) (lf 860288694903832612) (lf 6241787973) (lf 6241787973)) (node (lf 13577380161132323209296) (lf 765702101975515172) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 878301992559493136))) (node (node (node (lf 10134560903) (lf 927841589735833654) (lf 10134560903) (lf 10134560903)) (node (lf 1351139264859291660) (lf 138554572243056) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 53332287348761) (lf 122609103142986) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599005) (lf 101162049634360) (lf 16980599005) (lf 16980599005))) (node (node (lf 11745222791) (lf 138548129792016) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 981902372551442496) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 972852292208951304) (lf 1827035) (lf 1827035)) (lf 3293461)) (node (node (lf 84628054252196339615170568) (lf 117653516058648) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 565315) (lf 945830694914506760) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 6789140490831622602772) (lf 1925227) (lf 1925227)) (lf 3440993)) (node (node (lf 2214830105) (lf 1638444) (lf 2214830105) (lf 2214830105)) (node (lf 113813078204559) (lf 91265841004582) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582643) (lf 90166933356580) (lf 16980582643) (lf 16980582643)) (lf 117658683621400))) (node (node (node (lf 110510650499207) (lf 113263121031246) (lf 110510650499207) (lf 110510650499207)) (node (lf 1966254) (lf 123158724870188) (lf 1966254) (lf 1966254)) (node (lf 104576584825608357357961242) (lf 1004423677276291154) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 8707836081472738623544) (lf 1007711) (lf 1007711))) (node (node (lf 1204243) (lf 1117002668415320080) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 1080983770759037018) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 738667310071709708) (lf 843877) (lf 843877)) (lf 3227941)) (node (node (lf 1286173) (lf 1008923970718318616) (lf 1286173) (lf 1286173)) (node (lf 118211393151111) (lf 945860934504169484) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930605) (lf 828743702276407316) (lf 68727060930605) (lf 68727060930605)) (lf 3375473)) (node (node (lf 319523) (lf 123157382692916) (lf 319523) (lf 319523)) (node (lf 7583965201) (lf 1062954526829281322) (lf 7583965201) (lf 7583965201)) (node (lf 16712130803) (lf 765703201487142950) (lf 16712130803) (lf 16712130803)) (lf 11678277678))))))
set_option maxRecDepth 524288 in
private def p25000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9e210dc20504350fb627183ec849b0824126425184120942127c209049d123626f848c87530da41d443a386d20e8a1d0c36907410f9e27183e687cb138c1f243eb89c60faa179c35305e50bde1a982f685f30d4c17c440f86d6103a19ac351066908de10382368467081c1194239840e08e2129c20904a50a8e10582a2854f082c153441786d6105a208c36b082108c61038230870f0d9c1c3445389c2114a228c4e108a1113e270844e85e30d4c17842f586a60bd2155c20b05550a9610582a48553082c1544255841209521c4c36707110e161b3838487030d9c1c0438386ce0e0a1d2c36907490e9e1b483a6882b0dac20a444b89c2112a226c4e1089913e626e84f8892b137c24a449189be1242247c4df091d124e26f84929db70da476d44f789ba13da27ac4dd09e913ee26e84fa9f2b0d9c7ca4f9f8a723c6a7b0c36b1ec13d461048f50809714ec0254efb89c23bea788c20b1e213bf61a98efc9f3b06b40974f9b82ba1d7c371c7910dc508d62a682348e9b1d943a64f9984da02841284f9782f604d27cac06d0a9a0e2206fc0df01b600a27c9c519003a3cc27c8c4d50d5e13aa7c7c6af08ca12c408f8f7f1e663e227c6ca23124a0c0c504441386d6104a7c5c4b11ee13e260f1816703113e160bd80d303b93d1e35384d91f06100c3a787510f521e7c3ad87491f0a3d1a7c3c16709b23e0c201874f0ea21ea43cf86e90e9206247c2c1b508691bce39686f29ee307c47b84f8382d618cc201847e89df1354277497f88ce118c22c897e9f0316842cf85268f1f1e443c74f7f89aa079425884ea9efb3df44918305123d3df61878307140d3dee3e8830f10193de602180829eef09ac12744138bba104a508ca1112613dd6270860b06f61142209c11708253dce3598f151ebe149a7b8c4d50d5e13ac78e86c89edf0da42b985269edb01140308082942328bc1818a109ed7043420a4f69802a00740414f67808604b47b2c01901053d8e03082369ec3137c270840e9ebf152c2a3869a8527080c1494a8d9516100c5464f5d86d604342094f158d663c527adc36b08253d6629c821c9eaf14fc02b855900f23d563bb86d18eb21b4239bc04301111c4639b87109ea7032c1344f518ae602a41294f4f8a5a15626b6c5ad0b52149a67ac2010122091a27ec6bb09f92abe230845f160d2aa6554815902a633ba554cd2d02a233d2551caa3155234ec1da8d5895532a8c55483b31a7d2aa61dc8aa39a92351c1e58d34929f0f1c1e183b11d21252665c8d6d02a638b24a3c951128e2524551830f155125261818307155d251e4a8894f128e0c144a44f4d8d1a1a143144f4b87760edc75346df8eb21b7a10cc04904313d2633785ee92cb15344b24f4788c613aa1f4c4dd01b20fa21aec6a1069207c41ae4f458d460d6a549c4d50d561004276404b840a0b54025473b8b621ac434d40a384f2028c07183a48e271e5c389421f8b0215f4549404b8096087a365c0d901f91b1e29385df0b150f6e26a87470e961b2c363875b0e7613b40db83da9da30d247684f4386ce019c0718388846b081c036827304693d0616f89649e7f3a641e78d4c9e7b027c1d14f3b89c21654014816d03b93ce63908f378f521c4279ac1cf03b603f2799c75d0dd71e7c37545b18c6e18d429340c78ad616c2061c0c3001e031a798c20704693cbe04f83a492cb081c4b24f2d9e563a7c7938e8c9e573cac1db83b51aa53cae75b83cf1a8933666678ce5076a3362794c16909013c9e1de83b51a6d3bbe27180e31ddd3c9604f83a69e473c8c74f83cd1aa53c8e1e583d11a6d3c866a78ec7079e3a6a78fc4d503e23b442768f1d8e521d8e3b287629e37012410e4f19808e041c0144f1786a2190c78ac59f0d353c4e26f83510c8a1a6a788c5dd022e0a9a787c52f04293c362a1805b06e53c2e76b879980ee1b3e37e87990d9d3c2607b80828257042c02381a902553c1e0ae87470f521b82782c3ab1ce13c0e0fe803704ba085a3c5c04101ee03023bdc78b0ef53c0607385b305013bfe29b8e7f1cb60f047384efd8c1e051c17a42138072080412b853504253bee3078147089d3be60f281c709d61bd43d4875a8dbb1c043be86dc9def1b943b28792826b18e4248412f826a0044097408d813a02f2045c08d001a022a77ac4dd09f93bc61b48ef09de7041c0954ef18ae602a41d247418a061562084c09d04d60942083c109020e0772383c7410e0d3bbe2d783e89dbb082c1628edc9ddb138c1f447338eb21cca39bc7a90efd1cbe3cb87368d7f1afc3974eeb8e5e1d063cb87728e171e5c38546c38d861d023bac53f06e11b0636087748e631b043984ee9840a086210ec20504393b9e3cb8706844308141104ee5821a04ca771c7610db31e1436c45958282051401445918b2a14342c84ee1828604fc0144ac18c7205cc248496580da08da0e2c1c5037a18bc194864f12b71c6c3d4879a8d930d241ae45f58b360fec35584d7019607bc276875b0ec21b2c364874f0db21e0c24080ed077a16f22f7c5f50a1e17ba4a8c95b12ca0c34180895092cb256c56082ff12c9256e18582fd0612256a76fc46508c6115c4c14edd8216174c1534edb82de05cc1d34ed99db239bc1e78e569db30ef41db8e609daf07f410948fd960a0ff447e4ed5808e04ca769c41b084a368a768c1f106b5) (q (ReplayFast.packedGroup 6 0x175a843c62f0c9d421605881e10315420e35d8fb0a10307dc27e507f83a212527ecceed07d60e6c7ec504583de033482284eea0fb01e43678214a0f70db41c8507982fa19142484f7b8d423dea83bc0d301aa00a283ac1f509f141ce0fb8ef4a02f07bc1fb901685bb17f409e82dca0e304ec2fc8434a0df3b84014829905e93c6604e82091e312cd666681531b012a3e59a821f151d3cce79984ea966b087c2c18b34955f25b45578af6a0db118c4b8506b8afe194a834c14708a5419e0f5816095f3419c57c846912d1419e22e845f12e141962fc861894eb04e409d8a74952f2a8c3cf8e91079e3aea088c115022207724a0c5810afa2a5a49ec9410afa24f24c5c5811315418e48680b5123541860f486a306120d6a82fc6a30c5a129c7fa505d86a205c40ee502381c2168c811505b895e11947b8502d84a2169c81650598b5e038c1f55057833e041a82ac71d0e45414e04e8fb88e1b1c3412f4fb98ad20942599c1f11f71242e3198fda91eb0fbc1fe88f492132ccc48483fb12152cce1fe83ff166541462e985f09dc73b8c076500da01a03b2827c0410179412682481770545413602a822aa0933c4482482a4a09718b432750498bb61242823c13f05e141161ec873d0ec1410e08582a2a083051c2284f7b89d63dec32641c5847a071281fc36b06d2123a81ec17703b940ee342868909263f260e98eec8eb318b43ac8fc90c9d40e6379864ca06f11947c8503583ea3fea819c0431ea600a2818cf53010540be7bd84eaa05b15cc776502b808604c2814c50d0a3a17c2813c53b043540963a5875e9f473e8c1ec502386f20faa810c3750719061e08f8186a03f1d443ae501d8e3e120280dc6c9031640663788728a02f03340764fad8d6a3eb280ac7470eb613ba79dc0bb1e7505b60b6816f0051404e09c8160a02317447ae500f83ba0ba413c500d8db21bd22fac16b0c6617d2805c6a31fe1402639c83d8a00f181c34d45d78bae1a6a802c59d04cd400e2ac90018d821bf27ffcedb07d93ff6394876309dd3e8e7d180ec9ff71aec27d4ff98ad2093a7fbc6a31feb1b243278ff38efa1c8a7f8c1ed01661b6a7dbc1f11f6d3ebe7d785bc9fdf06f436d4fed8c660e5c2404feb86b63eac0b04fe99dc20bda7f1c1e3096e3f8a7f3c64509293f962fe813d086d3f8e2008fb69fc3011c05f46db8d921b6c07642a18c7e05d415083349fbf1e242de46f38de61e927eec25d1a31346e68d825d1c853e1e7c380ec9fb705ac2404fd986ee149a7ebc0611e613f5612883349fa704ec0b04fd18d461b227e7c17309253f362a683869f97074c07e4fc98e3e1e8a0e2c62f0c9e07143cd8f3704cd3f1e0be864509253f1608f81888dcf056c37387569f8707942764fc183c63efe35686c89f7b130c27d4fbb8b4a171236dc6db0e513eb62638fac84c31b24130870d8e1a1c9a7dcc6af0d913cce799818a9f6f1abc3648f1d09d93ed60b3818a9f67027c06247898e561e227d8c1f709f53ebe3c384ee9f5b07d427d4fab8dca1ca27d4c62d1f4f100c23f4fa589da1e1e3b187869f471ce436b4fa18b3a09a27c3c6d90ddd3e16316847e9f0713ac3278f7b8efa1d7278ac13b1e293dde0fa8ef49ee702840548eec9ea7017402f81dc8e1f1c3c3d24f4b8b460faa7a3c01701053d162d185c49e530dd42284f27808a3ba2791c1170bba0aa2790c00d003204ca78fc77d0ca53c5637181609e1f081c7b94f0b894a3e1a363c5370d8d3be626a8ef88beb126c2fa4a118bf23d1a051c36901451ebe0188f0a8f5b0d2478f47ab9e463c823d4c4df1f091e9e26b8f828f3f0ef47a5479d8c6e3c523cbcf7b10511e461038f768f0b0d3c7a947759efa28423b2c3491e891d6626b8f288eab0d843ba472d83fa3c3a1ccc3af1e4d042610481088523080c148420f83fa083a133c34f04cd090e1008242848f08041234245840209121b1c363073113b626a84ec86df0d841b7437386c20dca16ec34d05b908ae0ff822a844f07fc113422983fe08a2134c34f04d108560fe8214842307f4108421783fa085a14ac20305290d6e1a4835a86b30d241ac435786920d5a1b8c36106e110261b284088903135c24043d989b60f62395c72d0e551c3e396870e8dcf1cb437341c78eca071a378c7650de11c7e3b287548db71d9436d46e58eca1b92382c71f0e091b4e38f86d28e2b1c7c38a400b8eb2002a36ac7590da91d0e3ac87428f071e143c1473d8f0a1cf2386c7850e191d2e3c8874a8efb1e7c3ce47518f3e1d4238ec79f0e391db63d4876c8d8b1ea4362474f8f521d3a3a3c7a90e8d1ce63d487388e371ea438d47198efa1c623b4c7970ed11af63cb86bc8d071eb434147718f561a0a3b7c7af0d051db63d386828a131db4284476b8ed614223b4c7690a111be63b885088def1dbc28441c78df2071a37ac6f7038d1b1637a81c680171b1400546bd8d7a002a193c34b064d0ca61a5832888ff135c23f443589b210d2219c4d9086510de26c843689d7135427544e989aa13a2769c4291da53e661048f989f2f137c7cb4f9183e23e4209ac4df026913f626e84fc9ec7081c7b14f6f84123dba7b5c36b1ed53d062a68f408433081410c4a9383de2a4a768c6af1da13cf61b48f3c9e4b0da47924f038a663c0a797c3691e5d3c361b08f0c95831314560427986aa) (ReplayFast.packedGroup 6 0x80c1a9835517d208c21b9c5150b2508c61a983550462003410e42ab8da22ef2101c20304d309a4297852d178109a6621853517a1080e3a0820317b2310c0ed835306aa08c411980170a2a09fc7a583a518ea0eac63242038e822d24155820316ae09a43a0861306a60d54119853d07f20d543a083530466142c2f3837287f300fc10a86fd0d823d3a1b9c74117b2308c29f83730dfa1b042ab85b30b210dce1a98355042a00c45a9859300c22ed2134c74116920aac1018b5704d21de43828215007e00ec1698b9c84d31d045ec8269184614fc2ab8741040616cc33683718a6e17b428e858a84d31d04155820317b209a41b882d317450dc629b84230856314c62a85d1178909a63a08b49007e080c5ab82150df61afc29f82130aae0fe421184290d4a16cc3a082030aee0d4c1aa87110472013c1b883730b320fc42fc85bd0f021dfc3a58f37086a41c40e0813d04d2250a388c50b0a2a163a1fcc74104062d5c5a482130a7e00fc10a87030da21bec35f857707f242345aa8b61077e2d621fcc6a500ae2ef403b837106e6116c0f383f90b321c445df830f12892efe09d90650f0b3bdc0ae4711a1161c443c24b4985562f045a48bbe96ab14dc1a983550cd62d542f64bcd8a6e2f1633585ec977f0d4c3ba831d177d2d265a482cd0c4a2e442148bcc9693184c5ec8bc517a22efc5a480331eae05441698b9097a7120c20749f7a13227da109c03f042608525dec05700f12d9601d815120f90aae155820296af0ab41554b4f801a006409845b58cda17ca155c3512139084e37e86c12141080e1a8835306aa080c10985b5169e00641558b558a2e08ca5a7c35306aa08c25a6c05702a201e22dacbd906a60d546018c07177a303c1188b4d0a2a00fc1a88355002e018412a8b4f17e616d412c8ed6969b0d4c1aa823285470a941518517003208e23aac35106a6423c601421386a20d4c60685d305860a92101c2031886325c10983cf1711084e10983b518c9084e5ec869903b60d4c1aa82330a2a0fac79742038426080c8468b528407080c8468b6484070ed45aa8bed040615845a64203876a2d5410185cb0ea92d568468b568eab0d4c1aa82310466423400b851516ba0e9c24183cb16c1080e1da835f17a6080c3b5873117b20d4c1aa82310466423402780170a2a2d545ab83a507a61d525e9cbd906a60d5429e853f047201845aa4b4da11a2d325a4d08d1691084e5ec82131846315c5ec83c1189d084e1098bc117a60f045e34bb58a2a08e22dac03307820f3c1da85b4842714fc02b8031042631245da86fb0e061bf435f86d10d821d5403b855707f230ba5dac3510e5a3b5c15682b3173a0cfc12e81a916e52e2e03b8f010aad084e018835117d6084c1e083cf076a16d43968ed7055a0acc12c8b95215e2db22dac53f00ae1bec38186fd0d7e1b44360875500f201dc2ab81e7019a16d47d142138062015c5ff8bef0d7e1d5410987030da201dc1f98c7884270d443968213055a0acc5c590af17692fbe018853f00ae0d4c36686fb0ee601e43968559055a0c34309831b18412fae5f58bed18ce0edc8538b8a97db0d441aa8573015209525f5c3cf076a2fac04e80a916f52fae1a8835504992fa6285823297cf40042ab4be38ac21da25f0c3530ee92f7629790030e592f6e3678ed68e871d0c3814aef80161c0a47ac8f515de0fcc47d4bd986a60d545ebc54d00da08e25c9c5671e492a661aa827c8e831d045c982d315312eee031808896d71c14108436f8a7e0dba5a5c4831e491d063a08beb08562f723a0c7410a6e2f745f783c117c52a8603183868e832f5c5b586fd0d821d048588bbb17ba14d42118be70ba219bc2f68bed0c2642845f084391eb600645509091070e14f42ac4aa1a1622eec5f6853500762a845a54bd797d210a45ee474195320b2c5ed8bdd08562fac859830f217e42c45dd8b6b0df61bf438986c117da2f5c297874097af42cc54c82ad05960b0c5ed8bd906060a4a5b5cb6b21622eec01d8a99055a431410b4b6ba1622eec1a8909f17ae096412b8bef16d6432633890c7835e0d12862c52f17d9430e0d78351153719bc1a2494586a60d5454d8307128942ce4ee8a9921660b4c5c950b3a1622eec84f8bd704ae2dac1aa90b515320b2c5a590b317b5427e8588bbb214e3fe484f50c18ba217b285fc10302022f9c5ec90bd86a20d4c85dc1170bba0aaa85cc5670b1542de29d821ca16b03dc13e50a786a20d5485350b382a2248a858c2d115313fe61a883551ff142be0d4833ea15b0d4c855c62506353b560d58ed4a1530d441a050a7813a0932852c6130635428e29f805706e5428629f8f4ea13710e47ae50958086424e0868130a1230e2c7a7853f17c12a6654c909117b12a668138bbb06a6424c54c4aa186aa426a54cc35306aa425454c83511542409c5dd8a69047a2f5c127824d0ad2027484fcbef04ba2daa110c35106a60a94151850f0022088284ac3530632425284ec66d0681426e38186fd0da21b0403e8f010ab9425684a8bdb2133247418189f8a12f0d4c18c5095a1222f641a990951776424e1579092a12b42445ec835300962e4c158909386322f6a848c35106a6423e2e982a4a11b0d4c1aa80610461422e2cd85bca0e311848385089869618bc3b646db83da1b6a2edc403072e128475c45d78bb6))) (q (q (ReplayFast.packedGroup 6 0x3f2e29b856919213e8e3128f589ec30ad410a4f5985960c7a784c3f114893c0629d8c1c9dcb184c7ab4b4d805e2d3267acf590b89330e49684571251325e5f3821499270b447934c918cda1632647c1a91fc10876022821c810f010407b808699130b340d5812e990f011c0d4808c98eb3b9c3664c73813a09422dac5370b69318e0d48c8898b306a40974c238da61cd2609cc63075631ca5fec05520f92fc60308be380823c225eac04917412ee6100852b17c5089e16c8226976706a41a34ba1858e3ba25cbc049216d1e1e5d08c0f0f0d2dfe00f800f02591e1e5fe87871772012c5ea478797421e1c62c8b9717fa2ee45d98b7f1846321a5d9c4e109c6150429f8bf096ff137c27181fd0a5e31d46478b7f1766157c1d04b7f98ea323c01b852f16fd2ece1b2870b0ed233d42e583211766304a600c0550f5d2ff61e483cf18652e5e5d08c7518b22e5c63a8c011922137426f83d109962ff2648cc75035a0f445fe4c8f84ba095c6004c59981e2e82623c1ad059204ba610c5cb05b20a4a5f8cc591f2a2fc25d0cba1188e137426f8c2099130b241a34ba583e21abc1ad8f1d1f21132633784c897432e941db8ba09907010c0308088988f311c64183b71881320e1dd8c4698c315a42c64c47985e3184631841f18552ece2e9810b058a0aa23c3cc47185e320c26e84df0f0e107c5d98c91184319bc6104c799f3613aa1b9c50b06e531d626f84e3015215cc1d44c678ba60aa2632cff30c95315e195833e98ab03448024787884630bc64145bf8f0e16fa629cff30c99313e5ed807c98870e340444c2389c2137c6114c2f8ba23d82611c10d082130860d684cc983b0b1c10d4c1b808a3d62607c4df09c630362b383a098171a8432941e1897e0ffc05881e10d3e3fbc80d4bef8d4618b47fa4bb180da3f325d6c6b70c512ea60888f5a973707247e54b9980b608a25cac25719852e2e34985c4971318e42464b838ad2164a5bfc6fb1dad2dee2978ed696f3159c1d24b6f8a2a3cc25b6c573074d2da626484d102e612525b3c54100aa08a25aec32b05512d4e2b0825b19e92d1e2a0904c953714fc2ac4a73885a184c23b4a718c1e41a24d4c3810712018c1c9472f803e03122dbc5d109063daa281c535007e085223ec351219109561a882cb213909065b48a990482300c5b98b9d00760acc0808255187211f428186fb04d20852281c2031dce1c4c14985030b8e172c1158c3500aa016c5a98c23008203dc21c8b891eb5141638986fa88fb30e454c8c0304060b645388c1484ab2dcc5ce8351084e2a6c61e424196d22a64101803f0a6a16dc5b78b67056604041208b6d08fa2dc416c82150df63b9c38982930a06171c2e5822b16fe013c02a805b168e2de412a8429170109561a88355071610e41c38f5b0a2a007c12a447d885610a45c1829117010f4e16585ee86c71b14390424182020acc29a803f084610ac2148b7f17062e042e8824116e20a4616586251e91090610182d9042a1bec77387130e5e0a4c14885050a06089c1158241009e015402d8b4716f20e2c21c8383081e0f4c23e848306c62dea2dbc3510b6e2e642158a9b181516de5ca85b7135210ac5d849a9972a16dc8618c8e8b6f26a45398bad035e16dc5cd82cb17dd16de15785b694e714d401f8425175229c45cd82af17160852538c35314e126a629a803f06a60acc2158429042a1bf436085b7035e32244d48a71859642aa4d4cb5d183916de1018535007e085437f877b06a20d4c19f83450c8e0b2c337866d183a324c16c82590ac216145388a73135216dc1918bfb83c6406a5cad0a706a22e542158bfb153706bc54d4c078cda2fca5f7c35117dd2ffe29b85f297e714dc2b3859297db18942f74be98e561e525e8c61917971e54395835a978b1aa41ad4b6996d22f025c8c2c921592da65b48bc506a22f2c5c8842b17a12f2e1a881a906892f165e582d317892f3e086812c97972fb45e5835117d22f3c5f7c1af067d2fa62158b91008e2fa25f6c41f0cde2f3a5f5c50d0a3a17b25f4c1a91dc92f6616985ee978b2e4421590c3179d2a6654c822105862f125e8d0c7179d2f1685e835106a6410c5e58bc108462e42110c2bf04412d5615c8220953308341348b5515312ed60088b89803e03025b1c041010a2d8600b80c096af004400f80be96ab2d5c5aa8bb1178a2d845aa8b89040600fc07382b5042a1c0c3688bb516c52f165aa8c1f06a20d4c2e982bd05492d8e07b8b6296c32d5c5b98b9d1532039c1448b610076080c3aa82bd182a085438186d1176a03dc5a94bb580aa054403a4b5786a60d445ab4ba38a1e14742c94b5586a20d4c5aa8b578582410a5aacb55007e0d441a98b570ba60a9415682bd0e5a2e6c5c5c6fd0d822d76101854106a63df47a74b5796aa2e2c85e8b5708462dfa5abc03f04061cb485e835106a6108c2e982a5057a306c5ab8b5d00aa2d925abc6fd0d82080c2a08b570aad2e2e1a88353055a423a5aac28916aa2d86156875496ab0a243aa8b550e5a00ec5acc2c117392d565b98b5516a60d5485a4b578b660d5407b828296ab1bf436087030da2080c2a0835500aa00c45c54b4984ba3b5a4a2c0771eaa155a4a1cb7304ae2fd23c0c6150ab11dfe29f85568e8317447ad43f985a604c2118c1a90189024e048809317ea2fb461342038e82) (ReplayFast.packedGroup 6 0x219c3f34aa3876e39a23cfcaa3152e1e7c1e883cd1d29468626784fa86c704e41b151559e4629c2115c05b04553f1625e8fc4a03315f48434fcf89863f3a0c7d019155d047608e818ea1d712848aa48f3861e43aa473c77d0c9107e60d181f89193045c20a48c191ce2324479830d11812326184830b1191239e50188e7061e22fa8cfc1c909f52f6e5ed8078a303119c8c0519d8026008405f514199be4504738487d88ee42023e9c7d7060a1f4a433c87d0606219a8cdc6ad06b546662a28388a32f174c153519581b20f9a8b9c0570f5d336e1d78cda922307c40f281eb1221251e4a38efea28305446cd5107a0822aba57cc545070113e60fb84f8955f2be45574ac5827604e45625019a28a45024dac96303be26d275fce991d7e107c761418fa2e640640c74adba20e2b6a8c9c56b074945360f1914ca32317ec8aa518f813602640ee48d987fa0fbc46c518d80ce0e128c5c56d04a1462605281dca30f064406251858a4a10528c1c00d002e03128c0c465160d210e0a3884305f145fe02380c5003e04b28bec30f08d212d45d2517b802e0e1277cc49f02d23be28bcc56d049d452e08f84bb22191d363a687289d6f0fc41cb8eb6a1e3119c8a5485d8bf643c23ebc7d7060e21728bbc9a9071945d60858ed4a2e7078c1ad517183de0fdc277516f895e2e928b6c1e30eca2fa48a9515589b63fb43199154a21b077c886835aa2d7047c0f484bd0eca443639287290dc61bc48865169827217ec3c251678612280a8b2c1cb089d458e17a82f302863cc28afd15f05f144ee25e913aa2c311c4839515f83a20cd28aec11f0f09456e2b1858ca2b3081c10582f2a2af15b4639510da21a05728aac7510ee141a62d59068a2a71a7430c4da59b4a106c6c55151802a008c062514f820e04b28a6c4bb0d4a15f43298ff306b5452e0908784a293011c0965147889e112c0a28384a28b0dac1b3844a9087082c1b585dd0a4d210642088430a4d450e0cc80c49f370a6c17a49a788ca07ac08f8f9b1efd24d62329064921f269c49a8123121d45062ca8450a27f18bc326414188a20504225513d8142094289dc64d0de71bcc0c44f1f8d3a07a478f830f0ec941ee038907a8cf71e3c3be867aa1bf0c3c86f513994fe0fbc53c5137816a047c8985135823e058a262c4c51f9d1e163c28618a2670cac12751318b0612fc0b186f30ca5039600f801901c913f623584fca25f051c17c502f9fae43e41c84c0ba05e302a09ec13d08693c2e2fd811f1e15269e08f8121134d44b60f581e711b544ae3538a5c9847015c8518c2300ed19ee325867b0c311c263848b98a2531a8425784eaa24f13ec0e48490a24b119c585414182821052891c493091a05dc7ad4ff59f563fd2890c5f9086d447e2608492a23b1d947f9904aa237015c86d877ea233041c0a44c4f8062313a87ac11303b941c606c90709e3f3c7c39150718136027c83890f507cd3b6676c8d331a4a0ed469451178062431c02b87989def058477b8618a22b00fc01b8d3ea227051c17b511188da18a2887c031006e328a5ccc543173143ce0e58ef4927f24fc39941b5822643ca0c6c3f513c9058e0c681b3031d057e0b181b502bd44360dd8188a21743e403685af213144260d78346a1cf0eac8735107944a0fd45154a0f925e28b41818a0e96bb0b0c5ae4feb83d23faa882cf2305f1440e4fd8925023a265a880c92f08ca295a87fd0d71bc20f0c68350fd858e3c9a7f7c4031fdd2b9e25b8ba495b72b9c1f78adaa1f705f419a50f980da3cc283ad0dd20ea030a87bc54116ce1c1c2ab50f580d611041c350f3865a0aa2836c46520d943c63c78618a1df003c876c017011143ae1f790de95230c244ee493b9276117449c493f88d211845444733927e2a4422f8a8a8e131c243998f0c9ffb07c47fe50e98136065c06250e79e5e37aa872ca83061e29da871c33104a5437e0f490dea1c304840ae50df88d23ff2783cf07086d43760d780c29ffb1abc7fe8ed0a1b73d5403b50d993ca246c22f89e2a1af0f041e48cfaa1ab376c1e78cfea1a7027406050d1821e0a9a867c03300aa2d9c63acc7500ed433602080c0a197279c2c18a5ea193018c1c250158d4640525d4cc2f17512efe2308bbea0d715ac1d3504587ee4112109c52d04252d9615a8b6496531a7c8354a1188ba2842051c355014525fe4bf8b289dc707bc771504f81ee413a7f7c45d1fdd2d2601b8b489ec300ec7b04c918a6e324284bc2cd212d3fb60b58feca16b096c85a50c780622dea7dec1f51f7943160f18fd0a18703647a54ac189be2b0285fc53f0a82385285ec341068e05c419a50b58122158412250b389060e9a81bc499206d42c6031838b0e6d41063079040a15b130c81a509f83ea13da84ec06b07050ea62b583a8a13315141c2509180ce0772845c1f301aa0772114c541045141f62eb82a8a0e3138c06c81dc9feb07a40ae47e1840e0d9c2a685b08fbf1f7c3f085269dbf11747fa4da3880612946d14b299dbe262476f845b165141a62d385269dc7032c2008ee315251eb635787aca09b174c2f6503d814e12241d3501d813a094a80dc4df20794056253862d2096417c3d181b320393ed60f18fb4a00b0c1418189889f0f078c05780cd1f0e3ed27fac6a720c93fbe35381eb202a41c215ec2bd054d3f3629d82d10435)) (q (ReplayFast.packedGroup 6 0x6a412044458d66171203ec44500d60e1a03dc60308a1000603e800100f5478e35c847109e94786285850f228e050420a80190709477e2a4869aa3bb404456051bf840e09e28dcc067070520e60f686c88dbb00ec10a86dd024920de41b8839005146de28585150b1946c61c0838700ce3bb2629c6a318a641828d5c68f0d0a1712882c14720823bec49f91049fbf1ae477a43598d5a3f7c1ac4aef95de083a8b0ca5314b612ac4cf511f896246c2508c499142114c629a8530a22718e488f4f9b8c123e6a87cc0310e592d262998b48a0c71ae48b044c58c721312807c60f222524fe2a690f886c70d5480740d581aa3a548778363127e3cb48c983989e5b16bc2d1827e931f1dd48c8493f8d1224fc8398e950b8246aa49fce950bce1a244c7847a92770f241d78d288e671ccc49f893a9d2b035416585e700fe1a4c8e591b70eea1e5c8ac82f3053617ac8318f8104fd0e6679683991d2946de33680d501ee0b2c8c8d1c522f345e41e083c91a4945e669583cf1cb1442e12d8e2a9b7309746dc50cf875e395a4c7c1f7131d418e34987750f2e4564179829b1ad93c2e6958e2b04ae373a784c3cd077e34aa76cc1ab22fd38ee0088019011137966f282591c7539061e08d149b7f36fc7208d5304ae37c2758c97f1325345668a825d04b636ea68acd1504b233ea723cdf91c8e356a74aceb107620f0c74a4eb19a7e0eac6a44e4394760fec51c484390863bea68dc0130036022264dc063213129d66a68eb1076e3a62523c1611f560d5a50dc54507ba432250cc061239926761d98d44831b06344f3498f8ce213ea49bca4707f63c221b1c0f701ab03541b18c9b234a0b2c84086930bce17042d285a10b3e0ab4073898f126e0bdc3ba82d10fae382473f8dd11192332249bc6930bce081c88585471f26410419c8f9b22c62abc8bc8527057e3bfc49b89939a36390a4c7c39301ab0d8c64d85c10b4a168c2cf86930596179c4c781f72106130407e91a5074203548e682f70eea3b624c7d1b9067a326c34983630596179c8d284550b4a168c2cb90cf03ee420c27e84c101fa0ce424b80c901aa473417b898f0eea264c5038a2f124628545138f0b1451264e50d834903c60d5c39486f10e3e062c50c84db038e02d453a9062931f26744d1898f132a26644c891911325433e2f38693219e46dc8df4e419b7e39028edc9b707e226f2520c1f70d95286e0b48167143528665218a190f4e29022a3c5470465476622b89809f4b1aac7d285bca38f288c51e8305141144365118a3d061e2492867c36b06ce471c48b502f88b629327eecf7114b136fe6df82591fb936fe67f825b1b7d38c629780570f31326e1688c9a9b83047c8864cab93ba246c18789e89937476c817836301ce1a4c64d827f1c620ce406b80fd03ee07cc6e082ad219e32ac64c50cf93ba279448d898d1f1e276a655ccab23b20f2467c4e0d999a383473090cf1d09476e336902f0d26326c1b18dc1238b34cc73b83c31cc138c6137827e9a1334246ea4dc18bce4712684cd3304ae38c2655c25d1a1132666558c989a37346c6e0825b1a0147668ec825b04ba36fa8eccd0919fd291e52383ef14ad32ae12d825d195506360c689e087330e641e483c11a69390e7218d5704ae37d28d5c5e704fe16bc2bb8597235540be2f3902ea3af28cc51c83f5147546ae3eb91aaa3ab035c07e51c5a34a47123c4c7891f7d473e52e8a2d061e24ba8d6c9dd1ffa27923c4c78923593e5e7cb8b78a36312644ce4c7580aa31d2817c36319364694349831d056e0be234bc36707210d8e8d891cf01e603e434986990d2e16942d185a1072640bc1c883670bce46fc00d820b233213f422081dd05f205943ba87cf1016204c3ff8805103e07a41a48ed109b603441b151d3809243a266cccd907560f0466e45318a6214b46fc51d18a5e14cc29a8ea8a39f17ac2f1833d22a22c1c6b6827ea39b151c79851cb8a8e09cc79851c98a822f726fdce0d04b237ea8e3c45308e9471617b87748e5f004439751c394660fbc51c51c194760fc451951bf8bd646fa787c6990d1e1a5c3498f931e1d46fe2f18f80a36f207c4138463103e202c7c587eaa363179c8db833d236146f64f28f7113b946ee52b8f71145946e62f3847aa36f03e4344866f09f546d618e82b7225d4646354834f232146ce2d38f25232946ae51e8a23147628cc51c86a903e246aa8d8c7d7144628e47c58996993709cc13f4c999936096464c4d09919209646844e4784ae391a5cacca3172a32da8d7c0550f31346e12c8d1a91930154464427584ea462a464c5330f3300c43cc82148bbb17744644e27997209646564dcd9c4e09646e651a780ae015470a5181860a1eb2488cb0b08ce25ba379c6f3122145a60b38bfaa1cb1ab42c091a70b7941b669983b11cdd4016742825d1ba52b261839168936b1aac5644911922226d27d7c11108212c1e009802101892b261fd85811f5d25b65649005160d24de872893690cf07a40f189128fa71f4c43347d7a0da46044b647d38fa60c3c3eb51ad8d5a16f28d5c3f51f5d46a63558fae830f077c0c34b3383e21abc2778f1d1665469e3c48fbea00b1aa430985fb200a2f428d2c1cb03ae03f28d1ca7f08d224da48bc367071d1bce48881e903c6245a327c6f30c9d24660f481e31231063e22a818e90cf) (ReplayFast.packedGroup 6 0x25bc3c98ad69187232c46188f10f27047c900464f83f60764235846d0c9e130427d8fb1039204d421c91f316160ffc47f464f83b211ac23687930c9d220e1df83c518951e4e25c8b0e8c9f07640fd8fbd0f2611ac23684d30c9e0fac21f84391106254629b85ed23d62d0c5a0842312a1220e2f78883137f134c34d848711f3483c61f464f8cfe06fc0dc8679137e25c4587811f0b462c2c90a864e91072d0c5a0842305a62cea3c9c46d1dda19042d18371233907ee0ec84d70f263bb41f385a306ea48c42368b0108da115426b8aff03f625aa3c9c1d909ae13545ef81d908aa135c26a879308720fac2d18afd15fe11b44b58b0103f707ec47c479396e230140ec845509ae2e445fb8883160225ac284879307ba07ec47c85c515fd07ee0fd830d05862aca47cc4d716021a0433f81b9038619e43c28619023e1e344dd877d03ea3eb427d8b03092e4854324479389ae07644b58b911602115434081b9038619e41f58a710b4e168c9178ac703960c1c30c87930dca058479288f900e203f2602c5ab06fa0faa5fbc1d908f62e4626b84d508da294a5b8c1d90d0219fc26b81b9038619e426a8bdf16e125462e885d30b8e135c26c835304062d0c59e8b3b020a10245c88745167e1c544a88c2097bf11ac5294b718ba6115457e846d12d62c040fd861921e21e34559877d0bc62c0c361c4b90c9907ee17d83071dfa2b1a0ecc4d709aa07ec0ec86930d86174491f844f06ea072c77a8afc8d871a4c8a2814106ea0f745b8924520d107660fd84d709a6135477683eb03b20dd41be86c30aee171457e907311f12dc626b88828d870da430385370ace2dc2303cc4b191a10a420d8bb71ed63212284c3690a6e48920fdc4d309aa408477683eb06d20e6c1ba837d224a07ec83f81d90a4e221c27a848322ca2f320ecd1eb0ba207620fdd0211dda0fac1ba9125078207ea0ecc5cd03b2113a0fdceed07d60df41b484d3168247ac3038f6f040e07ec102820b17ee2f7c5e18c050ac214cc2848c370886122c34d450989ae13641b285cb020a102436185090a823112892c4d50a6e171483f920d187631142dc8b0509ea120c4b791652249483629b83c120ff312c646841b084a32142418c94a04313542d1907f204214dc922848307ba13d41c68b05242a4834625521587824852810d07f0ba21a4c8a285a70b56408429352458a6e46766148c6998d20eac625507f8d2641fc91f50218b461a4c81084f520e63ddc77a84c1233a072c8ad845107ba0e62810c4d52042221a303c63d0d363bb4303839b0a4d30a61d783c1185131b6344868718d9146e28b851b06fa47b2921c1770051451e2058607228d47b683483e507d60e6c0eb91ed0a4d41fe34783dd20fe113a920c1d307be125291fc44d0896075c34983eaa47b07cc36551659fbe180c8b24b7196e2149a91dc4d909ae2b7c7bb89c924761bac39190c4a477135c26c897d037e06e47e2523981622fea47ccaff07fe23e291bc4d509ae294a8cfc3e507ce1a4c7f3c1d708a53f2683488b307fe1f22247c63909291236246848f0d1e3f227f0c17d1fcd2e165c286418d6a19025c2c4d915f51906260919f222518f631e86410a4d2bd62d18eec91ef135c26c84770d7213ec7d881f515ea23dc4dc839d016212ec5c28fe1175d2c4e26c84d509b62c4c2388aeaa46b03641f5523389ae136457a523189ae135457e522f8d260f74229522d80260094096522b8872120c859851d081d48a6135893ea44f0f0461d52258ace149a911c5c10d3548862c8921f8d6a41ca5ddc045177541d635d908120e948762d1921b8d6e171290cc0190259485e235909ea42b16e46225213801e020a8fdc04723f5484604f80c0a41f0f0464a520d877e3252905c6710b2148261ba846b0719481e04c809f1dd90dbe26d84d906dd48160228088a4071afc8515201861e1e128ffc6bb09e947f635d8f44a3f706a47d951f98b960a4a8fbc02d00ed3dce2d18f731f7147d61a986050d352db60548b6ca3df01b48f751f38d76168c27d81cd07d547c60098021018147be2a68384a3db182c228495b8bb2175434d432992b60ca28f5c5cf0b9a1a6a8f4c53b0be5479631d8334a243049c09480de9f4303447d04f298c0217fc2934edf8cfa192a76dc569203933d63018c6d86ea3ca40eb83ea987317e43548bd0982f04ec23091208b633eac8cd437b8c7218d4346846f0bca05041bd85b0881b1aac2064bcb8d4e0c2c5e58ede8f3b0dd482c440d83de1004277407d81b21e74861807d00c610342d18eed0d6617142c38edb0e6e07cc33881b096e300841d3479d81ee01f620680d90b463bb486184e30d6607cc07e80bb00fa33d427185a30f3a02b48f2407d8d2a15245b88edb1e4a077403e8ac096e31acc2b385c4881b168c359840d0b891e76359879d0d3618e4792440da1860ddc1ba902306ce168c06c8eed09c61acc0f985870b12103407b91e90a4e16c48f5869b06a6177c18e8775182e2dc41e18c14881b10345c0c4550725103635985a303e616242c390c306ee0dd4811836701b23bb427191e90a4e16c45c080fd017202ec5c98029081a2b025c0c1f301ee0e2c8f5869b187231b41e18b80a3d73b6c34a85d50c1207745608149003e0e9a8f4c5a321860364776858706ea00841d38ac10a4a479e0128f5aa3cb)))) (q (q (ReplayFast.packedGroup 6 0x19262be907e888717442f787d7025231f461d84231755076631084f103b1076e7f383ea83b30dd423d41778a6e162a058c4d709b205dc05881d908863eb432489c909823ec44d988cf122a0ffc18789cb0b46076c38a464982ee02c40ec84430c921d1434787a509f6072443b903f092217447ad80250fea41a243bc68109ae06e40e1867909b21e4c8ae897c8f4b19bc2214745888619bc3a2817701620764221861309a613d427d81c9039a073c77683eb23d611dc1b483770fea1e4c31c839b0922479c293479389ae136456f830f12f91d1622181d90e2a14dc3a284c111051d1622185eb016205dc34084d70372070c33c84d9157243c44be4715888607640bb84d709a6136438a8adf10f221dc26086410f260e6c27d85cd0a4e07342a483ea8e2b1a04058867902ee076422186490c321e5439581b906b5192626b84d908aa119c27a84c112f9110e058861302ee134c26c85ef088617b42e785cd0c921c5434d835315ca2b3418288c68e2b1364324817703b2135c5928fbd139e110c05886130bde168c8ad8985023e0b4c3d246498162184c22185ed0b9a17442e785c7209a17bc15681d902ee1a0433f84d70cf213644558fbd116612e447785a322b6272c2be83ff0c92321460888cf0f420414839878f0812115448a86190e8a0c1c38a91f891df3ef434084d30cf2136434d8f1306a6073c4d889b3135e3bd489f830508aa1e843c79152916702c430984430bda17342e885cf0b8e41342f782ad09ae134c26c88b30d36080c5a18b3d020a10243a2871505260b64463c2cb167d2316182916c9167168c221915b0162184c2f685d102ee19fc0df81b90cf2230c0fd48ab82ee135c26c8a4a888707640bb84d709b2143429b8f4508863ef45928b210afa49146258f2506f9110e0bb84d91336076445587f50a6e3d140bb84d309b222cc5968985248a2b2c90a811f073a120c83f844311fe1e9427980d9229d07ee33f81bf037219e426c89810afa07ec89d48b38cfe06fc0dc867909b2230c49448ab82ee19fc26b81bf037219e426c8b25118625f23fac53711051e965db83c1173d1b0e36187a50f931cac36441fb990a108c62540b1816207660bb84d909aa2932058c1770cfe135c0df81b90cf213640ec81fb1dea13d47bb9073039a073c24b86170f9248ec4be8adf1392240459285e7157202c408ec30902391f2624b81770cfe06fc33c84d9098222ac3e48915118a40e484247c982ee19fc0df81b90cf2136446187f51366233c1ff8c53139626b42d18f4b0bc21f22455c4d309b222ac48383ff165a168c7a591eb0f933bb41bb85090b89185e5918983139a13044618b2e83f7135c26c84711646260c7de89cd0976047c0fd84c109f62ebc0e49011026907ee26c89cd130619e45979137151507660bb81d91f7a185c0fd47938c72130434d864f839e13ea30bc67f037e06e433c84d9137225a408f88c3170a2bec26088f683f73ef433f81bf037219e426c84f5098226e44b488c315f50766919817783b205dc91b41db8a6e17120bbc177039a3bd423581d909ae28da0ecc17703b6073426981d923d607ec77a8fbd08d611b427d84c1179a17b4294853b0b8a49142f782ad01ba03641ef848312de110e47f8c4b017e0df61e18b8c83f705dc0ed84d303b247ac26a81fb06fa0f941b484430876185c443912523d9185e0bb81d903f6110c21d837d0719114e1ad8be90c2d110e0ec817703f60df4301860f0d1a076c26991eb01b2074c91f849108aa2f3422186810372070c33c84d50b8a0e44484807108a60ffc47788f1118d114e56788f1130d110e26a85c507c723ec1ff8b0486fb1a34221924083f7076c0eb84d30d3607ec1b3837d07be0dd426a8887248a18f20fdc45309160f920ecc17701b2075c34983e307c21144229836b0ba207ec23681d8891b0e4423d41fb8d2605dc0eb83e308a617441b583e101b2074c0ec9113248a17b20ecc5a309aa49147e441778c9e07ec60281d9091a11bc0bb83e712a20faa246c7930c9e07ec0ec87c908f505de45981fb0f2618e40ec8367087210fc1bf89bf07ba30a424a848d02f605dc33588ff005126fe31c84d31dda26fc34d866b03aa1242459c64f09aa221a3e4cc0509aa0dd41f38f4b07d62a3c2898525116617c41ff8e950f912a3e547922f0ba2120c2848882951f18e40e8843d0cde12423c9c64f03f607643c9846f06ea0f9c7a583eb06e223e41ce836909aa220c241922f0b2a2a3c47f48f98a2614942f64883910623e2478c3071ded1e4e32781fb180a0764478839b0f26186c4a889bf137b14dc2c94951873a0e6c1b484d50b46221c3638b05110648544de47938c9e11ec0ec464f83f6076422a84d31f7a11ac236864f0f2623c455983eb087210fc4a889bf910626fc565cb4107822d12559c39d06d217bc15685a307ba0dc44418ab30bda14a4289853b12de26f664a8483245e23fc2ca496f8cf20f0490a8c25188a2f0c4de896f161a0dbc89b8b6b0e692ace1ee85a306d21a040dc81c30cf214942e88a71245e165447f9215137a25bc565811f060e1e1247fcc851896108c1e18bb7008e2e32478ceed185249142d1915b18d1232e1618efc918712f481c8fc48f27193c0fd81d908d63ef422a86810372070c33c84c109f63ec40e48135087247cc46183ff137a) (q (ReplayFast.packedGroup 6 0xa2c16389ec8c9b0d4c1aa89ee8c7b080c1a98355182a088460182d913dd18661a88f51214e309c1de8b728c2f15042ab460796e647ec120458b8f560f0c1df8d588a37041c81544f189e236a475284231d9513c66d28429083a3a8a269c20101221af2229cc4108a6137c2718f3d182511fe00b921288a731045c38c2f18fe108c3c34231808e08c21acc6a30afe3b7c1ac44438d460c2c3b287250cf61c8a1f1c6a118150e6e29790c720022a6a1bec40d1e3a466a0edc499206e407c3d341d9819640320e1c6750ce6100c21a847f0ea21d220dfc3550b5a1a6a09ac1e51e6502c626d81350162135c5214135837e04d43368882826b06fc09a81db110614dc1b885ed0d76173c2e89126826b04d40ed80b108da2c4a0dfc13503b602c433f84db037e06e433c84d9098613040ec81c308da2baa0e1c1db09b602c4261899903b604d426184c107c6136c34080b108aa0df482681c312f625e44ae916d118a0bec77e89528387076c2608679038606e40df84db0cfe1a0405888c3163a2b74187839a87c7136433c81b9037e136c33f80b107c5076623583e2826b076c058867f09b6135c0df81b90cf2136409a8b1115da110c2698b1b08a63f7c27e8371233a02c41d08f3d0ace0762269c0b10cd6467479e81d888a725dc0fa88c31389110e26d80b109ae076c56c867f037219e427a89770d721aec35a8b19162e114c58d4135826a0df629b850d0162491479781d8826b076c27b80b109b6136409a851706fa072c22189c31eea26da221c1db09a602c433f84db037e06e433c84431eea2bcc46189668887076c26980b10cfe136c0df81b90cf21364278413583b613dc26980b10cfe136c0df81b90cf2136409a844307c513de261909e888717342e885cf0a3a076c26980b122ca113c8a381d1039613f424a8f2f06e2076209ac1db09a602c433f84db037e06e433c837d03ea04d444e87f111861f6a09ac4d90cf206e40df84db0cfe02c40ed813506d6134c31e84430a4d134e35a84c109e9110e26c8679037206fc26d867f0162076c09a837d039e134c2f686b909ea120c221919d0ac61a6c30184f1962a230c4ba444383b61ae40fa81f7039e02c426d84d309b2270c466860307fe1a6c2cf89c6826b0df40fa81c9026a17b48b283e3962a25d446189c2826b130409a437d9dea13dc7ef86630bd907660ec837d189505ee0bd92428737047c233878483b702c426d84d5148907661e483c116e902c60ec924503b214dc1cd81db09e202c42c58c6d09aa2b5435b84430372220c2418efb0fae25b21cdc1db03b214dc058858b18da13c422184d5160a185c92281d983b602c4343858b228a31b4278844303b21a2426a851b0c0e221c293839b1dda03641f1460781620764303458b8b16136427884d51146229422181d901621a243038b2707fe240c57b80d91fb1181e35b86b30bd9162e27884d909aa02c429b844303b6220c3318b2b248a181c83f41db81621884278844303b21a24343858b0d6617b429b924503b6220a303c5831511162e058862109e2110c0ec86890d0e162c33185ed248a076e241847b08ea0dd40ed458b888602c481d88830a6e198485c44f1888602c435d86b50b1613c481d839b02ee220a229c30f08a631945e2458b8b16110c05886b50d761ae40ec84d90bda0dc492288830986181c5968617a42a41fa303c3711106120c33f81bf037219e426c907f0afa0f044e58c371876107489d458b83b202c435a86b9088617b435d8c6d06e21b1c9224443816248dc35a858b05f6110c30984d70bde1e4c465864c8b17135c26a8a5309b2135c52580b10d76135c2c58aff08d631b22c5c4430d02135c33c858b08aa11ac30c87950e562b4c0dc867906b5162e058844303b2135c6368ad30b1614dc30384538d0206e433c85b908a5162e05886b50886184c0ec85ec888702c42c580b108861a2426b84d51662188467a8afc8b17135c35c8a548887135c26c84d5163e1ae459141fb83ee13da0ecc0b109ae07640fd86b914aa07ec22180b10ba6076435c84550c2e135c2c582fb1dfa1936326830f060a255a326c961060e2af22c5c0b103f61ae422181d908aa185c34386890ba2076c1ba84d70b162b4a30bc68109ae06e433c84d915be2c8c3c98bd0888702c40fd86b903b2110c30b46498c9a3fcc5e2461789b2135c5918adf12fa1e4c233858b8d0206e433c8bd0888702c40fd86b50d761ae40ec85d10d121a1c0ed8375089e3bec0e584f7092e1a0433f84d70cf22c0457f8b03158e25ac18384670c32322c3c685b911cd07ee0ec85d101621a2434384d709b2135458f81db06ea2bf20ecc0b103b2147444186610b8605da0ecc0b10cc619fc0dc867909b213540ec81fb08862caa0fdc0b109e207ea221c6c315c107ee0ec80b10cc6125c287851d0d1206fc33c84d90d76130c2c581fb07ca0fac06c84430c922b8c4e592391209110e48383ff165907ee05886630d761ae40ec85d10d121a149208eed0a3a143c2c584c30cfe135c0df81b90cf2136430b907f0a3a143c2c585d103f6119c91341fb89b226140fd891483b302c433185d10a4a148c28786890d0a1a1c0ed837524823bb41ce81d9089e165422186b90d7642e4363d07f078248544888c3a8887198c29285230a3a145c26a84d108861adc3638b051612) (ReplayFast.packedGroup 6 0x22a444089a9a0c625024c2c5230a22147c28c89849083148c288851f0a3221023f3c45b0fcd266622b845b0fc9261623287de889b11548a2868706ce0dac879844c930702bc5fd413385a604ca3cbc2fb12f61e5a4c0c543003a00541b38c4292fb0b4c1a3497b8c0a0bca4bcc1030db9102626c84d7081125a600a8968906f008c013801d002a20dc4bbc3670719245e0748aa88267009c00a81328a87245c408422b8a8608aa45dc497096e127445d497586ce0da48ca448f86d20dac247496f86ce0da447f496d87ea3e924b5c4c1122925a601180c092c30b9c11b495d8b1e0e623eac7e31fc21f524abc36706d604e409d895390ca29c4452495186d20e624a1c7bf14e21f124a0cf69122d24e6258849911771ecc48087c6916f24e445b86ab117524e635286a7116924561b4836b171124462cc91a8921311bc483c60322892416301846d2289240e2d7836706d2038c1f6490182e640fa458c4b9094222c247fc5a307c923de14b82208f0b435c86a4667a23e4582245c69b09161e1232dc6670cb61a6a478cd7f1cbe108c73c413582ce12d405a813491df15243018aa091cf168c64d48cf83ee3f7a466c30905fe281a463c5630aca1a6a462c30d13f1210e307884287c712bc1f148c38d6218a2459c91b13ca27744c689e913d611a457348ab87820ebc6ec48a388fa045c77d4887876a39a2441c6b91eed21e62328b2690ef174420a48318d261a24314439f81ba0e7a298d1d10a6237842958dde905f177c2f285268feb1744168866f23d104ce0d681328fe3152430183888fb70f2468546798cf2356c33c87db1aa11e9e1e087a68fb719e41e08d3c8f4f0ebc74947a58c0a0be23cac603089d1e4e1f98a448f1b036406983a4873f0e7c7764787a0c6020a3c0c5a323311dae06c8af48def1ae4236907288fb183c89744078c860cd21b2c5410f01080623e8f948017015c29f8365005a14ac10080910ac21dac37b87310016101c85144878ade121c1d34251815215cc128478592b61052155c2ab0e051d562e8848308291d4e8aa8efc8e93143428e85f289c31384803473d816a2fea0dbc3970c6605ac7f684810ea606dc39e83d88e8b09c4798444988920e222d5c1f7013e0fa434486990b5641c4839438f86ea0e3a078c26b16de0422075c0eb036e03c238ac6a302d212ac5fd44ed89360e5c240c4ed203e1202363c69f2031145e28585170be5028612680a1231116fe3028628881b166c355840d080216fa361c485081d1a466c084231cc11a062ee8a708cff0f1c1e28d3e8cf704148fc4505820a14148fc46798cf20f0c1e78ec88cf33aa41e48e9c8c9b159c1d3463d83d230e230cd11903b9181e1e183b718b5124e29085130b2511462288d251a560eac694445188a239641d88e5688a30f0c55142998782162a0a0c4f703ea3bd4343814105321a2c8408fdf1f5a1374228814701ee164418e898e88a34514227845100c6124c08a918502d9112e1e183cf1be10a668408fad0b220a642258ec51d4a0f0c07b8d56889703dc16acf3f07920f0469c429983ea42047ef8fad0c3213740fa84f71dea1a2c31e82990c0e193406c8faf16da3f7c1b3807f02823eb4225820712ca05b40ee80f705ca464433c867b1d463aa430a84f1151a17bc16a81fe8cf70f0c20d8d548cf33b0420d8e9e889713dc3038b6d03ea3bd4344908101ea112a326c9a90a2a0e8231ec38d0531186630c8941152a160c59c461988b2119c4c285831271181e07b8398892703d40ee429981ee05040fa8ef50d1213dc14c8b6d092643b41d14493a10203641f58bb1089709e413f4299a1023eb42c88398851f08248df414183ea3bd4344908109ee3eb4006800f002202ec040829901ae16440a0828f20b20e8c1cc414183ea3bd434384f70926112c2e88140892707d477a86890d0e13dc7ef8fad09263bbc8f090c90b0b145c2f64493874e2db428e8279082a11f677d89648533420413f428f87060e1c1f48515074d0a2e820893f201d08961a9813f21ea088630282f4841f0a6417841ff9a2a38e46f082571a7d073e0e387290ede073c5618fbf0b09073e351869d0625024e1108bc10c32073c107847d012600dc1128b9d0eaa080c1a982b3092607fc534422584422f0423e80370126073c107861904060d441a990431806124c0ff8a69055e425c60a41ff83fe0a3c1458225105e2bba249c35306aa298c1458a6488fb073c107822106a22dcc8578240839f18641108bc10d221a2c0e781d506a60d5431e8b73048206a4853864d17ea096411e8c491356181c23e8c3d092613ec54e849f153d083e1a989d9041e300c10182d905963052107cb5906a60ab44ec835306a242ec61a836504422f041018a99006e024c08181ff06aa083c37d86bd044a275230cc2211782080c0ff835106a60d5430c8679173a090401d80930c7a299c41882250cf60ab410786fb0d7a04040818c03217630d233dc2210cf2090431e8b9d17820d4453582b30ea919e630c835113b6193610183510c7a2dcc54c81a918060cfc16c82c9182918f61108bc1015a09744a18ff9189118661a98351140908861108c030406193460a82d90c7a0d441a98a0513b208f45fa8ff90c323122326c2c706aa09f479382191e6918f631e864d16aa300a326c35106aa27c4326863d06aa))) (q (q (ReplayFast.packedGroup 6 0x4cc40141bb92062052011c80d061207a41818023120606ec0668814837720341818807101a0c0c0f483090046240c0dd8339102a20b43db86a304f60d9c1b58a7110320da47f0881d067220b441288110b3218b40e081bd001611348318821093a0fd4240840307ae0f6c21941bb901a0c24401402386d20bec1b381bb0046099c19c88450f7a03448ca88548047032400580230a3e0d9c1b480cb019a211442588f7052e0fb2133c1bb05f609d40dd80c905f6002c011851f06ce0da413383bd0f761ef447b829706b60fb60e883ed0d1e3f521dec00b12ea0d6c428906310910d6e35181bd06d60da47f080d1112a26c4251840306b63e1213ac00b0046214c42d87cd01a223dc14b889f03a209d44bd426784ce0ef213ac9070d1e09d419a43bd889a22ec7b84267837a0dac1b48fe1089a099c427884d093a3e443ad874f1f51099e068836b06d23f842268975112a12747b841bb86ce0da442380cb01a21efc8ca88608313181417b41858d8a1ba40c241358d4213aa099cf9310120a5c3cb40bf880610d40dd8f848017148c28885ed04ce04cc4b7800b06d20dac05f840d026a3f8419d84ca826b21c41f7886a817f04d40998267004600541b4894f03123eb484180bf1a8e0eac69d418982660da44a7813504ce25bc00583bd07de21ac0c483ab09de34ea0c4c267026625bc1de83ef001621ac09a8027002a06221dec26712de245409a800b004e005443885190313062419d812c82670ef41b4836b1d1a3abc211841f1b2204cc75943bd8a4614442f683bd081b103424684c722a112362918bcd12a110361339083026a008c00a8369206a02fc3368a96826b002c24b84a1097604d448a886f06761fda1dec3bd092e13b448a8134877b002c1b4836b077a3f84438840d06d60da47f0800b15821fbc0f2848f02ca20a4353844d09d21d74375836b06d23f843f78833016a062a1dec267001625bc1de87dd072e1f521dec82904ce25bc28c86a7089a13a43af878f091a0ef41cb8fef13610ef6414836706d6218c53888a1077a203228cc8ad072e225a246c829060e113435384e910ba1d7a133c267001621cc29185110be20ce42f6426784ce144428f836912b9099e0118015018a099c206896901ee150c1b384c70919099e291851104ce17b209ac4bb097204d43fc42678a22147c2c7826706d21e7c277c33b22a1099e48a800b10de128413384ef06d20dac75c8ea1076a3b32277c00b122a21bc250840310da13bc2c0883289df0da475d836706d20dac1cb919f10d513b625684a1115913560b484a90e79103629185110bd9002e2918511001617b2194c1b306510ef6353830f126904d624b89011161002e1de800b12d620a422688210d4e04d43fe43bd80160dac56087ec836f07a48cd418986d20dac7488eb908463652005c1b700161ad41b383691f5a0ef427d8fb1039a0f9c0c487f30f6612841cb83f31d65062640684a91052113429185110a3e14640c4840d0fbe176c3ee440d8d520c3c6e043bd877a002a1adc7c90ead062640681e310521aa40b5836706d629c43e9835b0e521bc438f81891fda047c3ee43bd9f5a0da48a88671073106de0058023002a0da47d681b7018a0e620dbc1b704cf144428f858e836f002c414883f06d23eb43fb816722a212ec1cc8671101a420c35489830f8d002e414800b036e22b4353844d095a099c3e383fd03de13bc3b3880d0e5620e2133c3672186225440683ef1f6d06de00581b7101a12642268f910eb61d3c7f6896f105211345088266836f002c40688290d5212844b788971fda06dc3ab859d0e56214441c8984827b100c09e426793620c145d2400b936a20a41b3836906d613b444c800b116a22bc508919f114d002e2768899120622dc1a588290016135c319826712a621443f387cb0d061dc425080cb07fe1b643c187510b7a3f6c1de80ed03ce1f92133c63309ae240c45b834b105211341b3836909360fec274876304ce26643b742678bf217ec42685f51285002e1a58829089a0d9c1b4836b115a213c4d787c7095a13541fd84e9019610342cd81ef1dc61d6c3b08fa51e6e1db436c83bd079e099c31880ef1d0e002c74744ed901a22dc22684ed036e22b445787c7095a0fbc27481f1208a1d847d286d9138d26be1b3836b0bf217ec4d749b5901a25d444c88b7089a13b40db88ad115e07c44da883e836f272424d83ef036d27261a5882912a643aa276c67d0b3222d445781f107de05ac27648999052225c44c889514220fec24c89b1230220324e3c3bd202d27167758a9a93870d9c1b4836b1b2636641ea8d8c937f15fc7fb45db86d20dac2ed491187ea2442445c7c107ee100443f896f1115241e1b38369120d26e63d889750fb922361b4836b0eda4224316888c93671a8441c8f1d22e1254e1b3836b0bf217ec4a947d586d20dac3ea49b186ce0dac4308a711121250e1b3836b128521361b3836b108e29c442649af914229c443149ad883a3a8220cc4191b0926ae1b3836907ea465443f49998b2e0f92483c0d907d922a61a4880c911b22b47f088708fcf16642cd889712062142226c44d133211343f3845b0fb11f9e22c87e708aa26a2226c8a908aa241c22689ab12ee2224234888c93570d9c1c687d8930b09ec3e548a9930a229422a85230a22147c28c87df08ce) (ReplayFast.packedGroup 6 0x3fa2361c00b20d11abe00590768d2f002c837468380163c62329c00b1ad9194600590328c63002c7c0462d80161cea2fec00b1dc1165600585948053002c01445278016149a2fdcff303b500960128013026116f623085bc8beb082c103831712f5176e34390728bb3380412b8d108b7b07a452345b19bf636ba2d4c60308de2eb22cec20b040e1e920b0c17502c1153e18b88f68a870b4c7ce44498a921122291c5d90d8514862978f60841f04fc107439f8b4e0e7a28fc0b1174d14660588c308a2302c45ad44ef816231da276c0b118e113a60588be489b702c460c44cb81622f22263c0b116f912760588c7a893302c462e448f816231aa246c0b118a111360588c6e81bf002c131802301bd0c06180885c886b02d489844338b4a3c3a218d1b3246904760f4811c881b17445d4440381b23bb21fbc20b040e04e409d880508fa205a1f6c3fd07d90f6e0588c08865318bc351908706523fda1ecc02304c609f21ebc46517490ef60f18ff686d311f423a42b19ace0ac46e540238ffe008c1eb8369077a0fdc3da436986d209ec40983f510450f5e01187ff07ae1ed413d80d7051e1fec40588230b2e07c487243d790161ffc01183bd019a1abc7f887fa877b0da440940238046207a1b5d1e5067d0d9e6e48dcf0562359216dc4af1f6d09d60f8896c8193035419f40238ffe0da4103820900460dac2d282790192074c3da852100420e941de827523e2081410482db106a02cc6a2839710f6444c1b342db8a4200841d281ed0ff602cc80580ed10561b5c36c91130e721c9c40d8397107219dc1ec42758416081c10487c3107621d40f680b304ea0d2480586d70db2227438d872722264794449886909ae05ac3198839201a0c9c354835705b6226c17d897b10bd0ef640983f30f690df635c84fa86d7008c1b485210a26163c8f88021074a0e62011c52106d200841d2851304f6035c147858f0d1e0dac5838fcf1f5a148401083a51046204c40d80231d6d0dae290851312b90da607185af051d0d9e2498dbe869b07c43c4429d8c5e3fda141c69f0afe192a140c5a904f1076e32986730ca1058614e8334827b14d48d740d184d609fa042c61b0c421a6a013c5410a5e1562011c8230afa20aa00ac6010a9d002e40880230016113440680d103e20df400a87b912ea009c41e400b802a20dc00584711081005600a84030109005600a8161101902164068085002a07ac0688023089a10cc768816106fa0fd439281db1e2a123200ac085130200540688023001620442388859081a0a0418b880d10ca07a42d8813c850310344c0800b102211c40ed88a509b203443f3801510b222a404285b300461134288851f06ce0dac2f3858d11721a7c2bf8e7b1cce39842188423111a1b840af40859302002c04287e508e21f62042c0d1010a26e41fa84331019021607381ef010a20320b0c0d1069a10ca042c0d1004611345d2837d0779009e1fa8432803b374473f82591c59005600a801d0fca113401181611ffa203200ac08502c20ab4013801502621272042c01d02c20344011844d0a8601c43e8880d0d5a0f6c7f5401d8016007423889a8803b007400a8027055a04c40b0849d0fb10076005801d002a150c467808482c3002c00e801502c2150c14088cf12820212140c28102c225da140c0d1069a22220b0c0d100160a0c0b0847107fe1f020b0c3d7050603442d9836902c2225c481828087af0a0c068834d0802076c1de843486d303443d884010fc90a0e06883d705060fd40b087e485070f5c1b38369232a21fc44b81db086a125c24c82831129058615680230016009c00a8367026204840b083d50c4a35da1ebc36706d24654156800b004e0054482847111021f6443f8131091e04841eb8884893b0484011800b0c4a35ea247c473055a148c288896b0be510d606883f5080226e421a848d912225d43e2443581a21aac011844d03d604ec0908c78869b26ac4454283922a0ab429185110be50586011800b06d218946bc413d8046113480940d1902205842068825100e0a0c1a68023001611341b390c304f6205440084db01a220440ed906310321f44410813b0bfa419c0f586e10dc61d1c362875f027a0594894881d091e20b2219c023089a3ff2206c0710d2e2042201c0710d2d0fb625687ac87af100c4e141619022002c1eb880d062e0d9c1b58a71004611344bb847102c21f948b78ba50fd2125c24c89150fc505861b3816107210f6e011844d1ffa255a0b0c1e90046113403883db0e4a1b8c0af81610276048442b43db80460d5a1ebc3d7050620421ebc02306d2204434b80f708a10ef624b893886b7389c666428386ce3da41c84275816603b20ddc66b0b25008e3e8800b004606ec141835b0a860d9c1b5827514e211ca1adc01d002a0224141c0230016418c40683091042200c2f3905b1059008e7b4802283b7242400540238a862044005847108de008c226880d101220644108f8f03b61fb440e8901092e3dc213ac80d0606201a133cc99172904ce35b8282804720341818807101a0c2440181330046203400582fb11ee04dc19c836b06920da47f0844d103a1edc41686a304ce208477c83370fd9099e00581bba0c62042099c00b101a0c24073813310060ce47b4882d0a8606ec4108471102106ee22689b28267203418483210376)) (q (ReplayFast.packedGroup 6 0xbd415f821b1dd2142c264495d84f61adc35d8785073209441c891a512b611ec4ae47858b6609ec35986b70aae324c3c249099e4e0bec48487748b0b142c2c249a998aa3ce41ae498b9052261612883988aaf262c4c285571a8626661e18e8a8aaf44548e886790a7e155c3bc8705042a0ab42f74985841a36fc4c28e9e931708344c5839904a20f040ff498b84ba08346df8d37130b0944795498387963eda4c0ccd919a525f62fe831c92ef0adc1b44975859a3b524b7c347068a0adc45b496d9b9e0964715496b9982096465a49699976096465749619962096465e4805860620124afccb9199a096c64e495d93262abc442860f127e225a4adc775063a0cc24abcca30762337249dc93b20d9254e6e78d2b04ba39da4a8ca23166628e24a2cd0504b637124a1ca39124a117c51a49419c5a39fc12d8d2c9273264c1458aae926b2abc44291ef08f9247648e8923061624c2198cd090662096c6dc433199f20964689424f849e0cc43e4491597aa242615f9162849f093c126851522f5241e3bf87070455241632e85650b25029605290e292070cac152851d2039232e1a388cb068924060f9819701761f9c42548f7943a18bc52d47d98fb20d1a439c2f30ee918fe19a863f10e51d1e023874691a705446d047d9852e0d1208cc2b705920462305c3510d361f64305485990b20282465c2b70669231e1d58d46917719b429b87f90b1922e647783ea8e7302e439c48b78c8a43ea45ac7f30189216e00b885a9163114c1c448af8fde3d6a456c335068922a619e80c2914f114c1c348a583e606c2451c68d065e0be2450d123081d227e2c386b3113b162432e86090d35226e346832f05e903260648344913302ec425489191220e4244bc2f705f20adc18f489594463ff451c489390621ecc18c48619baa21846c04891872611bc8cc488d8d621fa2445c8bd0606234a444c3031425221622a910691031f7411b487f8d361f74304823685cf0b9c34d487b92ca1e847ca47c1955a1f044b148758a6e1594305c63f0a4d1386270860b0a4d1f563ea846508b62b82439c6430a4d0a8615083350c8a103a438c84f19520554674486f8fde2ea2436c583131521ae4e984af13a121a62a283848c131834304852690cb10fc7ca456f8ade1a6a431c2cb068d21861598e4c90bf1874311869a90bb15a4293485b803e05220afc4670242057a424c7e5033e064c42448598662077242bc65d0cd21a6a313c61f0c4e1a6a42ac0330a5a446a31ac5930c6a149a32dc7f90cb6164a429c39108820e4a428cef10731152e2a58960909f05640a88da8909b026c8a1484b846e05b42fe81dc909305240ee41bb8a6e06ea423c6610fd9211601f852f0efe1ddc3bc86d10e0a2ef409090f8908301542a08944907f1fcc060483d975a20ee29b8726906f05b40ee483581f203cc0ee48339556252c1818aa4905320a44198d4304ae38f2419c25904ba345a417c82f056a0abc6b8482f9af60acc724482d85660ad4725482999fa379c12d8dbc904b370c681825b1bed208e55b8ab107ea2ad2410c17902ea00a240ece5902aa360a40dc6af01f91f8e0f987e281bf037c13c481984d6094240ac06900ca0772408c0fb03b920360c881dc9013038c7a5480790062a042be8a84900716042c18b0c8e9314dc5ff87490b9a173c3da858c9003180c23786288fff183c0a39105114600a4357817903b91dbe3b7815902a6357a3b7ccad02aa3292108c5330421114e229876e8ffb114c818454588a61512328c4530ca11ed622987b4810b114c04247f988a6231a245c4530915196e229865a8c33114c30c40a188a602820dfc453037d146e229851a844b114c11247f788a641f23f9c453231d1fbe229895a8fdb114c8f547e988a647d23f3c4532115175e22985d68fcb114c82b47e388a64172341c4530d050446229811086c7114c1b147df88a63d4a3eec4531ebd18b6229862c8fb3114c78b410788a6041a34dc4530d35077622981dc8fab258c22b895e8fa7330c232902e8fa319b44be47cd88a6064477947cb9dde40b23e4c4530ede0e123e3c5d316b91f162328aba8f873d1c06044e38dfa1b043bf44df8b960a5226ec03117f913260068f3088a7138c22984dd09be1322095c2c102551f0617f8abe8f7f24941848a228abf157c80e47bd801e007c09847bb8a3a143c2c747b98cda1642271c4e30f720eb41d98c3289c7303c27147b998560efc62f47b7801a2d82271c4df09c63cf43db8c4d07a22dda3dbc3cb079a2e3a3d1c4c11f611e8616588ca817f1e8c38f87a10e9602fa3dac5c324451ece2f485e10a4d1ec63d8846308ca24c23d8c92d08ce2962046c1a301191e964e290a28f3f0ff416d4783a18e1bec37e8ee70d822d1c16b87828f2f369c7698d888f0742942ac476f80d642423b1c6ab1f85194632881b08daf05b40d84397819a07b40598ff1072e19de076867720121b5a3adcf71144d1d5e2cc90e48ea71a8c2c1911c8ea324fc77791ee8e8f026c8c3473d8d3e15f4825473b8ea647bc807473583fa2bba2aec1210612116c09d8ff506ad156e22b8b3280f300cc85180570e6a1afc369877300f2119c85044ff8aba13fc2ad45458a8a477a005c00b105d05ee005817a8e73002c79d416d801605b21bdc00b06f51c9e0058f288dc3002c89046c58016) (ReplayFast.packedGroup 6 0x2162102c27b0206429c07b809d040a31cc28a80f3205a016c1c4885301f22162102c10304f631cc853851501e6027481680f9049e016a081c05b04361adc7a285c5047a086c35b85c50b42167c7a28613020609ec02d893f0b66039c1d082051c8e099c27f87770da20ea402a85d91b6d0ea68fb80770062341a1d0d18b002e224484c423d8b42167c35b827b127e03ec03188e7233202041c58801047a144c42182b985960c6211ec6990f661ffc449421b843608f411fc2c7063d08f610d8103051a09ec02d893f238a1dd417b82f3234a0afc793421b9eb20a3413d805b127e086c80782f7234a01ac3c085c50d76245411e838b1d6108f623c8938843709ec4ad877504a224ec4a94103820608f435b85c50b3e1684102c2050a761ecc10d423d928a4694081828d04f6016c49f823f04790a363438b8a847f0bdc17c82b9063d08f618e877522f108a628a83888207245408181fe831f0a5c19a4103922a0f046df40c9a01e1dd202dc27b0b66063c2e285a100b603dc07980f90192040c7568cd704522e5c6f342298d32039c018852f1082385c10391cd001a005c03489011169040e02d8b9700b603dc064818f0b8a167c86185b301ce040c4e8895f1be2439c6f041039e5e2602064c05b172e063c2e2827b00b603e434c80c9239a003487488148193063c2e2827b00b6455c0648de50a5603dc4b080f901e61a642d980e7020636cc420802f1356358a081c52b04b200c44208dfc8193039c2d9805b01ee063c2e2827b22ae040c86185a101e6167c11491cd0a8e050c00b869901f22054064823d1e5e257c455423d81ce257c4e140c9840e1a644b58901019205f41d4823d1391040e2d9827b2186063c2e2805b01ee08a434c80f9239a205400b85470286455c07985a11372040c1038699047e24041d4817d0191040e12c8102847b09644e34229845214ac8ab80e707220a344af83a11082215487b8a33005e376c6dd823d07aa358450b8dd9013e0ea409588b68743039c4af88551b610a368ab8968847f0ebc6f44229a2ae26e408182590782377a081c3c11c6d016e7e68229051a063c2e2827b0b66039c02d8ead1a86335c6f38829005a14bc8c58841002e473470b405b84520a345cd91a5031e17142cf86990d1e09ec2d980e700b6151c8e680170fce462c1338e470f0a341c01680c9066a0a5c14f8347086614a488d405b86c208fc02d826700ae1e146838db71b8e00b48fb8c230d9a10b477384d3168e03fc3a082d71be604140818dcb1dba359a02dc23f04a2462c4ab808f0f0a016c68383b11bd508fe7648e4704a208fa146c229031e17142cf90c304f616cc146898517361a3c1cc878d232603f400781f31dd20354456428d9316039c4c282670992215468a423f92ba356a02dc3611aa637c47648e2103fa14bc01b913300b61dfc72987730ef23b9c35e870504560a343964229928a08a46a189991d5508a66498361128a09ec0c785c51432167c86185b30a6224546df8e4703fe14fc48386130aa61dcc35f8ee707860eac6838d111a4235240fe805b1e1a0a6411483a1047e120c3b484051aa9241e48a89451c8e14c413d818f0b8a1a4c2d989091432035418f8dbf03fe0cc43ba82d70786241c6884945922a324c7208dbe922b09ec4c244c9928a096412e8d1e831f430c13d85b30d0e1a1434586b30d6e1aec26480f7031e24544da8eaa922b26bc48a89cc93632d943cc8dad055a2eca48ac0e7072226cc1c889b104323c6c285850d13a224548e388551cc127467648ea907563cbc75e49b18a6226c46fc88551bc126c602b89b11d0a1e6451e89cf8616288a4e6cce5136b0e448e1495f8a5e26c20c7c4c901ee1aec35b86b30d161a1c861827b0b66063c4af8391136a2f5478d85290a160e4410c80e7122a471c1198e651caa38144e5c033108126d60248cd517aa26d4662495f8722257c6f183c11bad27261d78cb2938f0ebc65f49b99c7e09646f7418f8b6609ec343868b0d661adc35d84c901ee430c34289af031e0e444d9c80f12fa20d40cb886292fb074446580b9017625f24afc25912bd25a64b583c112d126ae0d48885820e45220c7c9af135626e41c8880f110a063c8e98834831f3c6c024821903a226cc0c780b9115b0afc456418f8b2a063c23c8efe93673c6c2858219122a471a442c39101ce26ac4e18885106a26cc4e2c3c11b9926ce4d991c6910b039c4e18391110a373442a8dd2910b471c0a3888508f20f046ee49c39bde21546ed49b5901e471c4da85fd028e027c442847919b526e65cb896b078232ba4dac83513670bd40cb832d068926ae12c89aa936300c488d49af847626ae1c8895e935300c4420495f946627cc5118a39135228fa4aec3b11d79255e4ab8ce48f0b14bc887911a85830b04456455790420d12264c27b21861a1c35986b70b66155c3c2890912ba469426489b1073113261c884c9238e46424aec0e71bc237e46f38855196d24264ae821d0a16242487e91c492bb155c6f08d07078637c23c2c27b21861a1c35b85b30f0a46941c8839904a225744af89ab135e26c469349af84b626c4714495f873209441c891a501ce26bc4d589b112be34c442a8d24935f09441c891a501ce26ac4d789b197423074007850d074926be12d8cb91c5e00b4295911a93570bec8e384c985ee))))) (q (q (q (ReplayFast.packedGroup 6 0x418c28d45a18042093c2d885a10d6e00843fd859f0b8a18a441e86030ace1dac89c8a7714fe156c53d45b1849e16c401085a188aa27944ee84ad1ee1167e2cf85a10f6516c62d486b700421fec4188bad0bc2171430085090ed645da2a9c2030fb9093e12786b300421fec2a9831f063a157606a83a10b89154e01087fb0aa6179c18c45538bbe19642f286311119151e0cb88348a531514453424f849e146e01089de89a707a42ae424f85960c7c1658347068205c41a881f309a61adc7a285c50b42146c12783908a37134c1658319068246ac1a3817106a207cc13d80f701ea077417089852179144e053802889a70b2c1a085c30b820c7c18c87e900421fec1b9887480433f3401044c99d36253c69d449383ee03f2219c1d1015617f21fbc0b90176086a1d8c30f1fb90b06903838884ab16242c387270caa1ed2120c5370bd9086e1a985fd0052077408982f882eb14dc21941198c0a1fe43d940938d423e0a03dcb9b1149016e16582550e91013629b82550991008602d802105822e8c03d804d015a14dc30d8bff120a0b4c12087b480f7008435b807b00b60b041b99081072604643148c070c061dac1c080928233016c01082c10b8201340568c630482134a049c943043501ee07b804d858201340f9834500b617041b9849300421adc03d86030a6e182a03dc09300f601340fb83b108e5034e4968a2b06062832049c04d058207cc431404d809a0ec4049805b05820dcc010827b1e6a469407e86cb02ea062406983f680f70ec402d82c106e6124c01086b7210220f431485670c061dac1c08512809b008403d861f08aa0ec402d80930b820b041b984930d6e09ec79a91a5173603f436581750f92189c3fc851b06320b2402686af023214a4236821a8a5311542948523210514a61d8821a8a371ecc451834080f742041d8805b01260b041b98021234a03f4365918d00f6144e3e9908104350ec602d80930b82008479a83930a6e099e4828084812703d407d805b0582099c1d885131ff2024a289c26700b6170401084d38a6e1326482885e875b0f1c1d683bf1a690ec616490a90a35099e1d8808100fe03d407d805b0b820b045d18373092600842d482670a6e14244828b830ed60e241c680850127144c049426797460dcc24985370a120b4c3e885431706099c85481930fca1942096c10702590ec602d83b100b60b0426487b509a642a2289c24107862fe412b8bc689a7016c04982c117460dcc249850905a6181c12044c98042016c2e0869510be016c01086b721de17043f488ef21860fde5bc83d59f1a114214fc4b1095e2692134c4ad0976267a10dd0c323862542102c29f068101f6530893314622944187863c80430084134835300fa07dc13d805b210619c41b98175040a13f41c883f720a606bc8c184cf07121dac4b78512840b01f402d90830ce20f520bacf31001a086c40a407d84d200841028391072601f413d893f02ea25dc18f417580b60dcc249827b127e403c26484d3071203643b5851303e648f405c80bb02e9144e1a38345052e22dc1788b932349134e1a9800d0286086c17887e70fb113267b98fb9002e0e2203ec05b00fa0e820c7c347068a226c0c7420580b609a440783a1040910ce3f685ec880b12fc4cf426980b60b045d18373004217042e18269210607dc1ea84fd0c2210140d78f3507ee0e42202c3451e26133a1fbc1f71736290445843d58aee125c4928a23147a3c7c51f42698eea0c7401085b301ce0f541018b51183e09a44e5809287ab00841608205072611d402d802107260e4421f83d4840b1f5c5118a3f147212cc7b8407d904e207c40582050f9e45f403e87ea843743a45cd402180b6170c13d8021211a3f5c28589050fb900f601e8cea840b202c3e78813104e23cc40f40218436020403f80f501f6016c038820507ee0e840ba8bf300410fde105880b075211f43e783f7104e16f440b417586a60e8401485fd02ea07721d4c80b0f9e0c3c413402180b603dc07a821b00fe020401082050742099c29b8b82840b016c1608bf304090d6e7848e73078634ba0bac16d02ea0d12133c0ab02da05e41a2421b80b643bc68d80f706b60e841b9821b063e0adc23e8aa121862de4133421b80b60d6c1a980f501f6170c2e083a904360f563da83b18a6e241210dc3530bae0bb410d81dc8753016c8778d1b06b60e841b9900f1542430c5bc80f704cd0e861a985c30b82161c44e435b80b643bc160835b21862de4102435b80b60dcc8648bf30ed50b06336805a84cf21f449a8479238629d210dc2c30369081607b831d0eea1142081c35103b9016e10286b70b8a16843478f450436040c07c80f700b6093c0cb826723062242133d18310d1093e22988910f9108f60d482c1068d086e34586990b89081610d831f063a0bec1028103051a09ec02d893f236a225c03587810b8a1a1435986bb12fa25fc405881f22de20aa10dc103172e081408180f7051a09ec02d893f0b66039c127823d0eea403c17b806b0f02171435986bb12fe099c1ad84751bea086c711435b9bf2389402a85311361099e23a8ce8847b0d6c6ea823d0b61093e13d805b127e0a341278775201e0bdc03585830f0217143598a3114c20c3c499424f840a27144b6423d9d0a086e29789a8840b040c07c80f304f6016c853820500d6) (q (ReplayFast.packedGroup 6 0xe4c0ae44e7919a1ffa1acc09d05bb09bc8c541f19da21c8c3be835909ce2ca20aec9fb02ba409c3eb8797147a249451c8eff1ba21a9c0f581f1146a414477e882d159228220f8ca3d13f607c4511415d8ca2409c16e85b300421adc3458cc91ba239f4492852f225a057487b86e584c609f2345cbad0c06250a16ec6510f0a209a0aece0913f61a2c7a688310c521fa43018a09146a2b1416e87c50e2e00643729197105a05723cbc7fb14791e1649284651471188e2f082a88be71f744eb43c78b02432a1adc3c706b6396220cc6c307c90d5652c840111b90a1682c82848147028c196c35504fb0cb413e40a78c0a029a17cced305f2109c20c42f99da626b43cb427f9ea23bba051cf590146022c010827f01ea38ec8778d1b0c460b2c18c902b0f0a1ff442f87ed05f2142c28a822f0be609e431d825285f3018c1c390c9028e0be477747858c4a188c3c2861d20821d0427888070bbe1794053c653014d1e1629b87850f821d223fecf2d19351f9631d888c8f5739441598dee8cff0f046f640a39eb2028c312838c87931adc09442998f560a6433f8ea7079234ea3f1c52f0a82325a264c3ad099220a43f14513808606840ca87fc82c30cd40b0851286f7180c06a86b106f61a6a3dfc46f208118b66f78d5104ba3b222cec4671251152e232892284bf160412f433386660d02147c0210b21029e00a862c8147029c7ac8623014604a613e8fbb050d029e7ac838b00c603d407d808105960c6405381471df616740ee811102f61f92053c2cb0632020407a8f5900c6029c1968843051e217c09485fd0cb20b942a540a785960c647ac808101f603d4031832d10860a3c05382790436092419f40a790860a3c311861d05ca3e540ee8eef02f6029c2b7432d804209fa170c2e1065a0772051cf5900c6214401080a304fd152e010827f068209ec1248147105609e2051c0210b22198434987bf0a9618142b380a31ea20ce418c4851850e01362e0804d1eb1112e87f844a908716bc8cc483796da3bba415cf2d233108a6777822890530f344ce425f816a097a0d3ceef1f29066e0d3819b03b9169e1f392350b4e40f2413ce431129205e0d4922c8f8701043e1421b8c0a086a409c1a3032e07721a9c353208e178608785e090033bec1c58a708d171a5434586288b7f1ae42df47ff923e0bf449147fb939e27ea2c6c5370ff219542c647eb88ca24ca152c8ed117e117c4754015845e0052089c52f20063b5a081d1970ba6044c0878103054915be2b783a68897376c2258cfe8adf15ac2b747e590ee1e5217cc6230c4a18141a98a1b10be1fb42458efb17622a8417c850b18ce18ec2f94411890610423f1cd3707763a323eeca9112351f664ff89fd07ea28023e8c91d0fa20c3c8b347d1918a28ba3e4c88d06311f163f488808f83177c32984688f7f1a4c20187f08f471794316478f88b61f123c6c5710ada217a3c2c3530c0a1fe2330c6610b211dae01f876a8cfb19f47fb4781a0b221422d0c5a114611dde3bb91d9130d1dde22d8878807b00e401e476b806e00ec6784757924e282c1818a2488d31ac423446618a6e19843fc858e8ea700447b2439787e60e5a39ec3f10ead128e2538752817f128c05f46a383d21a8a100c20123dd057e186815e8e5b129c39e42bd8ba60af2365c6b50f45112603584488d8b16242c3802107b2149a2a9c2230aa51a8e22c8c3884eb166413a41f183e22f2a34bd1590d2d1a8672d8f051cd50b5616a8ea51aae0f0c76245ed8bda0f0444345ed9cde0eac73b43c5878a17b22ebca2b13fe0c2449644c9875a3acc6a783b71d350eb61d684c8878b175c1df83c51cc11a76187899484030e2c100469994562964187892c8ca31efc4fd46498d3a192231ed1590d89175e73b8e59079639ca1e3c35b0bae0f1c692460b8f82182c4a682fd12b1182e1818309154d181e1da8e6c8bdb3a0c72e83c11ce5178608981dc8baf0d6c72e45a1911224ca2aec0d314b624b4515916b133d146e3518c650ec9113e2ca844e80df165421c806e899313244a788c689fb33840a88d9c89c3138434d44698e4e195434d445d814e0e8a180c8151e610a2e05c80bb005109ee1a387e3068104a60f980f500fe020441b4127824e04a4014424f827607ac4d3811f0cea3c1a09bc7b50ff214dc32a85928043008414589d713ba093c48d81e906120d5c39287211e6e09ec09b89e90d5211a4180855d08b904de01089dd0516275c48d830903d20d5c3908f3704f6093c28d84fd026e04e40c489d889fb275c18481e906ae1c9437190e084f7008413d84fd13a91576354830903d20d5c392878f20c911a6010845508d242044f2451b804211548408bad0c0643621b5c36b068d13f6111893f1f42430c4f0445d93c6403c4ec428b8a36175c2ae85a1049e09ec01089e913d613f44f2828b095e46f2145c45508ba0a2c4f144fda10207dc27e85e08abb00843fd86b30ab9178601089e913ba115448d830f0bd9175e28d85a10eea175c22a80210bc207dc27e85ed93ba27a448d863d13c517862eb8455004227948de84b3096a27ac19e898c8aaf05b42ab45d98726277a2ebc5d70d66035433685c48baf42042d085d7072600843ba8a8514ee2a0c53f91a322dd175e2d0824f01ee263c2d085bd974609022d8c9dd12360c0c4ec45a18b42) (ReplayFast.packedGroup 6 0x2aa200c401156d0386777893f01c117660cf81930fbd113e5bf8bcf089d167e35a8fb089cf21ac25884bd166d0ffe47e83ff07f623ea0d3c1a7072112ce0d0871685470b7c15140e187ce0f9407091cc81bb0fac06e864c892b3e5c606440191d2100455a445188da0c7a0d0c1a1032a0772219c74d182d0ee625d84b913490da625c84bb13810d3e1b4831c83b30d3c0ec4039807233fa1d0c68d0d261a542704351a0b225943fe42a58eee0a943c78401129909565b690791ea104de8128fe482331d0424a40c981921aec1d08433023204dc7bb411988660e8401083d9019209541b9845107721aec1a2834706a204647c642558d7600841ec858704aa06ec327448b8c064442228c47107250e8621980c907423eb422890348743032401083b90fa21dd421986bb07b2122c27d81cb05e20a5c1d08344891719c4228cba317990ee622883b90865114606480210186437481a44338cfe03221e4c3c31d82108c6d0415d8782352c2118cf2827b10ec24540c9827a03241e4815d026f0cb435b861b026d0f2601083c901910b46196825484cf1adc01083d90bbe179431885c4827b04f406482c312f504f6196813d04cd07be2cf85c4827b032401083d90b3e139c2f380d3027a168425781ef1ef618ac042801c84cf10cc06485b309ce00841ec859f055a184c2f482d104ce1a2a221ceed083203841c34433819208a601083d90b3e486a09ec88b11a90326064847b027907e60eb843281930e4c23a80c903f208a41dcc45106b6159c0dd41f98042030c0cb81f9045243741c883930b8617042bb84e707b216cc196827d08a6098c30385d9077219742c385890676151480e84e10f760e221dcc3b90966110a2ecce5d1d02332c2ec8e0a8c0f008406185c30b8222a419b83731db609e47a1843f026d110e52c892d1456296c4ff912d088517b642386550a8a1b122ecc52d21ed0ee646f8a5b14620ff47fe430b8772176418589628bb30c341848ae8845308a42ec80210bda0e42114c22923210f461e88607079a0f3c74146079a660f2c69745d98452464414685d907310b3e1678f9c8bdb04a413e87750d121f022eccf51065621ca1dcca03155a0c3c4a6430b861626221d9c3b307720f2c30343b39cc23a0c1d98e6e84531734343868904fa0e442ec87d10eea403c3c282f3112e09e414b82288bb3008486e83c484533d440a182292039173601081288b7f277459989e48afb37cc2118d668a131a4473d44e788aa007217ec2fd12a90ee672e83b91cad0f467308e5d07a23492223c97b07ab139c4fb42c191b21e4c46d423d8bda39848678e58831f25941178147058217f200ec01d0bb103a64f3857d13d5007609e801d01d21ae431483930c0217342df88cf031e0f6428483d4831f233c44180c281d304f400e86b901d241cc14340e9803a04f435c88310b89007600e813d047a09f407481af050e1aec8ff8f771dea19c40e481cb031e1dd409e801d04fa06bc22387fa81d304f411e827d003a09ac136839309260a1c35d91ff1eee3bd4338834503960cac178877501d2111e1c9892508ce28f21aed0051a610afe2238ba8847b007409e827d07da0a1c0d7c1f723a9007609e801d20ea4884143401d827a09f41f6828720e6487c0fd8685221206bc1a2801d057e012487480c5013a0cd200ec13d04fa0fb414381fb035e41cc342921f01e607dc1969183003a1d1c341823c803b04f413e83ed050e07ec0d7921f068a0e4c09e827d07da0a1c8398687243e1ffc886801d06ba24923ffc28701ce09f413180d106560bcc3ba83c71c190e068f783808fbb0cb40ba467f84fa0fb635d8fba87c70334805424b845a09f20f8c24b04f104f62ec815d03e204f43ee85e70aee0e4c4928a39147e07ac1f1413d83e2057409e876f0fba17a433f85e707da0b4c1c98925147628fc2bf88708cff250478d801c827b0fb40f8815d0cfe0b4409e467f83e20fb43ee815d0bce1ffc2f48f1b0cfd1ffe1e38e7e827b0ab409e467f8cfe33a43ff8cd08cff0ab433f8ddd1d4a3844299825900aa232471a8b6501ce02746478d868cff0ab433f85350ffe388c8d784dd01ce213c413c1a901851ffe2c083cb237519fe33f8df48703403c1c0909d0a920bda3eec1f107da1f741c9882688930bcc22482f0827b0a1c07387ff105233a4711813d1d4920a612e8533194246bc68747ff9bba37d41e78d008ffb16bc3dd47eb91ae0ff451c43ed87da05743ff81f10ffa012c3f547ff83e20fb45cb815d0ffb2eb43028613055a0e4c7c685b30d151fee1c980e88fdb0e4c49247eb80420e4c3f58cdf19a20f0c65047eb924a235c48b91408fbb0e4c88647c18f0a09e2074ccc91ce234b407488d687db00841c9910d11ae28e41f68a228f77038c13c4797917a237418788d48f0b403c0eb8f430c1a0bda0f8c1f10f611dbe135827c86bb0d744a482590edd07c60f88bad0c061f4a308c69b0a8a184238bc00d2431182630482f28bf709f414380d704f1152e0d4917e8a3707cc07e435d90e22cd20f8c7b102ba07c488085e70fd615fc2328923095e17ec1ae41f183e205743e987a101a507c60ae85e72202146c3f581f10a95146e880892d14b628ac2bf81e923361c8c28d877d11ee076c25e8337133d1a9e29b87bb0be11a2e73e8cc91ba213fc80090f882bb))) (q (q (ReplayFast.packedGroup 6 0x1db47eb8599149241641b68459086d02ae0498021239e02ac2c08caa8157024c040807f014e32ac3ba80fb01ea2f840ee814705d20bbc1d485fd03d200848e786ad061e03dc06d87d105f6034436485dd0e520e5438f813114c2058424b859f067a02aa0b0c30f12162954365897f076102ae34c835101560e7452441318042473c35681e90d921c8c3be862f0505036e06d8a21142a0c3c49040db87521f4401091cf0eea2f8417d82971042077419c82ef1956034445b85dd066a0e543158337026205845178a311452036c4ca4161861e24645308a55134615fc1e34131924624cc495890d0afe12ac1de40db8d4a15fc2558758815716641fa834c815312e436340a781261dd43e8808105f6083c03f83a90052036c05380a914c202ac51040db81b609f2055c931145e07a401091cf0d3e18bc36487230efa0a0c65540a981020bec04987750fa2083c03f83a90052029c0558a3105f61dd48078a270bf213643e88021239e09f4655857f0152036c0698a1481b7214412482970d261a3c8af40a98042165c2cc85fb144a02a420140d38c5e1a94844879b0c9502ae0108093239e1a9404082fb0eea1f44107807f075200a4053900f01ee0c3c49989290bf209f4655857f015617ec428823b015224841948497099102ae807892909b20d24349859705e60a2414b89210c5e42243b887210e3a3f440d98326814f024c3e8802101aa029c10485fa814f09f404987d101aa020417d8775041e01fc01480db014e17ac30440a781260b0c3e840938dce09f419682fb01f603d403f8081014e024c0558225005102ae06986e704fa01fc19680f701f6472c0538093045e181401080d101021e1c17d80f5026205e41b180ab02c218fc3428f4d0b1a17a422a838b0bae0a640ff9059092e3dc456d40a78dce0bec05385e707a904c600f86e701a609f419680fb00fe024c117813106821ecc1cf83890402051c3d488768263024c3df86e704fa416400f80d3010201fc3c380f701f61f4c0ff8131092e06fc1fc86d683ff324c01080d101ee155c6df85be826300840c68adb1ee224b452b8a5b11ee07a44df40d38dce09f4196808100fe0bec07d80f501a608944bd821b201e029c0ff8131053608120ffc27d00fe20ac42881398586319a09aca2d145628940f5891082631b9c13e808100fe03ec07a80d30436005409a905905f625ec1968c930a6e17a43118851049220c4010808100fe1e1c2f980f71b7e1f642eb82fb01a603ec07a822508aa04c414c849703fe3dc41e189230242056a09ac5270ca6036a053c6051186177c2f2838b014d034e1ea85e701270084507808100fe1e1c06985b104fa16842bf84af0126248c13a8f710eae1e743e9409387aa020403f878701a616842578021141e16c42bf807103d611941818a07027204d4049811f142a0cdc4ca430388ca0c0c7c5899120b60cf450946e785f6081c10587cf101625ec4024557a11a081c07b80fb01ea00843368c91236e159c7b181f90aad18d6001804f048a098c798461f8c3e11da2b2c13b03be1294111811f0dcd158e7a688310f8906ee33581bb17460dcc2b18bcd00e714dc039808481bb037460640738aca18d2002c00500e61b72428c01f001e092406f46cf8a420544367800089c714bc27190c6909f14bc02b878490970c5c1104847a1ba210e338828e906f3d545de481181ea2042416c31f105920be02a8784905b1f444bf84751dfd20a68f780c88fff10fc29447fb8bce11da348c69103b91f6e1c08a708f9b0afc0ee47a39e2241e4824422382d23e9a101c2230406081c3d147c1992600723ddc1ab1109022e010808a8f271e4c355912a8f27295c3528a588ebf09746e746e39c1e1f6c7094447888e1f420adcced19ee0964675403d8ed600f209ac1eb02b61b8c3af84eb026a1aac52f42fd85fa252a3c7c08b00391e160188bda8f071b144e043c789563fda074c3c701d1155e2ab81dc8e9b27744f4891b21be279238bc0771eaa2a6a362c4bf094e26ea351ce2119ca46bc6f84695804221b2348c43d1751156686d85588d1709747104167932e059c50b449f8d6a13e21c3c545070d0d4624f89a284ff09fc1a846818d023bf2052c50d0149163e103806d005114e67558ce51be238c476444898a72163a173c27305cd0d9e417836688bb122422e467f976209e43fe8af88c9f1a34342858c8c230cb445a45f581fa035c13e45ed9bde3b2412c8e3e896f12dc4c645ad8dc61d2c7e9907b182d12de4f584b713c915262a48388834b030c0d2883e82eb05d431284e181460e4a0bac2870b82170c19681750bda028c1c84175865a170c0ba4405865a1382049c62f01250a7e3f78610837f0a7c2028a5a8017002c39381be8adb14bc3c143158e320c520bbc37102ee188430d87f883ab17d43d941c983aa072217cc45505f100562d68014822b104c08a448b861e1a8a0f8c6b90915036e06d81f084ef15b413b464d8412217222fc1f311310fde103884a80df003403742a183e60fda0e4c1c90f99093e22f824e822b0454150449f94aa127c52c45dd83f20bd222dcb6d08b5167641b87fc881f1774207841508fa09c4088427784ee44f222dcc0d0c9a16bc3dd8017046d0e8634383a086170c2c1fe88c088b31164527845b1261116622c859c8c5311c4441460782de) (ReplayFast.packedGroup 6 0xb3616690948cff0f2c226466187961134263c4290a310f2e2da83b70a32123c263850d0a6e12741da849907962d2c27644c7898e1afc3b985b5091e1464277853f1e9e184c86086610cda1272330c5d1076e0ed4330466b87b206ea330c4990796027c27684830cd62f4a2dac519083e108c33085b50811198628f83db876e0f6c27682c522e916d639f8731098f0dbc27743b7876e131c2a1851e898f131c24e84ed076e147c28c841f091e174416985b4876f0edc24e84c78cc2131a1dbc67f091e14641db842b09d90ede28c84c70d060edc24c46838ace42cc00f87548cff108c28c43718bba456c04283708813172c08284088cd710ec331856e8cc30f3c28c414182823d9a32dc42b0a3d193e19686e28c97480c366463f8d1e121c776438388a60e0a1ddc15b04b609746ae42ab9afa33bc1dd8d78830b43e401882aa829f053c0a881848c6728bc7fe8a588c5719b43ee432d865a0f0c1e78e20865b34441e08d0c857b0cb415e41a5865a06921d0c32d074104b6196812c838b0cb40e24627865a1eea2ecc32d0bb1188e19687cc8c330cb43ff4607865a20420ddc32d0375158e1968562870f0cb41c342e1865a0b822fcc32d11090b9e19682e686030cb4180429f865a0a7a2fbc32d113d12ce19684b283430cb40d0413d865a04f22f5c32d107d08be196822e8bd30cb445745e3865a188a2b7c32d0add178619685e083370cb40cd437b865a0dea124c32d04911776196864e8baf0cb43c645c5865a2ea22d3c32d1025168619687c48b370cb445d4599865a19822c6c32d10ad11a619684688a530cb42944547865a151a2b2c32d114d1566196884885070cb41414557865a22022a2c32d10bd149e19686268a270cb440a43f7865a0fda271c32d1069135e196874888a70cb422944d5865a1512257c32d0f690216196808489570cb43fc44a7865a1862050c32d0141129619687f689370cb43f94481865a1fba22fc32d0fcd1036196840c82230cb40884107865a041a227c32d0d35077619681dc888709cc50c440f865a21ba1fcc32d10fd0fbe196869087cf29ec6d18a7c81b712b406d8a5280e70cb40398bac87cb178c2f5852682bf41847d5815e87930cb421c840c878f416413e40bfa0b2094405f43bd80e200720bbc32d0cd605da1d8c055006614b42a08558824b040409243af8ba2426a1d4c6570cc6154a1d0c537107a18c4042439f88721d021cec061190601fc7bc439b8d6e3eea1c7c021125d0d6e21c835a86c7120c5b6435b8822007c9154351808a018c5dd808380fe020a1a6c8d707e628ca02bc0570e2d0696426883503490b7e019858110810af63ef920483f30124062402f83f235940178cb4831b0b7c15e40f5831a008407a434b86960ed41d78e9c862b0b5c18a434b8f4e3ad2194c695004224f2037c01700dd0c9e296877e84471294111422f839608ba181c07f072507260e981c885eb01fc1c742e9865a1a0a15fcf010f8101960328744853715a47cc428980423f2a05ec047017a0674196880c831f081c0c7407d88b201f2141c20708bd09e6361844284ef48b4227413d827a22ba13ac3cf079105761e7815c849307cc39c406f803601ba117c1d7057d08960e985a684371ae40fb91a0841f1d6c526420587421c9c23c420180fe0222040c69f010107fe010807f23ad07e6018803b194d07ae0f58def0a5a376a0f5c52f0a6a3a720e2c6bb0b8a196c27d41b98c2a05647ab41b380ae00c43c28ed70f5e0e6c27181e70df61a945df920282f70104908417997621ff48dc867e82db1a744d1416b8c26009a0b0c28704fa169413c4141865a144a07ac0f511ca0fbc47140f587e60ff454340db8936129c52d40bf87ca09dc1f340a78d320fec8e7407f814601fc05f80a681a73bbc13e40bf80fe03dc010920b06b502ae01089e6814f03dc8c840939a5a0f0c72d40818b3615fc0e2407f810201fc07a80fb01ee024c05380db07521f4401091cf0eea2f8417d80ab124602fc494860f1dfa051c34b828903ba1ea40b2816d125624343198fc120aa0c9a05fc0210126473c05589310d4a248c040807f01ea03ec07b80a701b60ea43ba8be109b217e413e826b045e32ac05f80290bfa0fdc80d8131121902fe4918931017e24343038395026a24cc2bf80d30b32249c1ce9015125504d619e87d0817f24c4352892303c602fc4938eef073a04c626a892a817f1cf449140ab812632ac13e8093015628bc040807f01ea03ec07b80a701b600848e780bf037207ac0ef8699132a3eb40a08a31071611ac2bf9059144e28942fc859901a502fe04980ab145e1dd40988147144e17e423084d9014e008406883a9010203dc0fc83950bfa01fc07a80fb01b6473c0388581017e28a41ce8a25026a166436580d3146102fe51784610d4a05ac3198161132a02fc34c83fb0936120205fca2f0bf23eb451880bf0e5905863198a2f08c21592098c093075201fc04080fb01ea2f840ee817b0fa21dd417d8f9b04fa04c420788008263020403f80f501f603dc04980a701b602ac1d48be103ba05ec514863302da26540388a2708b21592055c08100fe03d407d80f70126029c06d834b075200848e7877505f60c3c35680ab02ca07440bd816d14aa268c26b86331f821c94390874b0e360c9c1448efd05ea293c2fb860d0276)) (q (ReplayFast.packedGroup 6 0xe401f80371a6d00e601c8dda806b00f401a43098ba2228201ac76b19f600d46b042fd80422d8c6038021003a0b2c09486b30d6e17ba17cc38508de0e22176c6050c790b961ff88ff11e90b8e23d809285c314fc089420180ba020e0418088808b01147b680610401006e006801b0032460c40d42cd825e440c12642ab825e09320cfc0c510b618420bdc63f0a51024e72d80931ce20ef466486a1078605ec69640939ce20ef466480f70125064e0c9819f03b90aa60f680cd0cee1b6a153c34b1b590a961e88f3d0765056e1dd815b1ace095c6b7429f817217f42d3428585c2178a13dc44f065e129213cc4ad0972296a0d1c547034617aa136c26d09521e0a136c6c51605099e3e4831e849b35ec6ba83c319de09341e08d80849b0efc4238d7c84970ab426b42498cda16f2058c5c10b8618aa050c5c301610236195901d013a240c28e80a1055206d42f18011027e138c04642118a9a01b41fb41d9808e041c2c7413592660c3c5184025804a04d20d8c199017602e42fe84e282eb195c331844e80f3003400b824b0c7901ce0ba85a30d6e4874811827d10123bbc1bb856700e620f43468605071601e20bac02102ea4872091c1190666151202fc31f06321814172858d04f5017602e805f0965045e15785050421031e06381170606093208bc659022e048c33287e90ba61794105865304f9048e08b80250cde19b406385d3058606d476e90d1211e0a9c78887a30f2a0cac00890b70362076409184e3132506c633782c30361045e06382c30ba6045c12485f10636251a124c2c3022e19bc0d8cf111dba0be208bc0c70ba60b0c0da866d022e046417182ed03620762091c98d14da048c1f341b18c0e007208bc24d022e09f406386650cde13e416185d3105a06c208bc0c7058619bc2e9860f1df6410408c81171e4610547e383dd063e0e02063c66f0cca09347d8826d08f6174c12686650cde3ec413682670416092432c84730c1e046432986c3028e0084161862503121f6c39d8553022e031c20a426d849a09242e982c3036a01fc13684e3028e050c176811910560e42136c66f0cda0a62063c0c71f8d099e2f2847a849b19b40ec424984ce0b0c84790ab0ba60a9c00890b7049219b4195824d066219bc00f833b0f463b74814890f074e0aaa133c2c3211e42ac2e982a7002242dc124866d06560934198801f067619bc3d18edd0cb20214487906b0555093616183d48493174c16190d1036a19b427181d883ff174c16185f083b31994094414f8aa63cc205ecec11b42108c74f40a184da093204dc5fb017a09f203dc0f30491009633685df0bca07642f3865900f6067c0c98b4f0d6204643f4833b0bca026c3018025094e1c9c0eb857504da028204dc659023201ec358860323ba179c14687e901361ef41d1409b8326067c301809b07be114c2ac409ba46a0a1203dc2670cde053c03d8ec31b3610ac74c407b84f2179c32c8119051a151404d82670cde3eb403d801d00fe0a1a03dc401104601ec06c88b8829f09e404d866f0cb2151435885e702320a3430187e91f5a1ddc14f82a503e601ec0ff814f00fe22e214fc7d5053e182c2ad8832853f0b3407f42798136099c33786590a8a1ac42f38119051a0cec3f4908f0c063eb416a90d90eee0a7c07f8279059b109c6bd429f8faa182c184845705f909e64a1827906ba16e443042799e4e0e4a04dc2670cb2177c2f2827d0362151404d828701ee0072133c6590bbe179404281d984fa06c613180230ca5053e0e9866f0361019e033814e839f019c0ec41c780ce073a0dcc0670de9051603381c68233199432c844e81ff39cc74185b91d0102f6173831c8163170405883c70b1200841ec85670cba101433883a5092a007c2f440b180420f6432e85f709aa02c422d827c816319c432e858900420f642b3858d0e4e10142fb829f092a41e413f827c8137099c02dc02107b2016c04d85df0b0e19541d0409b80b614dc01083d901362eb47a6883d106217fc30086030ace030c5da80b1082e02f407f920704f21e2c1c940ff910645dc8e189431d7d02f602d809b175a180c2ff802107b220f45da8f4d0ace030c058841711062da2058c1730231026e35b861b095626f202dc05b0d6e1874255853700420f642ef863108d101e62ab80c880cf01e424685190136019c20f848e80cf019c2268519075e196a04dc4ef0136019c2268519017a132c297814509b602c41db81b9091e10e41d7839f0826147c07f836702a21b3c36e80e704ef05fc5ab41b98846147c1ed82af0a061d0c20441458a32019c2268625028a147c211848f0ba210ac276835b179a12641da849c828b019c22683b7075e3224247841f09d9026e04d8510817b2e5c1db4067898e019a04dc09b00c62f8c1db406780ce146204dc0790919019e0dc851f076e011c033809b033a2f3a033c3b70ba23d740a283d9021a011c03c80990052019c246409b876e17447ae814504ee074404d80bc84ef0edc2e88f5d008e115431181a904ed05160868047179e205c0c8819d05161abc0a281dc8373106c247407989b216d41e58519059a06e463e8b5f00f232020dcc2cd079614641db844d09de1444263852d006606e428f842509b604344ba84ec859b13bc28c867f0cc216d4296836f0d7e1dcc247851f059a136c1b2839d09d1) (ReplayFast.packedGroup 6 0x68c02c82d905460c14707854d02ad016672782631f9a376c72c82590aee045c1498e970a0e171c2e484d10e6a013c02c80cf1dfa07c42c28238819f2f4c1cc4059819e393c72c8fcd1bb6096408b8e970ac214cc6168e0f04ca01640e382f103da0bca0d1cd831c9e39647e68ddb056a06cc309858503460a8e16b82d91c1e2f5c7eb8e89169a333a0d9cfcd1bb60c4c0ab82d705b22f5c70741a3823e0c420a7c3211d3a3f346ed8259029e098c85a870b0df6431c1c0414f859602447e68ddb006e158412c853303fa06cc6c181a3054624fc7278e89056604041b082170df61c2c35e804f0c6a053c28b41a385963a747e68ddb04b2383c0d18380870b02b414c41b385963a747e68ddb0146333c0d981a31c1d06ce08d82fb1d3a3f346ed893f03663a220a5c14d029639641c0c0a3199d0b861c888d682af3a241708e9c80cf055c03343719e020134051836f996a097467242b1856237521b2c2b5055e35ca1aec569107a3182140c5730501005e00b800f01050d5e11e809f23210d562418755003e0e8a1a6c8d319c90d2e66781511b0504b606c81f70c4e04b40218a40867710fc30f422f9d3a383c5b38cce832f277c51188d7147e28cc1a683e280bf2fbc4dd404d809a017a04dc063070d017e143833b0512008402f809b017207cc05d81970e2209f411785fa8137218c02f833b01460a2401086690cba03e400d809a80bf028c2fa81cd0676008414485fb0596017a19dc0210d261a242cd409b8bf6168404d432f8fd60084721430f8f3a09f217ac1d31ffd072e1618f4882bf403c0af82f708e611dc0e5837c82bf181423b4121850e28b41c7830f14ae0bd405491cf065e3eb452f833b14020c7c090815f049a01c40d4825686770cbc19d8337143d0cee1878a5705ea02a41978fad14be0e3c8e781e90c5e0434324432f871e0c3c52b82f50152119c35491cf22962682187c38f08ca0c3c7c589a0861f0e3c187802520b6297a187c10d07ae0e3a17ad06314750aae0f48433178906e60068017045a18f2077c0ef0db206e2154c50d0a3a159c20c4279853211741cc42238086020c2ec8f208103287452d808113e9070e01087b8828f1654271413d871a06f41c8410d855209e47d684ad094228ac529863902e62b04086802103e6295c49689e504fa16040f480d703ba070c09e86b1089e165c79689370f1104f64968a2b01521ec42458a4d087a051c111410d898a2b047d682ab004a04343a980a3050e09f435985a50bd204f42d487b1012504367d6892d004a13145608639050e09f435985a5067a27fc1338121049a0074086813c85573eb451c4279855209e41558497206a0a1a155c2790552125c15584b9147e427c235807c85570aa40f9849706f90aa61dc84bb095a125c4cf82a923c6265a154c4ad133e1ad424b80a9132e13d4486846b1336122c4ca40ab93ca0aa41fe83fb01562342154c9e5092e3edc4ee428380fe095e0fb85f484471dd418e809283df1a1c27d41a38a8215b2060c61501510266412825704b2097468e40499f3e008402480c10132027c86987b704320b1c0f782230b9a1aec78d827d02c2142c11b847f003a0a0c0a381a28507069c23c41ef80420f6435b805b03dd01e603c8696845f09c428983f684470084061400b8d62002a0f0c68d03c1037e00780de8393011c0e441ed8baa08ba0c7c4610b5901ae035818e83cb02e414141e18d0e18620edc2fb088d070e2ea862281d7170c2e08481082a03ac2f441c1a416167c2c8405d80ba1cda0dec537037a19b41b841bd80421f0c335866d0a6e164c09dc567099103b65f3852081d7121421d84ae815f19f43c440a9947a02a44d18931023e03ac05780a903c224c44d1811f145e29747e087290de20ce451084bb1f1102a651780af14ba1ab40f28a591f5a24c453081e90d921c8c3be80ed066e02a451040ed83ca29644988a2f14061f4418f812109a609345278f9d242d02be0f28a59015e268c7d68a61145e008446e81ed13d2160c82f90ad14a902be05789e881d71f4418f82aa815f05fc01088dd145e079452c80af03b6298406184bb147a24c489a86ed0dd21bac3a5874f0e4620e4339867501d60fcc5249209149e116409d8223086e29541b6830e81d707b425d80af226a1bac391835710721bbc36c81e514b20aa46a780ed01d6292426081bd038205649048a550386293a154c0af03ca29641cb82a91f0e29541ca8a2109823f1a0edc02111ba07b47e887230efa160c25f81da83cb27a419789a309620cec52e832f1346079427282f511ba0d540578a930eba1d8437586d901da24c40de818685eb139419d879314ba0cbc4d181e506961d9c3b182f509d50d2e3958fc1145d0cee01088dd065e268c1fe84b51f6e28ba197c33b14ba008446e83fd0676297401088dd145e0cbc3cf8a60867716cc1438a2f06760d2c16d8a6086970cbc19dc02107f62972197c4e5004a1ec431941e1947a29844d181e1065e298451789a3218a1ca4378893100fe07dc53089a3097a0cea0f0ca5d145e078446e433ba26a02b42fa432f94ba298451789a314b2139c7f188dd1ee23edc17ac4550fae25fc1fa82f514910c3e26091f281bf007c04e80de85cf08ac744414f8cb219942ab82e7029d095e6ac82571c8900f620388b7074d002e2f2800a8073)))) (q (q (ReplayFast.packedGroup 6 0x56464f815519e634dc01c8cff00860e746a88d0d2392106c15690931a95024613e826f0596024432c826681230b2c13e826f066615141e94085810a025409e4085812202840588021018602142e08c070c822e8c1a286bb1f8e05f47898fe109e610ec1f780eb05360452042c0b7181a02141d68671099d02de04a85a301ba23fa058c0a100420f640dd90348143025404291c301420dcc2d183eb039a074c82c8301009a02da050c085012a470c2d1802105ca03741ec82a90b121acc31c8205089d021604a808511fe028429b8095010a00841ec82a90b250216058804d010a02c404a838c816306f405840b39a82327c6a88837064d02c604a839100420b8451980cd13be00841ec80b3032e288c16880a90d521b6a04ac0cf0162025402680cb07162e8c1b980c900da0be412040cb809a033c8f780cb0191033e60380d2816300841ec804d0b121acc2c380b10b46032c064806d0fc20fe2065c1bd012902c604a804d016202de0de80c8816302542c488650fc212ba04bd20721990256026801d00c600841ec80b1175a20f43f8856701a50246010804d0f1d023e85f8bdc810b00843c740758f56367a039c0a31481019e338849e8053452c4db400ba162002c0f9827d0bea035c014400b835242c4143800b04fa019c0c982710191002e13e828705920134005406780ce110423990b1234a0a1c22080c91f2a42c48d2828704fa098c011806700e601d2014c263004606740c88047020e114c0ee802905160ba4220809f02c2069c0bc4075888211d2033d0b104fa098c01180850c52019c06b86e104e20a1c18f80c880cf07d403a845304fa098c0118107011e06ac1458066811f07d404281ad012902160fa807508a60214415827d21620e0c0f081790aca038c174850b14820714143408580ea09f4131802303ea42c4235846d08820774370831f011d01d613e8263004607d40b7819502e2064404a809108da01d4228831d0576049c116847c80eb05bc0b881f5032a064404a809108da021403a40958506019a048c27d02f23d4416e82530a2a46c203ac1f5216211ac220808f00ea0772047c27d01ae038c414828680eb07d40ca81c900e9021613e8263004607d485886e108ee11040ee81a1032201d65cd80679ff60a1a02dc10509bd00ee1b88c9e803f14ac6f8400b87360c7a004c00b003e0e640058e9f1f9a376c00f8d3716921bec77380091c6609447a8803b0656393c02d80a31cb1016e0058e9f1f9a376c00f8d3716921bec7738e9d001238cc128881904c6383c2a082268077002402d8e32803f00247198fcd1bb6007c156808d1c9e0acc1578d8300b2396200fc0091c660d6474e8fcd1bb600ec66790f90df63b9c00f80750cde019a03ac0091c66027401d8fcd1bb63a7466790f90df63b9c00f85730462360c74d857106b2019c210842702323a5c74c843b0611019e2b88beb0bae021400e401f801238cc6398109003d00ee0048e3301ee0274866401f84c608ba005ce9d009a396400586151d3206f402680091c6615a400f879101923f2a00fc04d1cb20024719801f00761bec773827d00b7098c135822e8017002c054403b9f9a376c0268e59001238cc14481eb1ec208546c18c870071007e0048e331f9a376c157801e80173a747e68ddb001238cc0f586130076002c32a85dd0b9e14dc2d9805b0c9a00e429e85550ef21c14125821480771a4c2e085988017002471985690512082400581331076113a005c0091c6615a402682090a6e002c042835c803f0cac727400980123a7c336801f05a6135a00fcd8300123a7c0268e591d3a3f346ed85210dfa1b04336801f0c2616442d984fe803f02a40048e9f009a39647e68ddb0a6e07fc72782af0cda3a740f590c11d2e172c0828bd91b06148437d87130cf60a54183832112f205fc1a240098076333c004801f1f9a376c0338d3716a61c2c37d8f03055a088a033c54b001100ee004801f0ac23f346ed82590a6630b4018803b1a6e024472c8ed70df61c0c38586d1048e000c0478095012e06a4647898d01ce019c03a4091807634dc00480598592316201dcfcd1bb6007c12c8b530e161bec8638e9c80133a740048ccf1f9a376c12c90c7003e158437d870b0dca090a004c0a31f9a376c6c1803b003e158412c85331cb20ad410b86fb0e061c2c77386df16a6091c1218d370012023c04b80f7209e01640bf88e10dba079c0a681ce80b339647e68ddb1b060ad401d82c3209e393c0bf80b70249007e00f83210586031c1a0401f803e34dc1908fcd1bb609642998e4f00b2360c01d82b3042e1bec3818ee70dbe024405b812502fe12ec0618e9b0cde0ca205bce59103a0d2c74c80f717e22d8c707838b05b20b9a048cfcd1bb609641658341067e3eb43378a6f095a3a6a02cc01f0a9634da00fc01f015a15dc2a18298803f3f346ed82590ac202440a78e5916921bec385824504c61c0c36a86df006e02b419085771b060e143378059016e0e6407380cb019e393c09c82c3211e3c8c00f813f06863a5c243819b083a039474c8f4907c20212067cfcd1bb60ad46168323024a052c0f3815101dd01662bb8fcd1bb60964048814f1cb22d243818d83070a19bc15a85610df61c2c12282630dfe1dec38087190da21c4c01b80ad064205fc0c0818306860b0c7278101064a) (q (ReplayFast.packedGroup 6 0xaf41128278802f00ec0fb804900fe00841be805d00ce005c07b81f10d72184c038803500c200e433c83990c9e112c8e084870a822f7404d82b5017e056a030c01701ee07dc1be86b900c2110c2d084870731019e03f89de809300840e0403b81ee00ec0249190807700ec0de8067051d012603f910c807701fc88682e300fe1f5a01cc03b007201e40e18ce50092331c2c085b080930bec01d80390092070c6728079004209f418e831904c6418c011858101d246b41bd87d2809300ec01c807913be0124026858119c9012601d80391f1a331a01cc02100fe03ec07b80a30006277c7c680391836087415e80a5009100e6010800300720a24785403b8076021c010807f01ee000c004807913be249405a8581079a265c19b833d1446285c51f81e90539021e01d8087011e331c00e89df021a338405584711955023e043831701521d344ef891b13ba119c2458cdf011711ac4f1408780f216040e18ce48077022c04989df0ca2331c026803b010e02340474093812617cc663831f20c62e042df4093838609f406b8087011e023428d8c56811f09f4137802101a2076c663831f0c0a048a043cce51982021c12d82190021022e03f80a31e4e03dc11189fb1c7619444ef83670f8e3c2a044cc75168d021e4b58ce4810718dc321834480f30084090406381ce1a8a024d10b1ced011605d829e8083011401b8021008200141858062808b1adc041404180c60104024900f008a1dd2031c08500420d5c86691908093011401b802108ea25fc00282c1010a00842d1809705a90116042822880830104022802117e2022c13e82710ede110c01b80850716001411483eb00920cc407a40498f2e0ff434c4041811601045f880450ede00dc042838d10f60dd40248eb11955012604983310e65010603086b70ac500de35d8082805b1aec0428f44804f00dc0168cb4800b001403c80490082009c04285ed06b2486c7ac404180f2012400280850c5a021c03c8049000a021414685ed1cea0d6490d80c900420104031408780f2012400280850ede17b2041c021010a04a2002c00500f3021413e85a5088a0fb44ee89e505b627aa002c00904fa001404285a5088a0fb42c18a5b130628c2031c7d10eea11fc03c4005809202140028df080930124013400580120214146808905f600145d680c11d890016106808901060bec01380050192018c1c58086800b08340448005010502260428e770112009c01f80850b663b140478e210fc60ab42148c591b41023e0138bf1010a009c2d98ce50726023c755884500b23682047c2fd0ea1020e0428eab0a7e37c4013801f004216cc076808e800b021401380210112020c1c58005011f209c6d04005810a33946f88027003e008408d82b516ca1b3c05e800504ee0e7a044c0851f4639da041c08523de4874886401f8a5e007a021c68b1b69009e13e8085004e00242d284450736004429d804b218209d2013c08f010a0fb40418011004e00e40444027810632ac04a8085010600446df862d015218540138043010a0e2c3c04095810a0fb4041808f0e9a36fc13580c8811f1694042844501060f4a044c0a913ca118c8d64083810a0e6a021c08507360fb40218a3905f6288c3eb8ffc808702144ef8dbf0ede022c06440398ebe39da013cec504ba37b200cc16d121900460088003010a023c6a88dbf0ede34342a08d530b6634dc67f853503fa0d7c30b8f2b053215ec3b98f5106c61da41958d4b0b96348a001c00304f9004600c891a800734dc0018d4d002210a467940119a6e00446a0808f19fe14d401c8019004e327c6a88ee50129009e00180111a82098c1ce8d4d1a1a1c24216842f2022352a008c003002200740018d4d1a6e018c2148cf30086020a008c0030032028c3f640038006184c0588003004e34ac3098011193e023c67f8089055a0abc69180a1056a33ca050c0c70c36188476e810b0a2e06e413d85af05f102260478cff1a6e14d401c801909ba08546868701062a2592008cd370716018c858808919e600441cf84231a95009e00186131a82098c6a8802704d614fc69b808f19fe14d401c80191eae044c64f81bd1b7d009e6a8808f19fe34345cc8707004d000e13180a1000600644924003824209240478cff0716327c6a88d370a6a00646a980b3218e20bc3c286fb1a1a000c2bc870b2452091468c40b38b02354a050c0a120b204f41c8807f1aa634dc795829906aa05040ae40a1812a06f44ef808f0f0236fa04acd371aa235040478cff0072006464f80b3109e061415685810d4e354a047cd371aa2006402590b7057e324c67980110056327c2118d4b0e820e7c2168d410c962ef200cc0191a6e119c6a6810d1a9e023c00b81bd1aa60e6404a815d0eaa0d541ad90b30ea615ac91a409580860802047c08f1a5604346a78c9f02a2150c679408f8032184c7ac40198142028c0508c931a5602546a680a11aa233fc69b8019010600440218cf3056a108c1098d4b073e350200cc03919fe354400c806100c6023c15682b5205633ca050c0951a9a327c0508cff016e34ac0a88cf31aa2150c69b85351a9e030c20f8d4a81870ebc8088d41085a1e9205bc0951a9a02c631280a88143327c7808d2b02a2012c6794095812a34ac0518c9f02a633cc0268d3708360a641cc85b71a9502560aa8cf30096) (ReplayFast.packedGroup 6 0x1a1c34480df0c7900be0fb81b1017602e4017402ba01e1714209851d0a1e14943044025802e007c01291a50286075c0e8900f03ee000401080e7003a048423b815f0c261ae44bd860510863b6410582a10a6247042d5863f13be24944cb82ed0a52047c2c0802b1b1e32a402b8dac8063007c8078001002e00840188025234a04fc3a0801d0242057c4078ed9037600d2018c01f03ee00ec0e180f306a6403c0108121006200ce11e83c50b023b6420885088063418c054801f201e246c4f1848b13b900be0f7863c804b403c0c482f708ee176a00fc01704ae00943ba801f0386000400b8021003a0e4409083c5047a0d6c76c8034803f012400f8001004209f43fe91c0803f009400f8477041207dc07980a91efa00bc12680210242000400b8925006a0444037811f0516265a017c0f3013a082402385f90e8e0ba42ca845e804b07dc00b80250be9009e7c68034804b07dc1be86f720c61ae40008021238203642d5863f004a130c0cc85290861009600b801b0e5e05241c3822509c5007e00b801c80231b3c651400990c20d941584007897a44d2001c43f0a9100060018017004a00440008059005d0006012827d04c600040018007004e36d2003c001002e009465a80090c26004402680e71bde007c02b8de312ca0c5c00340278002005c65a80e700aa00c2001c0170bea07cc00b80250042000c0138b9b000232d4004861300220134073827d1bde007c02b8de3006636d413589651e820c5c1b540338002005c0128cb500aa098c0108003004e039c018c0770d9a3b9c5b38dee804b3c040084009800200440268079047e01742c08df0800301e4004858100020ab40738031007200242998799009e09f41318023004a004417d805d13ba418c8d689e521b21eb41bd807b096d00c601c8001055a0024299801105f601e401080e71446277c4928799069207a40db880300a2014c394833d028a0ce40b34001804a0004003c0f3040e004413e8319008a0c7c13983470fca0cfa000c0011c3e005c671802518b2002400880e701e603e4464820d007e01d2000c039004a083400b8011001203e4079807918b200bc29981fd01ce00c46b480331c2a010c10a87990df61c0c38280070e261b4400081531c3618941e48a031c3215440258e030b96016c5dc86f90642157c6ff404b8022031c5f640438566380c01fc5d3050a040a019c02518b235a400480e7222e38c412c82b31bfe02347014031801214cc073806718010026008804d001200c47104009802201340048025055a31646d082b31ca6174c0da818d021e138a018c011009a002401282ad18b236841598e531d92005c672803101ce022407982d701f2040a004c02500220134004854b1b410026008804d002e33940188ec90a5e085438186d101ce0024762815300010026008804d001210ac1488ec6804b005c0108003041a0044026802506de36fc3b7804300aa18b4297825d004e039c031808923ee0ab416b86d306361de40b54025801200840018011009a005c0738535004a33948b98c4f05323aac6238399053236840a9827506b60b52012c021079e000a008c0250096005c00e80110012008401981c30722002c914803f00c2000c6df83cf0156162a030c93f01ae08d407c804703b201ac24d403fa2fe0a0a019c025002e007422a806100662ec488686f712a100ce03c89df0b02005c008806101ce194415681c30a71009601c80711c3e00240198535007e012c00b801d00fe018403c802101ce01548d78c0100ee0ab417f85810d9a04bc7738025001608ac2c88eaa80e300240198535007e012c00b801d01ce01c402b83b11c2a002c00480330a6a012c00b8011004245fc0978003055a0f3c0e1806280e3002401985350096005c00e807f00c20084073830d235e1e648d3810d001645fc70e8177065900ce008807f0012018400b80e7196a00cc6f78071011e36d2038c07112ca24fc00b801d0096002c8bf812f058a46940d78efd0127088423a4071802237bc0f58009002e32d4019801d01ce0e446f1805714e6308a025c09300c2012c012801700fe01c44c685f30976035427e865f111a16c2038c06100fe070c038858100f1024e03f806100f232ac2c081c300e1012e010859100fe01840108092802301fc030802100960254025807f00c20084008807109123e7c338813a802300241e78b97002102562c8809381d201c2047c089060e0ec2043c0b504c101fe03f808f038600240108003079e021c14c408f972e01fa043c2cf1b42108c3fa8ec080ff005c00e8455010e023c499890d123601e4491807f0d5a1b2c098408f810e243448d80790afe248c0f184bd015d022e00b85f4810f005c0f985f5002e246c03c8061004a24cc2bf80e7051e3b246728df1021a1b3c76381ab1b4101fe4918b33125901c600b834c80c301e40e18e770b0201c46e781c31cee39d42958017198e039c600806080e3070c73b8b9722f1019e16f800880c3381c02e8613002e331c0738dcf222e00c45bd852f0f5e398c08986fb0a9a1404385802101a218d4715405d9956277401089df13ce02a43a6891b03d206dc392891b002e0e4c0c7808a8077005c12b40358a1216e447840178146005c03f80710042390c01c4017809203dc01a8017232100d601d81f706fa01fc07b804906a2))) (q (q (ReplayFast.packedGroup 5 0x1b2c004807301b204b42d584310c7e0cec227856f01aa440c15385b91b160eac6cb400980020fc40098fad243e115400182fb12ce2b4435680288007070c001800f125a00244cf81df13ca002c0108121002e039c51586ad1f821ca437880b5021a16040438d331ab600440b140139472003e010812107f60002006c92d121a24a448f86ab026e3dfa005c0f90006000419780170722008449b837503860024005800f013e481c0cf80e10d260bcc0958fcd001a0d5a005c017000200840018937065e0e441ba81c300121cbc09081f9018a011c005800d07f600cc4f2400d801200840908017003a000c00083fb13ca267c2c0801508ea24b40e1801701ce184c08f8d6b19520ec46d6400b8012000c000832f002e0e44010893706ea0ddc8c1801d046e03c40708235001600341758012801b000c00b801d001a0bbc009c20308e90036001801701260072005c0030002070c004802102420d141a3829709a200f445b81d101b6153c05380fe8013002400080210006036449b400983e600840908017003a000c00080fd065e24dc0e1839106f2002c009828b001a17847e683fb13ca160408689e5001227fc19b833d04fe0202009c3fb103d000e7e68002801b03cc022400383ee005c2fa8003001a004c00c804901e607dc13e8273003e16145f5801b03ca02ec034851300da08b40d2817305ea1dd4152401b802e006c00b801d08ee16143d08236803f005c00e81f71f5a1ad43fd859f0d96195c0ba801b087e1a042ab401980921f4400c8fad0599006688483c48027005c00e846b038603cc006800303ee0084068840d072201b42a6806103ca004c65591cf0032160400a857d003e3b3c2118dac803f000401091cf0b7612ec2c081c3002e039c054801f0d9e108c673401f9b5610d43378134802b070c00b80e71d52362c66986cf1bc1004e0e18001004200d428489c513cd00360fb837d0006081c00b800d00ca124c00982331e6206c400d40138d72000c006806503ee1bdc139840f06fa005c24988430c4e418c10380010042048401a8f8d0ca206c43f4808303a9003600186f720c62ec40fb837d0d72000400b80210752154c8db852304fa06bc00a8ed9004e0482001c01704ae0094831801f03ee000c00988f90cde00e2001c017003e403c012906303ee00c4079802b07220074010803f001a003c001859f105617ec2c282550f960e22001d063007e003401780f30076125c831900f0d26183400184030042048413e8cab0fa200642fd828104760f9403e825f0e1e2ca201fc02f03ee00e47d9803f0d260fa40e58448807f07dc01c803b83960bca01cc4fb04fa) (ReplayFast.packedGroup 4 0x31c04883348023005c1c880068017002c2cf921f0522000a005c86300050026181800780f20024010800b100e001a005c00b14460024009800305f600044b98011036e01cc2d587290de200545878973111e122c57d801902e602ec0a34019815a27041b49134802b02b44b981f70d720df47de8497226a2702003c00b1446004c0fb800300020fc400386b9119e0df47de8455002a01cc06c85ab0c7e3cb4293401580060bec000802112ce45ac8ed400780020fc40098017000e29045194007802a002c00981f708ee001c7de84c302e61a1424880f308160fba003c0ad1446219c003800305f6244c8a68970802b002c0098003009a07ec83984f70d12005409683e9090613c200ac013001613dc00083f11446000c17d802115e245348ed400780060bec8cd87290de2001c4cb400b8002002400580111446000c17d83f112ce2bb40f484a314f100461f88af2801700240108011100e002a008c01300120044001807308620db40568a2305f6223c4b98b03161e06dc155872915f61bc41bf807b04da27040b481868023000c03984310b5603640fb86b90dee0df410d819902f5002e25c8013000601cc21885ab015a036451181f70016004405d82110b3a09f2008c86700bd002e38a8a368013004c001804d00023eb435a921f0b3e)) (q (ReplayFast.packedGroup 3 0x2b4005800107f628ac496899f14b61ab408e916913fe0ce450e40098016191c0df800b0de6002411d80210242001c056800305f600041fd86471456279410f870d0ec900263238007015a002c00182fb0de6003c515899f0eca1ca43788fb5031628740b2816914a6191446540078026005c8d2800b00060bec0108019056e006c425801106da0054004800708de04840df855d041e00345d2824f1329005600b84550029006e00c801b0ede000c16380130016013417d896f1166199c26680988037001c001801700320adc005834f072500660098346802b0e4c00340138006004c165833e802718ec00b8b9b0006) (ReplayFast.packedGroup 2 0x180050002001c016832e8003001401b8000800f00240038041072500262708007810a47f490e830f08e9000600082c080070a1c000c0010006001c05d80b90a8e09f413180230bfa0ae2003c00103e6022a000c00b04d200240108121000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25000 : (runProg 6 (evenMask 217) (s25000,get4 s25000 0) p25000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  intro h20 h36 h38 h42 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4196 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5232 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2050,Z6344,Z2050,Z2050⟩,⟨(R u127 Z3049 127),Z7305,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z180,(R Z4568 u36 36),Z180,Z180⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5379 u36 36) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2319,(R Z6663 u116 116),Z2319,Z2319⟩,⟨(R u63 Z3242 63),(R Z7682 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4889,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,(R Z5781 u36 36),Z1398,Z1398⟩,⟨(R u49 Z2514 49),Z6912,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3493⟩,⟨⟨Z676,(R Z5044 u76 76),Z676,Z676⟩,⟨Z1812,Z6082,Z1812,Z1812⟩,⟨(R u38 Z2769 38),Z7116,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4240 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u86 86),(R (R Z5256 u20 20) u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u42 Z2143 42),Z6486,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u122 Z3109 122),(R Z7381 u104 104),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u65 Z232 65),Z4676,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1280,Z5509,Z1280,Z1280⟩,⟨(R u42 (R u38 Z2353 38) 42),Z6726,(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,⟨(R u63 Z3267 63),(R Z7755 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u42 Z475 42),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1447,Z5854,Z1447,Z1447⟩,⟨(R u113 Z2536 113),Z6944,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3614⟩,⟨⟨Z710,(R (R Z5070 u20 20) u84 84),Z710,Z710⟩,⟨(R Z1918 u102 102),(R Z6132 u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),(R Z7156 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4298 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1037,(R (R Z5286 u20 20) u84 84),Z1037,Z1037⟩,⟨Z2224,(R Z6556 u98 98),Z2224,Z2224⟩,⟨(R u127 Z3164 127),(R Z7472 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4740 u76 76) u96 96),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u94 Z1320 94),(R Z5606 u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2377,(R Z6786 u104 104),Z2377,Z2377⟩,⟨Z3320,(R Z7821 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4951 u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5915 u98 98),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u49 Z2598 49),(R Z7002 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3703⟩,⟨⟨(R u15 Z735 15),(R Z5156 u36 36),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1936 38),(R Z6194 u98 98),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u88 Z2889 88),Z7197,(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R Z4012 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4440,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5312 u20 20) u84 84),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2252,Z6608,Z2252,Z2252⟩,⟨(R u122 Z3214 122),(R Z7650 u98 98),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4785 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,(R Z5739 u96 96),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6865 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3432⟩,⟨⟨Z590,(R (R Z5007 u76 76) u96 96),Z590,Z590⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6014,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7043 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3761⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2019,Z6258,Z2019,Z2019⟩,⟨(R u122 Z2995 122),(R Z7255 u98 98),(R u122 Z2995 122),(R u122 Z2995 122)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4208 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5237 u20 20) u36 36) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2109,(R Z6423 u104 104),Z2109,Z2109⟩,⟨(R u127 Z3057 127),Z7338,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4576 u36 36),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1235,(R Z5404 u86 86),Z1235,Z1235⟩,⟨Z2330,Z6674,Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R (R Z7734 u98 98) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4899,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1406,(R Z5785 u36 36),Z1406,Z1406⟩,⟨(R u49 Z2524 49),Z6917,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩,⟨⟨(R Z694 u30 30),(R Z5052 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1817,(R Z6090 u116 116),Z1817,Z1817⟩,⟨Z2790,(R Z7133 u98 98),Z2790,Z2790⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4248 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5263 u20 20) u84 84) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2151 42),(R Z6539 u98 98),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3122 u116 116),Z7425,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4688,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1286,Z5519,Z1286,Z1286⟩,⟨(R u38 Z2357 38),Z6746,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3271 63),(R (R Z7766 u98 98) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z502,(R (R (R Z4931 u20 20) u76 76) u84 84),Z502,Z502⟩,⟨(R Z1471 u30 30),Z5858,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2541,Z6974,Z2541,Z2541⟩,Z3618⟩,⟨⟨(R u94 Z714 94),(R Z5075 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1923,Z6150,Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z7165,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4332 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1063,(R (R Z5290 u20 20) u84 84),Z1063,Z1063⟩,⟨Z2235,(R Z6562 u98 98),Z2235,Z2235⟩,⟨(R Z3198 u58 58),(R Z7571 u104 104),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z300,(R Z4749 u76 76),Z300,Z300⟩,⟨(R u94 Z1326 94),(R Z5613 u36 36),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6824,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3335,(R (R Z7830 u104 104) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4968 u76 76) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5962,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z7014,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3718⟩,⟨⟨(R u79 Z742 79),Z5178,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1940 38),(R Z6207 u104 104),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2927 49),(R Z7220 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4482,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z5327 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2261,Z6623,Z2261,Z2261⟩,⟨(R u94 Z3218 94),(R Z7660 u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z366,(R Z4816 u36 36),Z366,Z366⟩,⟨Z1381,(R Z5748 u96 96),Z1381,Z1381⟩,⟨Z2475,Z6876,Z2475,Z2475⟩,Z3451⟩,⟨⟨(R u15 Z622 15),(R (R Z5015 u36 36) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6034,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R Z7061 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3765⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2027 u104 104),Z6274,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u122 Z3006 122),(R Z7269 u116 116),(R u122 Z3006 122),(R u122 Z3006 122)⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4216 u20 20) u36 36) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z886 u20 20),(R (R Z5245 u20 20) u84 84),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z2131 u106 106),Z6443,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,(R Z7357 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z200 1),Z4628,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1256,(R Z5413 u86 86),Z1256,Z1256⟩,⟨Z2344,(R Z6692 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R Z7744 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4910 u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1415 u20 20),Z5823,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2528 113),Z6930,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3536⟩,⟨⟨Z702,(R (R Z5060 u20 20) u84 84),Z702,Z702⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z6102,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7145 u104 104),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4267 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5267 u20 20) u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2203,(R (R Z6543 u98 98) u104 104),Z2203,Z2203⟩,⟨(R u63 Z3137 63),Z7432,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4708,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1291,(R Z5543 u36 36),Z1291,Z1291⟩,⟨(R u42 Z2361 42),Z6755,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3291 127),(R Z7798 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4935 u20 20) u76 76) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 Z1481 94),Z5864,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2547 49),(R Z6979 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3644⟩,⟨⟨Z719,Z5132,Z719,Z719⟩,⟨(R u38 Z1928 38),(R Z6158 u116 116),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2855,(R Z7178 u98 98),Z2855,Z2855⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4356,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1072 u86 86),(R (R Z5302 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2240,(R Z6575 u104 104),Z2240,Z2240⟩,⟨(R (R Z3202 u30 30) u58 58),(R (R Z7615 u104 104) u116 116),(R (R Z3202 u30 30) u58 58),(R (R Z3202 u30 30) u58 58)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u122 (R u94 Z1332 94) 122),(R (R Z5709 u36 36) u96 96),(R u122 (R u94 Z1332 94) 122),(R u122 (R u94 Z1332 94) 122)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6843 u98 98),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3357⟩,⟨⟨Z579,(R (R Z4980 u76 76) u96 96),Z579,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5982,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,(R (R Z7019 u104 104) u116 116),Z2652,Z2652⟩,Z3735⟩,⟨⟨(R u79 Z747 79),Z5188,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1944 38),(R Z6222 u116 116),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7233,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R (R (R Z4056 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z141,Z4500,Z141,Z141⟩,⟨(R u88 Z1161 88),(R Z5340 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2285,(R Z6639 u104 104),Z2285,Z2285⟩,⟨(R u94 Z3223 94),(R Z7668 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4849 u36 36) u96 96),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1388,(R Z5766 u36 36),Z1388,Z1388⟩,⟨Z2492,(R Z6891 u98 98),Z2492,Z2492⟩,Z3456⟩,⟨⟨(R u79 Z647 79),(R (R Z5019 u36 36) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1788 u36 36),Z6054,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),(R Z7100 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3774⟩,⟨⟨(R u15 Z768 15),(R (R Z5210 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z2033 38),Z6288,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u122 (R Z3015 u106 106) 122),(R Z7276 u104 104),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4232 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5250 u20 20) u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u42 Z2137 42),(R Z6467 u104 104),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z3094 u58 58),(R Z7377 u104 104),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z221 65),Z4640,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1264,Z5418,Z1264,Z1264⟩,⟨(R u42 Z2349 42),Z6714,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3261 127),(R (R Z7749 u98 98) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z455,(R Z4919 u76 76),Z455,Z455⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5830,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2532 113),(R Z6939 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3585⟩,⟨⟨Z706,(R (R Z5065 u20 20) u84 84),Z706,Z706⟩,⟨Z1897,Z6118,Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R Z7152 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4276 u36 36) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R (R Z5273 u20 20) u36 36) u84 84),Z969,Z969⟩,⟨Z2217,(R Z6550 u98 98),Z2217,Z2217⟩,⟨(R u127 Z3153 127),(R Z7451 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z275,Z4720,Z275,Z275⟩,⟨Z1316,Z5572,Z1316,Z1316⟩,⟨(R u42 (R u38 Z2365 38) 42),Z6781,(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,⟨(R u127 Z3296 127),Z7804,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4946 u76 76) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1533 94),Z5872,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2574 113),(R Z6996 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3680⟩,⟨⟨(R u15 Z730 15),(R Z5151 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1932 38),Z6164,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2871,Z7190,Z2871,Z2871⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4408,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1083,(R (R Z5308 u20 20) u84 84),Z1083,Z1083⟩,⟨(R u42 Z2245 42),Z6596,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u122 (R u94 Z3210 94) 122),(R (R Z7645 u98 98) u104 104),(R u122 (R u94 Z3210 94) 122),(R u122 (R u94 Z3210 94) 122)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4776 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,(R Z5727 u96 96),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6856 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3395⟩,⟨⟨Z585,(R Z4987 u76 76),Z585,Z585⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6002 u104 104),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7032,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3756⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2001,Z6242,Z2001,Z2001⟩,⟨(R u113 Z2955 113),(R Z7249 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4084 u36 36) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4532 u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1181,(R (R Z5374 u36 36) u86 86),Z1181,Z1181⟩,⟨(R Z2293 u76 76),(R Z6646 u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3235 63),(R Z7675 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4863 u36 36),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1393,(R Z5777 u36 36),Z1393,Z1393⟩,⟨Z2503,Z6905,Z2503,Z2503⟩,Z3465⟩,⟨⟨(R u79 Z658 79),(R Z5034 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1798,Z6066,Z1798,Z1798⟩,⟨(R u38 Z2756 38),Z7110,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3800⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5224 u20 20) u84 84) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2040,(R Z6322 u104 104),Z2040,Z2040⟩,⟨(R u63 Z3024 63),(R Z7290 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4200 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5233 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2084 42),(R Z6410 u98 98),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3050 127),(R Z7325 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4570 u36 36),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5380 u36 36) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2326,(R Z6664 u116 116),Z2326,Z2326⟩,⟨(R u63 Z3247 63),Z7683,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4890,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,(R Z5782 u36 36),Z1400,Z1400⟩,⟨(R u49 Z2515 49),Z6913,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3495⟩,⟨⟨Z682,(R Z5045 u76 76),Z682,Z682⟩,⟨Z1813,Z6086,Z1813,Z1813⟩,⟨(R u38 Z2773 38),(R (R Z7130 u98 98) u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4242 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R (R (R Z5258 u20 20) u36 36) u84 84) u96 96),Z917,Z917⟩,⟨(R u42 Z2145 42),(R Z6534 u98 98),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u122 Z3110 122),Z7390,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u65 Z233 65),Z4678,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1282,(R Z5510 u96 96),Z1282,Z1282⟩,⟨(R u42 Z2354 42),Z6729,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3268 63),(R Z7757 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u42 Z478 42),(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1464,Z5855,Z1464,Z1464⟩,⟨(R u113 Z2537 113),(R Z6964 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3615⟩,⟨⟨(R u94 Z711 94),(R (R Z5071 u20 20) u84 84),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1919 u102 102),Z6134,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),Z7159,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4300 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1045,(R (R Z5287 u20 20) u84 84),Z1045,Z1045⟩,⟨Z2229,(R (R Z6558 u98 98) u116 116),Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z7481,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4741 u36 36) u76 76),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u122 (R u94 Z1321 94) 122),(R Z5607 u96 96),(R u122 (R u94 Z1321 94) 122),(R u122 (R u94 Z1321 94) 122)⟩,⟨Z2378,Z6791,Z2378,Z2378⟩,⟨Z3324,(R Z7823 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z555 79),(R Z4953 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R u94 Z1549 94) u96 96),Z5931,(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u49 Z2610 49),Z7007,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3704⟩,⟨⟨(R u15 Z737 15),Z5166,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1937 38),(R Z6195 u98 98),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u88 Z2900 88),Z7198,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4452,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R Z5313 u86 86),Z1129,Z1129⟩,⟨(R u42 Z2254 42),Z6616,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u122 Z3215 122),(R Z7653 u104 104),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4791 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,(R Z5740 u96 96),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6866 u104 104) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3434⟩,⟨⟨Z591,(R (R Z5008 u76 76) u96 96),Z591,Z591⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6018 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),Z7044,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3762⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2022,(R Z6266 u104 104),Z2022,Z2022⟩,⟨(R u122 Z2998 122),(R Z7258 u104 104),(R u122 Z2998 122),(R u122 Z2998 122)⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4210 u20 20) u84 84) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5239 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2121,Z6434,Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z7339,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4580 u36 36),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1236,(R Z5406 u86 86),Z1236,Z1236⟩,⟨Z2338,(R Z6679 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R Z7739 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4901,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R Z5786 u36 36),Z1407,Z1407⟩,⟨(R u113 Z2525 113),(R Z6922 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3517⟩,⟨⟨(R Z695 u30 30),(R Z5055 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1853,Z6094,Z1853,Z1853⟩,⟨(R Z2800 u102 102),(R Z7135 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3854⟩⟩,⟨⟨⟨Z35,(R (R Z4250 u20 20) u84 84),Z35,Z35⟩,⟨(R Z941 u20 20),(R (R (R Z5264 u20 20) u84 84) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2154 42),(R Z6540 u98 98),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3124,(R Z7427 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z244,Z4690,Z244,Z244⟩,⟨Z1287,(R Z5536 u96 96),Z1287,Z1287⟩,⟨Z2358,Z6749,Z2358,Z2358⟩,⟨(R u63 Z3272 63),(R Z7780 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4932 u20 20) u76 76) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u94 Z1478 94),Z5859,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2542 49),(R Z6975 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3619⟩,⟨⟨Z715,Z5089,Z715,Z715⟩,⟨(R u38 Z1925 38),Z6151,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2849 127),Z7168,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4340,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1065,(R (R Z5298 u20 20) u84 84),Z1065,Z1065⟩,⟨Z2236,(R Z6563 u98 98),Z2236,Z2236⟩,⟨(R (R Z3199 u30 30) u58 58),Z7573,(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4758 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u122 (R u94 Z1327 94) 122),(R Z5614 u36 36),(R u122 (R u94 Z1327 94) 122),(R u122 (R u94 Z1327 94) 122)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6825,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3341,Z7835,Z3341,Z3341⟩⟩,⟨⟨Z567,(R Z4973 u76 76),Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5966,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R Z7016 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3719⟩,⟨⟨(R u79 Z743 79),Z5180,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1941 38),Z6210,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2932 49),Z7225,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4484,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1156 88),(R Z5328 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2273,(R Z6631 u104 104),Z2273,Z2273⟩,⟨(R u122 Z3220 122),Z7662,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R Z376 u24 24),Z4820,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1382,(R Z5762 u36 36),Z1382,Z1382⟩,⟨Z2477,Z6884,Z2477,Z2477⟩,Z3452⟩,⟨⟨(R u15 Z634 15),(R (R Z5016 u36 36) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6038,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z7066,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3767⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2028 u104 104),Z6278,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u122 Z3009 122),Z7270,(R u122 Z3009 122),(R u122 Z3009 122)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4222 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R (R Z5246 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2133 u106 106),Z6444,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,(R Z7360 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z201 1),Z4630,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1259,(R Z5414 u86 86),Z1259,Z1259⟩,⟨Z2345,Z6694,Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R (R Z7745 u98 98) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4911 u36 36) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1416 u20 20),Z5824,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2529 113),Z6934,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3553⟩,⟨⟨(R u94 Z703 94),(R (R Z5061 u20 20) u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z6106,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7146,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4268 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z965 u84 84),(R (R (R Z5269 u20 20) u36 36) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2211,(R (R Z6544 u98 98) u104 104),Z2211,Z2211⟩,⟨(R u63 Z3140 63),(R (R Z7446 u98 98) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u38 Z263 38),Z4710,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1296,(R Z5546 u36 36),Z1296,Z1296⟩,⟨(R u38 Z2362 38),Z6756,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3292 127),(R Z7799 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 Z1482 94),Z5869,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2548 49),Z6980,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3649⟩,⟨⟨(R u15 Z726 15),(R Z5142 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1929 38),(R Z6160 u116 116),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2859,Z7179,Z2859,Z2859⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4368,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1074 u86 86),(R (R Z5303 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2241,Z6578,Z2241,Z2241⟩,⟨(R (R Z3203 u30 30) u58 58),(R Z7616 u104 104),(R (R Z3203 u30 30) u58 58),(R (R Z3203 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4771 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u122 (R u94 Z1333 94) 122),(R (R Z5712 u36 36) u96 96),(R u122 (R u94 Z1333 94) 122),(R u122 (R u94 Z1333 94) 122)⟩,⟨Z2401,(R Z6846 u98 98),Z2401,Z2401⟩,Z3359⟩,⟨⟨Z580,(R Z4983 u76 76),Z580,Z580⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5990 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2668 u36 36),(R Z7020 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3738⟩,⟨⟨(R u79 Z748 79),Z5192,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,Z6226,Z1977,Z1977⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7235 u116 116),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨Z146,Z4504,Z146,Z146⟩,⟨(R u88 Z1162 88),(R (R Z5341 u86 86) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6640 u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3232 63),(R Z7669 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4857 u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1389,(R Z5767 u36 36),Z1389,Z1389⟩,⟨Z2493,(R Z6894 u104 104),Z2493,Z2493⟩,Z3458⟩,⟨⟨(R u79 Z648 79),(R (R Z5020 u36 36) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1789 u36 36),(R Z6062 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),Z7105,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3793⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5212 u20 20) u36 36) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z2034 38),Z6298,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u122 (R Z3016 u106 106) 122),Z7281,(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4234 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5253 u20 20) u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u42 Z2138 42),Z6470,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u122 Z3100 122),(R Z7378 u104 104),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u65 Z225 65),Z4642,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1265,(R Z5432 u96 96),Z1265,Z1265⟩,⟨(R u38 Z2350 38),Z6716,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3263 127),(R (R Z7750 u98 98) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z459,(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),Z459,Z459⟩,⟨(R (R Z1443 u76 76) u96 96),Z5831,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2533 113),Z6941,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3589⟩,⟨⟨(R u94 Z707 94),(R (R Z5067 u20 20) u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1911,Z6122,Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R Z7153 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4282 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R (R Z5274 u20 20) u36 36) u84 84),Z1023,Z1023⟩,⟨Z2218,(R Z6551 u98 98),Z2218,Z2218⟩,⟨(R u127 Z3154 127),(R Z7458 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z284,Z4724,Z284,Z284⟩,⟨Z1317,Z5573,Z1317,Z1317⟩,⟨(R u42 (R u38 Z2366 38) 42),(R Z6783 u98 98),(R u42 (R u38 Z2366 38) 42),(R u42 (R u38 Z2366 38) 42)⟩,⟨(R u127 Z3298 127),Z7813,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4948 u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1536 94),Z5883,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6997 u98 98),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3683⟩,⟨⟨(R u15 Z731 15),(R Z5152 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1933 38),Z6170,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2876,(R Z7192 u98 98),Z2876,Z2876⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4420,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1086,(R (R Z5309 u20 20) u84 84),Z1086,Z1086⟩,⟨(R u42 Z2246 42),(R Z6602 u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3211,(R Z7647 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4780 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1344,(R Z5729 u96 96),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6858,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3397⟩,⟨⟨Z587,(R Z4989 u76 76),Z587,Z587⟩,⟨(R Z1629 u30 30),(R Z6003 u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z7034 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3758⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2002,Z6246,Z2002,Z2002⟩,⟨(R u113 Z2956 113),(R (R Z7250 u98 98) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4534 u96 96),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 Z1218 88),(R (R Z5376 u36 36) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6647 u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3237 63),Z7676,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4864 u36 36),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1394,(R Z5778 u36 36),Z1394,Z1394⟩,⟨(R Z2504 u104 104),(R Z6907 u98 98),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3488⟩,⟨⟨(R u79 Z659 79),(R Z5035 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1799,Z6070,Z1799,Z1799⟩,⟨(R u38 Z2763 38),(R Z7111 u104 104),(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3813⟩,⟨⟨Z811,(R (R (R Z5225 u20 20) u36 36) u84 84),Z811,Z811⟩,⟨(R u38 Z2044 38),Z6334,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3025 63),Z7295,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R (R Z4190 u20 20) u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4202 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5235 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u42 Z2086 42),(R Z6411 u98 98),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3051 127),Z7334,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4572 u36 36),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5381 u36 36) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2327,Z6667,Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R Z7685 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4891,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,(R Z5783 u36 36),Z1401,Z1401⟩,⟨(R u49 Z2518 49),(R Z6914 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3496⟩,⟨⟨(R Z692 u30 30),(R Z5046 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1814,Z6087,Z1814,Z1814⟩,⟨Z2775,(R Z7131 u98 98),Z2775,Z2775⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4244 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,(R (R (R Z5260 u20 20) u84 84) u96 96),Z934,Z934⟩,⟨(R u42 Z2147 42),(R Z6535 u98 98),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u122 Z3113 122),(R Z7395 u116 116),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R u65 Z237 65),Z4680,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,Z5515,Z1283,Z1283⟩,⟨(R u42 Z2355 42),Z6731,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3269 63),(R Z7761 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z480,(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84),Z480,Z480⟩,⟨Z1465,Z5856,Z1465,Z1465⟩,⟨(R u113 Z2538 113),(R Z6972 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3616⟩,⟨⟨Z712,(R (R Z5072 u20 20) u84 84),Z712,Z712⟩,⟨(R Z1920 u102 102),Z6140,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),Z7161,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4316,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R (R Z5288 u20 20) u84 84),Z1046,Z1046⟩,⟨Z2230,(R (R Z6559 u98 98) u116 116),Z2230,Z2230⟩,⟨(R u127 Z3166 127),Z7484,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4745 u76 76),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u122 Z1324 122),(R Z5611 u36 36),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2384,Z6820,Z2384,Z2384⟩,⟨Z3325,(R Z7825 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4955 u76 76) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z5947,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2632 113),(R Z7009 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3706⟩,⟨⟨(R u15 Z738 15),Z5167,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u38 Z1938 38),Z6198,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7199 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4456,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1142,(R Z5314 u86 86),Z1142,Z1142⟩,⟨(R u42 Z2255 42),(R Z6618 u116 116),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u122 (R u94 Z3216 94) 122),(R Z7657 u116 116),(R u122 (R u94 Z3216 94) 122),(R u122 (R u94 Z3216 94) 122)⟩⟩,⟨⟨Z349,(R Z4795 u86 86),Z349,Z349⟩,⟨Z1375,(R Z5742 u96 96),Z1375,Z1375⟩,⟨Z2454,(R Z6867 u104 104),Z2454,Z2454⟩,Z3437⟩,⟨⟨Z618,(R (R Z5010 u76 76) u96 96),Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6022,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),(R Z7046 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3763⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5204 u20 20) u84 84) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2024 u104 104),(R Z6267 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 Z3002 122),(R Z7262 u116 116),(R u122 Z3002 122),(R u122 Z3002 122)⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4212 u20 20) u84 84) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5243 u20 20) u84 84),Z864,Z864⟩,⟨Z2128,(R Z6438 u116 116),Z2128,Z2128⟩,⟨(R u127 Z3062 127),Z7341,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4584 u36 36),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1238,(R Z5410 u86 86),Z1238,Z1238⟩,⟨Z2342,Z6683,Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R (R Z7741 u98 98) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,(R Z5787 u36 36),Z1410,Z1410⟩,⟨(R u113 Z2526 113),(R Z6925 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3531⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5057 u20 20) u84 84) u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z6095,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R Z2801 u86 86),Z7139,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4252 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R (R (R Z5265 u20 20) u84 84) u96 96),Z960,Z960⟩,⟨Z2189,(R (R Z6541 u98 98) u104 104),Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z7429,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z247,Z4696,Z247,Z247⟩,⟨Z1288,(R Z5538 u96 96),Z1288,Z1288⟩,⟨(R u42 (R u38 Z2359 38) 42),Z6752,(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,⟨(R u63 Z3273 63),(R Z7794 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4933 u20 20) u76 76) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1479 94),Z5861,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2544 49),Z6977,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3620⟩,⟨⟨(R u94 Z716 94),Z5109,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u38 Z1926 38),Z6154,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2850 127),(R Z7170 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3884⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4348,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1070 u86 86),(R (R Z5299 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2237,(R Z6564 u98 98),Z2237,Z2237⟩,⟨(R (R Z3200 u30 30) u58 58),Z7576,(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩⟩,⟨⟨(R u15 Z309 15),Z4760,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u122 Z1330 122),Z5642,(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R Z2397 u106 106),Z6827,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3351,Z7838,Z3351,Z3351⟩⟩,⟨⟨Z568,(R Z4975 u76 76),Z568,Z568⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5970,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R Z7017 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3722⟩,⟨⟨(R u79 Z744 79),Z5181,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1942 38),Z6214,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7228 u98 98),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4492,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1158 88),(R (R Z5330 u36 36) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2274,(R Z6634 u104 104),Z2274,Z2274⟩,⟨(R u122 (R u94 Z3221 94) 122),Z7663,(R u122 (R u94 Z3221 94) 122),(R u122 (R u94 Z3221 94) 122)⟩⟩,⟨⟨(R Z377 u24 24),Z4822,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1383,(R Z5763 u36 36),Z1383,Z1383⟩,⟨Z2478,Z6886,Z2478,Z2478⟩,Z3454⟩,⟨⟨(R u79 Z645 79),(R (R Z5017 u36 36) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,Z6042,Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z7070,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3771⟩,⟨⟨(R u15 Z766 15),(R (R Z5208 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2029,(R Z6282 u116 116),Z2029,Z2029⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z7273 u104 104),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4224 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z888 u20 20),(R (R (R Z5247 u20 20) u84 84) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2134 u106 106),(R Z6454 u98 98),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3091,(R Z7363 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z206 1),Z4632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1260,(R Z5415 u86 86),Z1260,Z1260⟩,⟨Z2347,Z6695,Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R Z7746 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4915 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1418 u20 20),Z5827,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2530 113),(R Z6936 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3561⟩,⟨⟨Z704,(R (R (R Z5062 u20 20) u84 84) u96 96),Z704,Z704⟩,⟨Z1871,Z6110,Z1871,Z1871⟩,⟨(R (R Z2805 u86 86) u102 102),Z7148,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4270 u86 86) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5271 u20 20) u36 36) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2212,(R Z6546 u98 98),Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R Z7448 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u38 Z267 38),Z4712,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1302,(R Z5547 u36 36),Z1302,Z1302⟩,⟨(R u38 Z2363 38),(R Z6757 u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3293 127),(R (R Z7800 u104 104) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4938 u76 76) u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1499,Z5870,Z1499,Z1499⟩,⟨(R u49 Z2551 49),(R Z6993 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3651⟩,⟨⟨(R u15 Z727 15),(R Z5144 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1930 38),Z6162,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2860,(R Z7181 u104 104),Z2860,Z2860⟩,(R (R Z3982 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4392,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1075,(R (R Z5305 u20 20) u84 84),Z1075,Z1075⟩,⟨Z2242,Z6586,Z2242,Z2242⟩,⟨(R u122 Z3208 122),(R Z7643 u98 98),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4773 u20 20) u84 84) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u122 Z1334 122),(R (R Z5713 u36 36) u96 96),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6849 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3378⟩,⟨⟨Z581,(R Z4985 u76 76),Z581,Z581⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5994,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2669 u20 20),Z7025,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3739⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1978,Z6228,Z1978,Z1978⟩,⟨(R u113 Z2952 113),Z7236,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4522 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1168,(R Z5346 u86 86),Z1168,Z1168⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6642 u104 104) u116 116),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3233 63),(R (R Z7670 u104 104) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4860 u36 36),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1390,(R Z5774 u36 36),Z1390,Z1390⟩,⟨(R Z2501 u104 104),Z6896,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3460⟩,⟨⟨(R u79 Z656 79),(R Z5030 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1796,(R Z6063 u98 98),Z1796,Z1796⟩,⟨Z2750,(R Z7108 u98 98),Z2750,Z2750⟩,Z3794⟩,⟨⟨(R u79 Z788 79),(R (R Z5218 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2038,(R Z6310 u98 98),Z2038,Z2038⟩,⟨(R u122 (R Z3017 u106 106) 122),Z7285,(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4236 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5254 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u42 Z2140 42),Z6478,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u122 Z3101 122),(R Z7379 u104 104),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z226 65),Z4646,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1273,Z5438,Z1273,Z1273⟩,⟨Z2351,Z6719,Z2351,Z2351⟩,⟨(R u63 Z3265 63),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z471,(R (R (R Z4923 u20 20) u76 76) u84 84),Z471,Z471⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5837,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2534 113),Z6942,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3591⟩,⟨⟨Z708,(R (R Z5068 u20 20) u84 84),Z708,Z708⟩,⟨Z1912,(R Z6130 u98 98),Z1912,Z1912⟩,⟨(R u63 Z2826 63),(R Z7154 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4284 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R (R (R Z5275 u20 20) u36 36) u84 84),Z1025,Z1025⟩,⟨Z2219,(R Z6554 u98 98),Z2219,Z2219⟩,⟨(R u127 Z3162 127),Z7459,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u122 Z1318 122),(R Z5603 u96 96),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R u42 Z2367 42),Z6784,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3317,(R Z7815 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4949 u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1545 94),Z5903,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2594,(R (R Z6998 u98 98) u116 116),Z2594,Z2594⟩,Z3684⟩,⟨⟨(R u15 Z732 15),(R Z5154 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1934 38),Z6182,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2883 u24 24),Z7193,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4428 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R (R Z5310 u20 20) u84 84),Z1095,Z1095⟩,⟨Z2248,(R Z6603 u104 104),Z2248,Z2248⟩,⟨(R u94 Z3212 94),(R Z7648 u98 98),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4782 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,(R Z5731 u96 96),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6861,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3417⟩,⟨⟨Z588,(R (R Z5004 u76 76) u96 96),Z588,Z588⟩,⟨(R (R Z1630 u24 24) u30 30),Z6006,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2673 u20 20) u36 36),Z7038,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3759⟩,⟨⟨(R u79 Z757 79),(R (R (R (R Z5197 u20 20) u84 84) u86 86) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2015,(R Z6254 u98 98),Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R Z7252 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4548 u96 96),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5377 u36 36) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2295,Z6655,Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R Z7679 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4865 u36 36),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1395,(R Z5779 u36 36),Z1395,Z1395⟩,⟨(R Z2505 u104 104),Z6908,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3489⟩,⟨⟨(R u79 Z660 79),(R Z5042 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,(R Z6075 u104 104),Z1808,Z1808⟩,⟨(R u38 Z2767 38),Z7114,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5227 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z2045 38),Z6336,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3037 63),Z7298,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R (R Z4192 u20 20) u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4204 u20 20) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5236 u20 20) u84 84) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2087 42),Z6414,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3056 127),(R Z7336 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4574 u36 36),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5393 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2329,Z6668,Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R Z7733 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4893,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z5784 u36 36),Z1404,Z1404⟩,⟨(R u49 Z2521 49),Z6915,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3498⟩,⟨⟨Z693,(R Z5051 u76 76),Z693,Z693⟩,⟨Z1815,Z6088,Z1815,Z1815⟩,⟨Z2781,(R Z7132 u98 98),Z2781,Z2781⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4246 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z939 u20 20),(R (R (R Z5262 u20 20) u84 84) u96 96),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u42 Z2149 42),(R Z6538 u98 98),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3116,(R Z7424 u98 98),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z238 65),Z4684,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1285,Z5517,Z1285,Z1285⟩,⟨(R u38 Z2356 38),(R Z6741 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3270 63),(R Z7764 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z491,(R (R (R Z4929 u20 20) u76 76) u84 84),Z491,Z491⟩,⟨(R Z1470 u30 30),Z5857,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2540 113),Z6973,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3617⟩,⟨⟨(R u94 Z713 94),(R Z5074 u86 86),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1922 u102 102),(R Z6143 u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),Z7163,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4320,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1048,(R (R Z5289 u20 20) u84 84),Z1048,Z1048⟩,⟨Z2231,(R (R Z6560 u98 98) u116 116),Z2231,Z2231⟩,⟨Z3177,(R Z7486 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4747 u76 76),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u94 Z1325 94),(R Z5612 u36 36),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2390,(R Z6822 u104 104),Z2390,Z2390⟩,⟨Z3333,(R Z7828 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u79 Z557 79),(R Z4966 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),Z5954,(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u113 Z2633 113),Z7012,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3716⟩,⟨⟨(R u15 Z741 15),Z5169,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1939 38),(R Z6206 u104 104),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2912,Z7200,Z2912,Z2912⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4464,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R Z5315 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2258 42),Z6622,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3217,Z7658,Z3217,Z3217⟩⟩,⟨⟨Z353,(R Z4815 u96 96),Z353,Z353⟩,⟨Z1376,(R Z5747 u96 96),Z1376,Z1376⟩,⟨Z2465,Z6872,Z2465,Z2465⟩,Z3439⟩,⟨⟨(R u15 Z621 15),(R (R Z5013 u36 36) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6030,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),Z7051,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3764⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2025 u104 104),Z6270,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u122 Z3004 122),Z7263,(R u122 Z3004 122),(R u122 Z3004 122)⟩,(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4214 u20 20) u36 36) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z885 u20 20),(R (R Z5244 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2130 u106 106),Z6442,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),(R (R Z7355 u98 98) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z194,(R Z4586 u36 36),Z194,Z194⟩,⟨Z1247,(R Z5412 u86 86),Z1247,Z1247⟩,⟨Z2343,(R Z6690 u116 116),Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R Z7742 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4905 u76 76) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R Z5788 u36 36),Z1413,Z1413⟩,⟨(R u113 Z2527 113),Z6927,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3534⟩,⟨⟨(R Z697 u30 30),(R (R Z5058 u20 20) u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1866 u98 98) u104 104),Z6096,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7143,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4259 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R (R (R Z5266 u20 20) u84 84) u96 96),Z961,Z961⟩,⟨Z2191,(R (R Z6542 u98 98) u104 104),Z2191,Z2191⟩,⟨(R u63 Z3128 63),(R Z7431 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z261,Z4700,Z261,Z261⟩,⟨Z1290,(R Z5540 u96 96),Z1290,Z1290⟩,⟨(R u42 Z2360 42),(R Z6754 u98 98),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3274 63),(R Z7797 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4934 u20 20) u76 76) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 Z1480 94),Z5862,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2545 49),Z6978,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3642⟩,⟨⟨(R u94 Z717 94),Z5121,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u38 Z1927 38),Z6155,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2852 127),Z7176,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3885⟩⟩,⟨⟨⟨Z88,Z4352,Z88,Z88⟩,⟨(R Z1071 u86 86),(R (R Z5301 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2238,(R Z6574 u104 104),Z2238,Z2238⟩,⟨(R Z3201 u30 30),(R (R Z7590 u98 98) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z317 15),Z4762,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 Z1331 94),Z5647,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6841 u98 98) u104 104),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3352,(R Z7840 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z573,(R Z4977 u76 76),Z573,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5978,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2645 u116 116),(R Z7018 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3733⟩,⟨⟨(R u79 Z745 79),Z5182,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1943 38),Z6218,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7231 u104 104),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,(R (R (R Z4054 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z139,Z4496,Z139,Z139⟩,⟨(R u88 Z1159 88),(R Z5336 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2276,(R Z6635 u104 104),Z2276,Z2276⟩,⟨(R u122 (R u94 Z3222 94) 122),Z7665,(R u122 (R u94 Z3222 94) 122),(R u122 (R u94 Z3222 94) 122)⟩⟩,⟨⟨(R Z378 u24 24),Z4834,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1387,(R Z5764 u36 36),Z1387,Z1387⟩,⟨Z2479,Z6889,Z2479,Z2479⟩,Z3455⟩,⟨⟨(R u79 Z646 79),(R (R Z5018 u36 36) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1786 u36 36),Z6050,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),Z7080,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3773⟩,⟨⟨(R u15 Z767 15),(R (R Z5209 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z2032 38),Z6286,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u122 (R Z3014 u106 106) 122),(R (R Z7275 u104 104) u116 116),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4230 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z889,(R (R (R Z5248 u20 20) u36 36) u84 84),Z889,Z889⟩,⟨Z2135,(R Z6466 u104 104),Z2135,Z2135⟩,⟨(R Z3093 u58 58),Z7368,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u1 Z211 1),Z4636,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1262,(R Z5417 u86 86),Z1262,Z1262⟩,⟨Z2348,(R Z6702 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R (R Z7748 u98 98) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4917 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,Z5829,Z1424,Z1424⟩,⟨(R u113 Z2531 113),Z6937,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3578⟩,⟨⟨(R u94 Z705 94),(R (R (R Z5063 u20 20) u36 36) u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u38 Z1873 38),Z6112,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2806,Z7150,Z2806,Z2806⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4274 u36 36) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5272 u20 20) u36 36) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2214,(R Z6547 u98 98),Z2214,Z2214⟩,⟨(R u127 Z3152 127),(R (R Z7450 u98 98) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z268,Z4716,Z268,Z268⟩,⟨(R u94 Z1315 94),(R Z5548 u36 36),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2364,Z6762,Z2364,Z2364⟩,⟨(R u127 Z3295 127),(R Z7801 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z512,(R (R (R Z4942 u36 36) u76 76) u86 86),Z512,Z512⟩,⟨(R u94 Z1532 94),Z5871,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R Z6994 u98 98) u104 104),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3661⟩,⟨⟨(R u15 Z728 15),(R Z5149 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1931 38),Z6163,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2870,Z7186,Z2870,Z2870⟩,(R (R Z3984 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4400,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1082,(R (R Z5307 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u42 Z2243 42),Z6594,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u122 Z3209 122),(R Z7644 u98 98),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4774 u20 20) u36 36) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,(R (R Z5714 u36 36) u96 96),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6854,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3392⟩,⟨⟨Z582,(R Z4986 u76 76),Z582,Z582⟩,⟨(R (R Z1627 u24 24) u30 30),Z5998,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7029,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3741⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5194 u20 20) u84 84) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1990,Z6234,Z1990,Z1990⟩,⟨(R u113 Z2953 113),(R Z7248 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4530 u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1171,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1171,Z1171⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6643 u104 104) u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3234 63),(R Z7671 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4862 u36 36),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1392,(R Z5775 u36 36),Z1392,Z1392⟩,⟨(R Z2502 u104 104),Z6899,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3464⟩,⟨⟨(R u79 Z657 79),(R Z5031 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1797,(R Z6064 u98 98),Z1797,Z1797⟩,⟨Z2753,Z7109,Z2753,Z2753⟩,Z3799⟩,⟨⟨(R u79 Z793 79),(R (R Z5222 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2039,(R Z6311 u98 98),Z2039,Z2039⟩,⟨Z3018,Z7288,Z3018,Z3018⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4238 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z914 u84 84),(R (R Z5255 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u42 Z2141 42),(R Z6482 u116 116),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3107,(R (R Z7380 u104 104) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z227 65),Z4648,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1274,Z5439,Z1274,Z1274⟩,⟨Z2352,(R Z6724 u104 104),Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R (R Z7752 u98 98) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u42 Z472 42),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5853,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2535 113),(R Z6943 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3613⟩,⟨⟨(R u94 Z709 94),(R (R Z5069 u20 20) u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1913,(R Z6131 u98 98),Z1913,Z1913⟩,⟨(R u127 Z2834 127),(R (R Z7155 u104 104) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4296 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,(R (R (R Z5276 u20 20) u36 36) u84 84),Z1027,Z1027⟩,⟨Z2223,(R Z6555 u98 98),Z2223,Z2223⟩,⟨(R u127 Z3163 127),(R (R Z7471 u104 104) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4737 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u94 Z1319 94),(R Z5604 u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u38 Z2368 38),Z6785,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3318,(R Z7818 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4950 u76 76) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z5907,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u49 Z2597 49),(R Z6999 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3699⟩,⟨⟨(R u15 Z734 15),(R Z5155 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1935 38),Z6186,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2884 u24 24),(R Z7195 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4438,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5311 u20 20) u84 84),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2249,(R Z6604 u104 104),Z2249,Z2249⟩,⟨(R u94 Z3213 94),(R (R Z7649 u98 98) u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4783 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,(R Z5738 u96 96),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6864 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3418⟩,⟨⟨Z589,(R (R Z5006 u76 76) u96 96),Z589,Z589⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6007,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z7041,Z2700,Z2700⟩,Z3760⟩,⟨⟨(R u15 Z759 15),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2016,(R Z6255 u98 98),Z2016,Z2016⟩,⟨(R u122 Z2992 122),(R (R Z7254 u98 98) u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨Z174,(R Z4560 u36 36),Z174,Z174⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5378 u36 36) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2318,Z6660,Z2318,Z2318⟩,⟨(R u63 Z3239 63),Z7680,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z406,(R Z4866 u36 36),Z406,Z406⟩,⟨Z1397,(R Z5780 u36 36),Z1397,Z1397⟩,⟨(R u49 Z2509 49),(R Z6910 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3491⟩,⟨⟨Z671,(R Z5043 u76 76),Z671,Z671⟩,⟨Z1809,Z6078,Z1809,Z1809⟩,⟨Z2768,(R Z7115 u116 116),Z2768,Z2768⟩,Z3826⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5231 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2046 38),Z6342,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3045 127),(R Z7300 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4194 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25000 ok25000)
