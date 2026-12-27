import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s26347 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 981891933365026870) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 6715398561528040243240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248672278) (lf 81370236289044) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227619420) (lf 882786895388868628) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1946296333) (lf 6198808649475800924176) (lf 1946296333) (lf 1946296333)) (node (lf 466985) (lf 7896161322331974303790) (lf 466985) (lf 466985)) (node (lf 123709890928797) (lf 97862910869554) (lf 123709890928797) (lf 123709890928797)) (node (lf 3211529) (lf 107757508788266) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 8855401004873196158992) (lf 1237015) (lf 1237015)) (node (lf 98531217821732469624815622) (lf 1117012562409111624) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 127550328922192) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342663) (lf 945857082321141816) (lf 3342663) (lf 3342663))) (node (node (lf 1826977) (lf 1008922871206674456) (lf 1826977) (lf 1826977)) (node (lf 62127843434513) (lf 74773166374920) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389599349) (lf 9002902895471056437256) (lf 8389599349) (lf 8389599349)) (lf 3539327))) (node (node (node (lf 4630618117) (lf 117660831105096) (lf 4630618117) (lf 4630618117)) (node (lf 7583703057) (lf 954855485617012776) (lf 7583703057) (lf 7583703057)) (node (lf 16644833494) (lf 860285396503117862) (lf 16644833494) (lf 16644833494)) (node (lf 1007735) (lf 990873288056471572) (lf 1007735) (lf 1007735))) (node (node (lf 13892968591) (lf 8043537100045640073232) (lf 13892968591) (lf 13892968591)) (node (lf 33539064487979) (lf 9298276001523035996206) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 1044940129259290680) (lf 1827031) (lf 1827031)) (node (lf 3522841) (lf 127550328635440) (lf 3522841) (lf 3522841))) (node (node (lf 10330428896601853558792) (lf 1080949679992307736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 44535120437257) (lf 8855419053356566134862) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925323) (lf 7231790284410349322248) (lf 1925323) (lf 1925323)) (node (lf 3473751) (lf 127550328799292) (lf 3473751) (lf 3473751))) (node (node (lf 6509830169) (lf 7600815248872875294748) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020456222141603906) (lf 1044940126038065160) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 828753594659684364) (lf 7986667575) (lf 7986667575)) (lf 107212852920344))) (node (node (node (lf 13355786375) (lf 1080980471888609364) (lf 13355786375) (lf 13355786375)) (node (lf 4094058517) (lf 9298122875837170237480) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956933029675210) (lf 105015708942378) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 1098959680724140052) (lf 2023647) (lf 2023647))) (node (node (lf 9731948680) (lf 7822239221555506102288) (lf 9731948680) (lf 9731948680)) (node (lf 1024061) (lf 9150666024534118629430) (lf 1024061) (lf 1024061)) (node (lf 106994141370981130044981282) (lf 134155384815676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 120952453726256) (lf 3162411) (lf 3162411))) (node (node (lf 14698373275) (lf 927837185984806936) (lf 14698373275) (lf 14698373275)) (node (lf 5436432397) (lf 9298239993616737894484) (lf 5436432397) (lf 5436432397)) (node (lf 16040943823) (lf 1044909887320309768) (lf 16040943823) (lf 16040943823)) (node (lf 3162467) (lf 8560235113882099269700) (lf 3162467) (lf 3162467))) (node (node (lf 100617059377319) (lf 8264961085922410414108) (lf 100617059377319) (lf 100617059377319)) (node (lf 1744981) (lf 12818284556) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259417144) (lf 909828284765110284) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 107212853280796))) (node (node (node (lf 92918464454789) (lf 1135039060579942512) (lf 92918464454789) (lf 92918464454789)) (node (lf 135802102669491) (lf 8264979110216524578862) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 108858027065392) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056865) (lf 828753596270444582) (lf 1056865) (lf 1056865))) (node (node (lf 14161436819) (lf 1116971880478736400) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 1008919572671742024) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 108858027147334) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 1044936275599523896) (lf 3350935) (lf 3350935))) (node (node (lf 120956816408724) (lf 113254932742168) (lf 120956816408724) (lf 120956816408724)) (node (lf 131405532717199) (lf 105013293342740) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 8560117987306438590472) (lf 7852679251) (lf 7852679251)) (node (lf 3424633) (lf 9003002010946742485066) (lf 3424633) (lf 3424633))) (node (node (lf 57728185999399) (lf 8855364982673246896156) (lf 57728185999399) (lf 57728185999399)) (node (lf 134705007206611) (lf 122610311200780) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056315) (lf 1098989367538040844) (lf 2056315) (lf 2056315)) (lf 878301994572759086)))) (node (node (node (node (lf 1597573) (lf 1135014320695902262) (lf 1597573) (lf 1597573)) (node (lf 61026184060971) (lf 8855220874082240544808) (lf 61026184060971) (lf 61026184060971)) (node (lf 14430134423) (lf 1004410478975811604) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025498824769596) (lf 1044916484390125588) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 5301739535) (lf 7600761199080276983824) (lf 5301739535) (lf 5301739535)) (node (lf 8120639513) (lf 9150539919346505515054) (lf 8120639513) (lf 8120639513)) (node (lf 1008927827197329564) (lf 105015708975160) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178765) (lf 134148203872298) (lf 3178765) (lf 3178765))) (node (node (lf 5838921751) (lf 8855419019271705673744) (lf 5838921751) (lf 5838921751)) (node (lf 1035945575865442498) (lf 1117024657037197384) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506789404841) (lf 1099000918718709842) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440975) (lf 9002956965054864048184) (lf 3440975) (lf 3440975))) (node (node (lf 1826971) (lf 1008923970718318616) (lf 1826971) (lf 1826971)) (node (lf 7584096337) (lf 1004400582565707784) (lf 7584096337) (lf 7584096337)) (node (lf 139104933028083) (lf 990866690986868744) (lf 139104933028083) (lf 139104933028083)) (lf 878297594512916496))) (node (node (node (lf 13221568645) (lf 136352529055816) (lf 13221568645) (lf 13221568645)) (node (lf 63225878437907) (lf 1116985074618269736) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398278171) (lf 122606687060006) (lf 51133398278171) (lf 51133398278171)) (node (lf 974943) (lf 882786896194338836) (lf 974943) (lf 974943))) (node (node (lf 26939175854089) (lf 9297915697060171284496) (lf 26939175854089) (lf 26939175854089)) (node (lf 104466155454618) (lf 981884780365283382) (lf 104466155454618) (lf 104466155454618)) (node (lf 12986944728738600452128) (lf 107764957872188) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490077) (lf 107757508788272) (lf 3490077) (lf 3490077))) (node (node (lf 3959660571) (lf 837761893560287256) (lf 3959660571) (lf 3959660571)) (node (lf 6107553867) (lf 9298167932724164952142) (lf 6107553867) (lf 6107553867)) (node (lf 1974507) (lf 8559955857719852957704) (lf 1974507) (lf 1974507)) (node (lf 3391835) (lf 8117459212916736180292) (lf 3391835) (lf 3391835))) (node (node (lf 10805813393) (lf 8264898035527627112476) (lf 10805813393) (lf 10805813393)) (node (lf 120410953392339) (lf 81370235961356) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 5369053196) (lf 16712130743) (lf 16712130743)) (lf 107214866432024))) (node (node (node (lf 13355901063) (lf 1008923977362178134) (lf 13355901063) (lf 13355901063)) (node (lf 7852236857) (lf 9298140890235679752232) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956382669815962) (lf 107758515421226) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1827007) (lf 9003001981259928535060) (lf 1827007) (lf 1827007))) (node (node (lf 1204243) (lf 7600896307069098344464) (lf 1204243) (lf 1204243)) (node (lf 1564855) (lf 1080966172667084858) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 909834883244310596) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 1098993765584617520) (lf 3244337) (lf 3244337))) (node (node (lf 51131384569877) (lf 1080959575597105176) (lf 51131384569877) (lf 51131384569877)) (node (lf 6241787973) (lf 9298140915524447191126) (lf 6241787973) (lf 6241787973)) (node (lf 16040714415) (lf 891787497708060680) (lf 16040714415) (lf 16040714415)) (node (lf 3211625) (lf 9003056050843736145988) (lf 3211625) (lf 3211625))) (node (node (lf 100617059360903) (lf 8855274910680699322396) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327135158341) (lf 122608700391436) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 1098979471933243404) (lf 136905775554745) (lf 136905775554745)) (lf 981891931620196380))) (node (node (node (lf 92368641532038) (lf 783705503086870544) (lf 92368641532038) (lf 92368641532038)) (node (lf 9076653869361651925142) (lf 927837185985019950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 127550328922160) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018097) (lf 882796791798988838) (lf 17249018097) (lf 17249018097))) (node (node (lf 46731190542357) (lf 8265069165716397735952) (lf 46731190542357) (lf 46731190542357)) (node (lf 1728707) (lf 981901273039798344) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1044943972181205062) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 882806687403638840) (lf 3473729) (lf 3473729))) (node (node (lf 270351) (lf 123151745351704) (lf 270351) (lf 270351)) (node (lf 1071978770998050958) (lf 12818571324) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 1044909887320457224) (lf 16846332147) (lf 16846332147)) (node (lf 3187075) (lf 1044956066809086032) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999369) (lf 8855392004271011168284) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832804037) (lf 134153237331980) (lf 14832804037) (lf 14832804037)) (node (lf 16980599027) (lf 134148203872268) (lf 16980599027) (lf 16980599027)) (lf 954870335063883822)))) (node (node (node (node (lf 1204363) (lf 963877535123947578) (lf 1204363) (lf 1204363)) (node (lf 130854635823246) (lf 7822239234749645635624) (lf 130854635823246) (lf 130854635823246)) (node (lf 15101255893) (lf 81370236452884) (lf 15101255893) (lf 15101255893)) (node (lf 17249050869) (lf 7231952420594004721684) (lf 17249050869) (lf 17249050869))) (node (node (lf 9731956875) (lf 8855139796094808195088) (lf 9731956875) (lf 9731956875)) (node (lf 66524279021593) (lf 8265123225404600696878) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232471708) (lf 1004410481391730744) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3457297) (lf 891813885987192880) (lf 3457297) (lf 3457297))) (node (node (lf 14429642887) (lf 9150593946049359642640) (lf 14429642887) (lf 14429642887)) (node (lf 8486466157489704943750) (lf 8043735292514105196622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465768) (lf 74770012012552) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3342673) (lf 990899676335603772) (lf 3342673) (lf 3342673))) (node (node (lf 1826959) (lf 1080983764853276696) (lf 1826959) (lf 1826959)) (node (lf 53331750363153) (lf 122604673794056) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135043461982863572) (lf 9003056017858387312648) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 927848735286345744))) (node (node (node (lf 1006706695) (lf 981897981551394894) (lf 1006706695) (lf 1006706695)) (node (lf 102266796662930) (lf 8043735271623384268840) (lf 102266796662930) (lf 102266796662930)) (node (lf 104576584825608357357961242) (lf 1004411579695415334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 9002893894868871446548) (lf 2105583) (lf 2105583))) (node (node (lf 44533509398537) (lf 7822203192758487072784) (lf 44533509398537) (lf 44533509398537)) (node (lf 1126004372998078618) (lf 7896134305132256542774) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821469) (lf 122608834625596) (lf 17248821469) (lf 17248821469)) (node (lf 3440927) (lf 1098986069003108400) (lf 3440927) (lf 3440927))) (node (node (lf 10537361555) (lf 981877083783626776) (lf 10537361555) (lf 10537361555)) (node (lf 120410416439435) (lf 8265105231896812109908) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 8117477227315245695044) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 6862972507520915324956) (lf 319523) (lf 319523)) (node (lf 133605361377491) (lf 12818137100) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 111055640854540) (lf 16577781943) (lf 16577781943)) (lf 117660831105048))) (node (node (node (lf 40133852209159) (lf 1008926176385433690) (lf 40133852209159) (lf 40133852209159)) (node (lf 1387172460931514388) (lf 9150666016837537234984) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 53332555816989) (lf 105015306240048) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 91263492030502) (lf 8658067569) (lf 8658067569))) (node (node (lf 10134659219) (lf 8855274904083629555728) (lf 10134659219) (lf 10134659219)) (node (lf 8657510449) (lf 9298140900131284402234) (lf 8657510449) (lf 8657510449)) (node (lf 7852597349) (lf 990899676537126980) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 828760193340211250) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663780156267462668) (lf 927841584031383576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1495245659191148556) (lf 9298239994716249522262) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 13577380161132323209296) (lf 1098953083654111240) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3441009) (lf 1098987168514834502) (lf 3441009) (lf 3441009))) (node (node (lf 1035923583082487942) (lf 963856087936204828) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51132995510293) (lf 111057050353676) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018101) (lf 107757508788236) (lf 17249018101) (lf 17249018101)) (lf 1135014318951071772))) (node (node (node (lf 2885787659) (lf 927820693310210064) (lf 2885787659) (lf 2885787659)) (node (lf 466999) (lf 1008901980485648430) (lf 466999) (lf 466999)) (node (lf 8389369885) (lf 105015306321970) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 909818389563260966) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670547) (lf 7896161305839299887120) (lf 117108525670547) (lf 117108525670547)) (node (lf 14228693186) (lf 1135023662652096584) (lf 14228693186) (lf 14228693186)) (node (lf 15503777959) (lf 122609103142986) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 9002893914660080746552) (lf 3178821) (lf 3178821))) (node (node (lf 778267) (lf 954876376337989656) (lf 778267) (lf 778267)) (node (lf 6510223439) (lf 105012487356424) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 8117450172732132589576) (lf 16577880243) (lf 16577880243)) (lf 3416479)) (node (node (lf 101716168335497) (lf 8855401011470265925660) (lf 101716168335497) (lf 101716168335497)) (node (lf 14295802005) (lf 1004393986301149204) (lf 14295802005) (lf 14295802005)) (node (lf 16846315739) (lf 747678907372978196) (lf 16846315739) (lf 16846315739)) (lf 1080971124630487086)))) (node (node (node (node (lf 872488965) (lf 1116999922454822970) (lf 872488965) (lf 872488965)) (node (lf 7583703087) (lf 8264979106917989695528) (lf 7583703087) (lf 7583703087)) (node (lf 136354475983060) (lf 1044940126843371540) (lf 136354475983060) (lf 136354475983060)) (node (lf 1153060609606975708) (lf 9002839851673342902292) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11745222795) (lf 6715371526736136437776) (lf 11745222795) (lf 11745222795)) (node (lf 136351858475176) (lf 9150593962542034059310) (lf 136351858475176) (lf 136351858475176)) (node (lf 778327) (lf 909832140437930040) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 1098979471933243440) (lf 3326229) (lf 3326229))) (node (node (lf 18143619751945) (lf 9298275985030361579536) (lf 18143619751945) (lf 18143619751945)) (node (lf 57729796874311) (lf 8855401038958056620110) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 74772159496200) (lf 1925227) (lf 1925227)) (node (lf 3490133) (lf 1044943972181000252) (lf 3490133) (lf 3490133))) (node (node (lf 270365) (lf 1117024657037197336) (lf 270365) (lf 270365)) (node (lf 1728595) (lf 891817738707189768) (lf 1728595) (lf 1728595)) (node (lf 138555110105300) (lf 882786895388639244) (lf 138555110105300) (lf 138555110105300)) (lf 1008913528579162128))) (node (node (node (lf 4765048839) (lf 1135020368882270286) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376620322962) (lf 9298113868637915480104) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003542139083) (lf 1004418176765280294) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 7748542319452104507412) (lf 2056431) (lf 2056431))) (node (node (lf 82209907429036952849072136) (lf 8855220860888101011472) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 8265123229802647207990) (lf 4094124061) (lf 4094124061)) (node (lf 942183) (lf 122609640030268) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 111056043720752) (lf 3211559) (lf 3211559))) (node (node (lf 12550627475) (lf 1134999473395925016) (lf 12550627475) (lf 12550627475)) (node (lf 1053962173196812426) (lf 9150566961834990714964) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194347) (lf 9002758780282980319240) (lf 16175194347) (lf 16175194347)) (node (lf 3473761) (lf 990899676335702084) (lf 3473761) (lf 3473761))) (node (node (lf 1376388) (lf 8855220867485170778140) (lf 1376388) (lf 1376388)) (node (lf 8043744303020015894674) (lf 105015306240012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515496) (lf 127550328537100) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 136352529055768))) (node (node (node (lf 79791760605864921497911300) (lf 1080987068958376032) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11437512781245968695334) (lf 819750794525327406) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8389369947) (lf 12818284592) (lf 8389369947) (lf 8389369947)) (node (lf 8658034785) (lf 1044926379994775590) (lf 8658034785) (lf 8658034785))) (node (node (lf 12013723795) (lf 963849490866438160) (lf 12013723795) (lf 12013723795)) (node (lf 1441222253261226016) (lf 9298239979323086733370) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7986815079) (lf 1098986074036666436) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 882806686598266936) (lf 3391803) (lf 3391803))) (node (node (lf 87971467575444) (lf 1080963973643681816) (lf 87971467575444) (lf 87971467575444)) (node (lf 100949364644900102929465358) (lf 9150666044325327929434) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194345) (lf 7305739390291907379208) (lf 16175194345) (lf 16175194345)) (node (lf 3277173) (lf 1044946171204337738) (lf 3277173) (lf 3277173))) (node (node (lf 31339370061863) (lf 1134992876326420508) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832804051) (lf 115461539381260) (lf 14832804051) (lf 14832804051)) (node (lf 17249018089) (lf 1098987168514752524) (lf 17249018089) (lf 17249018089)) (lf 963877533915988008))) (node (node (node (lf 13624270987) (lf 1008885487810838544) (lf 13624270987) (lf 13624270987)) (node (lf 3825655849) (lf 7822347324439237607470) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766869) (lf 891817741525762098) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293443) (lf 101159096746026) (lf 3293443) (lf 3293443))) (node (node (lf 116558702747794) (lf 9150539902853831098384) (lf 116558702747794) (lf 116558702747794)) (node (lf 47834058006599) (lf 1117010363385823304) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 1099000918181838922) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342661) (lf 9002902921859335503928) (lf 3342661) (lf 3342661))) (node (node (lf 1319067) (lf 1080977167783411736) (lf 1319067) (lf 1319067)) (node (lf 62127843434569) (lf 1004384089891045384) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224480056519836713138) (lf 891787498379329544) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3359103)) (node (node (lf 15637749897) (lf 9150593952646429409308) (lf 15637749897) (lf 15637749897)) (node (lf 134705007206549) (lf 860288693830090772) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846119099) (lf 81369229508628) (lf 16846119099) (lf 16846119099)) (lf 107214598111286))))) (node (node (node (node (node (lf 1106053) (lf 1008913531129298998) (lf 1106053) (lf 1106053)) (node (lf 10994736881380117200906) (lf 783718698971414568) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248573974) (lf 122605479100436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227619388) (lf 81369229557780) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 9887580933094851559428) (lf 6420169578360718196752) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 466969) (lf 8043735274921919152174) (lf 466969) (lf 466969)) (node (lf 139103322218653) (lf 1004418177570586674) (lf 139103322218653) (lf 139103322218653)) (node (lf 3227913) (lf 1044942872669356074) (lf 3227913) (lf 3227913))) (node (node (lf 1677910035) (lf 9150548910053085855760) (lf 1677910035) (lf 1677910035)) (node (lf 127008023109831) (lf 1080987063388209224) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751456828358694338600) (lf 127558314950736) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490125) (lf 990893079265935416) (lf 3490125) (lf 3490125))) (node (node (lf 1269911) (lf 1080980466318344216) (lf 1269911) (lf 1269911)) (node (lf 6510223433) (lf 105012487651336) (lf 6510223433) (lf 6510223433)) (node (lf 8121131093) (lf 909801896888844296) (lf 8121131093) (lf 8121131093)) (lf 107212047581200))) (node (node (node (lf 4630683653) (lf 119859854393416) (lf 4630683653) (lf 4630683653)) (node (lf 11216124826914795094032) (lf 981877083783888936) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16644833492) (lf 1004400584578973734) (lf 16644833492) (lf 16644833492)) (node (lf 1007727) (lf 1098959680723976212) (lf 1007727) (lf 1007727))) (node (node (lf 7600842263877932630150) (lf 8264898028930557345808) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11585104750433446281242) (lf 8855274924974350483510) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1827023) (lf 1044936275599810616) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 134148203708464) (lf 3375389) (lf 3375389))) (node (node (lf 10330428900450345598984) (lf 1116978477548142616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 57729259970569) (lf 9150566958536455831630) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 7305577260705321746440) (lf 16040943819) (lf 16040943819)) (node (lf 3490135) (lf 134148203872316) (lf 3490135) (lf 3490135))) (node (node (lf 270353) (lf 7822176177757792567324) (lf 270353) (lf 270353)) (node (lf 102157552558725185994768402) (lf 1044909887320743944) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130803) (lf 882796790993436684) (lf 16712130803) (lf 16712130803)) (lf 107213658325016))) (node (node (node (lf 11208351879) (lf 1117009268907638868) (lf 11208351879) (lf 11208351879)) (node (lf 7852236851) (lf 8265123222106065813544) (lf 7852236851) (lf 7852236851)) (node (lf 8191345281055680184474) (lf 12818284586) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 8117513229723985657876) (lf 2023615) (lf 2023615))) (node (node (lf 10738606222) (lf 8855256889685120040976) (lf 10738606222) (lf 10738606222)) (node (lf 8389107741) (lf 927843783054786618) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 891820491177246788) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 127550328799280) (lf 3195179) (lf 3195179))) (node (node (lf 8043618171440365453450) (lf 954858784151683096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6241738821) (lf 8265123247394833252438) (lf 6241738821) (lf 6241738821)) (node (lf 16040943791) (lf 828737101985349640) (lf 16040943791) (lf 16040943791)) (node (lf 3309923) (lf 9002956971651933814852) (lf 3309923) (lf 3309923))) (node (node (lf 127005338443943) (lf 8855256896282189807644) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995625029) (lf 14965768204) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710125199416) (lf 101160438923276) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 927848736091652124))) (node (node (node (lf 756683911430455428) (lf 1135043458626453624) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 135801968418983) (lf 8855274920576303972398) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 12818448432) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050873) (lf 8560118003799113007142) (lf 17249050873) (lf 17249050873))) (node (node (lf 1220629) (lf 1134986279256653840) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 1080977167783411784) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1004418178912763974) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 1098979471933276216) (lf 3375425) (lf 3375425))) (node (node (lf 120957017759892) (lf 116553870278680) (lf 120957017759892) (lf 120957017759892)) (node (lf 131405532684431) (lf 12818571306) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 9002839845076273135624) (lf 7852679219) (lf 7852679219)) (node (lf 3449251) (lf 990907372917112912) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241161) (lf 9150512887853136592924) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330785941) (lf 127556167467020) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 115454224498700) (lf 8389615707) (lf 8389615707)) (lf 878304193596047406)))) (node (node (node (node (lf 1138823) (lf 107214866546746) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 9150368779262130241576) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650887) (lf 891794096455729172) (lf 16577650887) (lf 16577650887)) (node (lf 16980599029) (lf 1098959680723877908) (lf 16980599029) (lf 16980599029))) (node (node (lf 5301723147) (lf 7822122127965194256400) (lf 5301723147) (lf 5301723147)) (node (lf 3825541145) (lf 9298113871936450363438) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 122607895019576) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3195149) (lf 97861903990832) (lf 3195149) (lf 3195149))) (node (node (lf 12282159251) (lf 9150566924451595370512) (lf 12282159251) (lf 12282159251)) (node (lf 963883583311200390) (lf 1135039055815114824) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835915945) (lf 1044956066809110620) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457359) (lf 8560280143281303289912) (lf 3457359) (lf 3457359))) (node (node (lf 1237135) (lf 1080981565829988376) (lf 1237135) (lf 1237135)) (node (lf 6510223377) (lf 860288693024784392) (lf 6510223377) (lf 6510223377)) (node (lf 136905641320661) (lf 1044909887320621064) (lf 136905641320661) (lf 136905641320661)) (lf 819734300642795536))) (node (node (node (lf 1220741) (lf 138551552344136) (lf 1220741) (lf 1220741)) (node (lf 133603213631667) (lf 1134999473396187176) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694859) (lf 882810541465698342) (lf 67626072694859) (lf 67626072694859)) (node (lf 14093889000144529899614) (lf 7748515297854340235284) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 26939175837705) (lf 6715398548333900709904) (lf 26939175837705) (lf 26939175837705)) (node (lf 137451705688242) (lf 1008906378532159542) (lf 137451705688242) (lf 137451705688242)) (node (lf 12987084341976450695200) (lf 107758515421244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522845) (lf 945863679390810160) (lf 3522845) (lf 3522845))) (node (node (lf 6107144219) (lf 92363808899096) (lf 6107144219) (lf 6107144219)) (node (lf 5302214667) (lf 9150666037728258162766) (lf 5302214667) (lf 5302214667)) (node (lf 2072811) (lf 9002677715489687502856) (lf 2072811) (lf 2072811)) (node (lf 3440987) (lf 8560181070686570725444) (lf 3440987) (lf 3440987))) (node (node (lf 15100813469) (lf 8855193845887406506012) (lf 15100813469) (lf 15100813469)) (node (lf 133605092925651) (lf 122605478772748) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 101158828245004) (lf 16577880279) (lf 16577880279)) (lf 13086818328))) (node (node (node (lf 13356032135) (lf 1080981571400237142) (lf 13356032135) (lf 13356032135)) (node (lf 7852204053) (lf 8855446054063609479208) (lf 7852204053) (lf 7852204053)) (node (lf 1810525) (lf 122608834625578) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 9003056024455457079316) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3422724115) (lf 7822257235954015617040) (lf 3422724115) (lf 3422724115)) (node (lf 1564847) (lf 1135009369000837178) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 1004413780731969604) (lf 1925315) (lf 1925315)) (node (lf 3326257) (lf 1098999263142838320) (lf 3326257) (lf 3326257))) (node (node (lf 85835946946058649289785356) (lf 1116988373152940056) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5436383245) (lf 8855446079352376918102) (lf 5436383245) (lf 5436383245)) (node (lf 8855513644349823500462) (lf 74772159791112) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309929) (lf 909835981749305414) (lf 3309929) (lf 3309929))) (node (node (lf 127005875364007) (lf 9297996768450533867548) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734814781461) (lf 108858027065356) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130793) (lf 107756703416332) (lf 16712130793) (lf 16712130793)) (lf 1008913529384468508))) (node (node (node (lf 92368641532036) (lf 819734300642705424) (lf 92368641532036) (lf 92368641532036)) (node (lf 9076653869361651826838) (lf 954858784151896110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 134155384815664) (lf 8389369941) (lf 8389369941)) (node (lf 17249018081) (lf 7748515307749944885286) (lf 17249018081) (lf 17249018081))) (node (node (lf 5704458261) (lf 8855364976076177129488) (lf 5704458261) (lf 5704458261)) (node (lf 1613893) (lf 1008922871206674504) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1099000917913403462) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 7748515317645549535288) (lf 3506497) (lf 3506497))) (node (node (lf 778273) (lf 131948912115736) (lf 778273) (lf 778273)) (node (lf 1071978770998018190) (lf 107764958093380) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 7305793433487435923464) (lf 16443662547) (lf 16443662547)) (node (lf 3219847) (lf 1099005860212703312) (lf 3219847) (lf 3219847))) (node (node (lf 12416524455) (lf 9298113862040845713436) (lf 12416524455) (lf 12416524455)) (node (lf 16443482325) (lf 134148203995148) (lf 16443482325) (lf 16443482325)) (node (lf 16980599019) (lf 1098993765584617484) (lf 16980599019) (lf 16980599019)) (lf 963877534318641198)))) (node (node (node (node (lf 1597587) (lf 981891933633462330) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 9150404808059149271080) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711868629) (lf 945837291984273428) (lf 16711868629) (lf 16711868629)) (node (lf 141304224719069) (lf 7453313349478921994260) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9731956871) (lf 9150287701274697891856) (lf 9731956871) (lf 9731956871)) (node (lf 136901614297257) (lf 9150566940944269787182) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826911) (lf 891817741928415288) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 909828284765110320) (lf 3490065) (lf 3490065))) (node (node (lf 14429905047) (lf 9298167898639304491024) (lf 14429905047) (lf 14429905047)) (node (lf 44535120453701) (lf 8265096221399022469198) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957033582760) (lf 828737101985054728) (lf 131957033582760) (lf 131957033582760)) (node (lf 3162451) (lf 1044942872669356092) (lf 3162451) (lf 3162451))) (node (node (lf 8191210140627507527822) (lf 1080987063388209176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62127843385361) (lf 882810539452432392) (lf 62127843385361) (lf 62127843385361)) (node (lf 138555110105330) (lf 81367081844748) (lf 138555110105330) (lf 138555110105330)) (lf 954870333050617872))) (node (node (node (lf 1543577607) (lf 1008919579315667022) (lf 1543577607) (lf 1543577607)) (node (lf 133053390700723) (lf 8265096200508301541416) (lf 133053390700723) (lf 133053390700723)) (node (lf 104576584825608357357895706) (lf 1004413778718703654) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 891794095449096212) (lf 2105567) (lf 2105567))) (node (node (lf 82209907356971112272592904) (lf 7895990169053459496976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 499771) (lf 8265069186607118663734) (lf 499771) (lf 499771)) (node (lf 15101304993) (lf 122609103093820) (lf 15101304993) (lf 15101304993)) (node (lf 3490079) (lf 108857020432432) (lf 3490079) (lf 3490079))) (node (node (lf 10537361547) (lf 1008898681950502936) (lf 10537361547) (lf 10537361547)) (node (lf 1053962173398212802) (lf 8855401042256591503444) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 7305658325498614562824) (lf 7584211023) (lf 7584211023)) (node (lf 3375457) (lf 8560199085085080240196) (lf 3375457) (lf 3375457))) (node (node (lf 352291) (lf 783712101901647900) (lf 352291) (lf 352291)) (node (lf 133605092909203) (lf 12818186252) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 5369102348) (lf 16577650871) (lf 16577650871)) (lf 119859854393368))) (node (node (node (lf 22541666230281) (lf 1080983770423492698) (lf 22541666230281) (lf 22541666230281)) (node (lf 1499191) (lf 9298239969427482083368) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 122607492284464) (lf 6241869909) (lf 6241869909)) (node (lf 8658067553) (lf 882796790993518630) (lf 8658067553) (lf 8658067553))) (node (node (lf 10403094675) (lf 9297996761853464100880) (lf 10403094675) (lf 10403094675)) (node (lf 1441222253529727024) (lf 8855446063959214129210) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 7047258181) (lf 1004423676336767044) (lf 7047258181) (lf 7047258181)) (node (lf 3506487) (lf 882803388063383602) (lf 3506487) (lf 3506487))) (node (node (lf 85837127663781805736230924) (lf 954863182198259736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1695823) (lf 8855446081551400173658) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209264) (lf 8560090965708674318344) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3457393) (lf 9003056051943247773766) (lf 3457393) (lf 3457393))) (node (node (lf 1035927981128999046) (lf 1008892084880998428) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 64327672045589) (lf 122609103093772) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114409) (lf 945863679390810124) (lf 16712114409) (lf 16712114409)) (lf 107213658587176))) (node (node (node (lf 5033271307) (lf 954842291477086224) (lf 5033271307) (lf 5033271307)) (node (lf 3825655849) (lf 1080959575597318190) (lf 3825655849) (lf 3825655849)) (node (lf 123709890978005) (lf 122607492366386) (lf 123709890978005) (lf 123709890978005)) (node (lf 3187075) (lf 9002956955159259398182) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 8043735258429244735504) (lf 117108525670533) (lf 117108525670533)) (node (lf 13222035588) (lf 981902372551442504) (lf 13222035588) (lf 13222035588)) (node (lf 9076870068535266164902) (lf 1004423676739420234) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 891813886658396216) (lf 3195205) (lf 3195205))) (node (node (lf 188431) (lf 963883575726948376) (lf 188431) (lf 188431)) (node (lf 7583965263) (lf 74773166129160) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 8560172030501967134728) (lf 16846315731) (lf 16846315731)) (lf 3441021)) (node (node (lf 128104447402121) (lf 8265123215508996046876) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443416725) (lf 105013292957716) (lf 16443416725) (lf 16443416725)) (node (lf 16846315707) (lf 7748380189865518874644) (lf 16846315707) (lf 16846315707)) (lf 1116999921649516590)))) (node (node (node (node (lf 1409359877) (lf 1135014320964337722) (lf 1409359877) (lf 1409359877)) (node (lf 62125695688721) (lf 9150422822457658785832) (lf 62125695688721) (lf 62125695688721)) (node (lf 15034138836) (lf 1044916484390510612) (lf 15034138836) (lf 15034138836)) (node (lf 1056891) (lf 882786895388966932) (lf 1056891) (lf 1056891))) (node (node (lf 13892706443) (lf 6862945479326081286160) (lf 13892706443) (lf 13892706443)) (node (lf 136351858475176) (lf 9298167915131978907694) (lf 136351858475176) (lf 136351858475176)) (node (lf 778319) (lf 105015709139000) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 107756703416368) (lf 3375385) (lf 3375385))) (node (node (lf 31337759285257) (lf 756690501989793816) (lf 31337759285257) (lf 31337759285257)) (node (lf 44535120453641) (lf 9150548944137946316878) (lf 44535120453641) (lf 44535120453641)) (node (lf 7181262891) (lf 990866690986311688) (lf 7181262891) (lf 7181262891)) (node (lf 3359063) (lf 111056043720764) (lf 3359063) (lf 3359063))) (node (node (lf 6509830173) (lf 1135039055815114776) (lf 6509830173) (lf 6509830173)) (node (lf 50033618231379) (lf 891787499385962504) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 945837291111350284) (lf 2023543) (lf 2023543)) (lf 1080971122617221136))) (node (node (node (lf 9597689991) (lf 963886881576763476) (lf 9597689991) (lf 9597689991)) (node (lf 4094107699) (lf 8265105207707556298792) (lf 4094107699) (lf 4094107699)) (node (lf 121510733373595) (lf 1004423674323501094) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056415) (lf 9002920916466635718676) (lf 2056415) (lf 2056415))) (node (node (lf 82209907429036952849055752) (lf 9150368766067990708240) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 8855446061760190873654) (lf 8389107771) (lf 8389107771)) (node (lf 843843) (lf 120952655151164) (lf 843843) (lf 843843)) (node (lf 3227943) (lf 945866977925742640) (lf 3227943) (lf 3227943))) (node (node (lf 14698111123) (lf 819750793317302296) (lf 14698111123) (lf 14698111123)) (node (lf 8634058124478159274122) (lf 8855446078252865290324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 828737101985300488) (lf 16175194343) (lf 16175194343)) (node (lf 3490145) (lf 1044942872669454404) (lf 3490145) (lf 3490145))) (node (node (lf 1368103) (lf 9150368772665060474908) (lf 1368103) (lf 1368103)) (node (lf 8929188018558074372242) (lf 122607492284428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 113643749955258445950943288) (lf 134148203610124) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 138551552344088))) (node (node (node (lf 79791760605869319544422404) (lf 1117015865977405536) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11437512781245968695318) (lf 8855256906177794457646) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6241869853) (lf 107764957872176) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 1098969576328527910) (lf 1056889) (lf 1056889))) (node (node (lf 14161207443) (lf 981863889644355600) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 954876376337989704) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1098986069003329604) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 891813885987225656) (lf 3440955) (lf 3440955))) (node (node (lf 990879889489084564) (lf 1116992771199516696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 100949364644900102929432590) (lf 9150666047623862812768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248952553) (lf 828737103596027912) (lf 17248952553) (lf 17248952553)) (node (lf 3252619) (lf 1098989367538090058) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663433) (lf 7896134290838605381660) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916741) (lf 115455096930316) (lf 14295916741) (lf 14295916741)) (node (lf 17249018041) (lf 111056043720716) (lf 17249018041) (lf 17249018041)) (lf 1080971124227833896))) (node (node (node (lf 13624369291) (lf 1080943082922508304) (lf 13624369291) (lf 13624369291)) (node (lf 3825655833) (lf 8265069182209072152622) (lf 3825655833) (lf 3825655833)) (node (lf 121510733455517) (lf 1004411580500721714) (lf 121510733455517) (lf 121510733455517)) (node (lf 3350935) (lf 882806686598234154) (lf 3350935) (lf 3350935))) (node (node (lf 116558232961156) (lf 9298113855443775946768) (lf 116558232961156) (lf 116558232961156)) (node (lf 47834057990151) (lf 1135024762163740744) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642281) (lf 115455096930384) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 909828285167910968) (lf 3162439) (lf 3162439))) (node (node (lf 1319063) (lf 1117005965339246616) (lf 1319063) (lf 1319063)) (node (lf 44535523123217) (lf 747672311309844488) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 7748524298456525225992) (lf 2007157) (lf 2007157)) (lf 3383707)) (node (node (lf 128105521160329) (lf 9298167905236374257692) (lf 128105521160329) (lf 128105521160329)) (node (lf 134704470204565) (lf 828743701672427540) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298289549712696230074) (lf 1098959680723828756) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 927848737836482614))))) (node (node (node (node (node (lf 1138821) (lf 1080971125167358006) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 7822203205952626606120) (lf 1433647) (lf 1433647)) (node (lf 14430134471) (lf 882810540257738772) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658288700) (lf 945837291111579668) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1171471) (lf 6862891436130552741904) (lf 1171471) (lf 1171471)) (node (lf 991289) (lf 8265096203806836424750) (lf 991289) (lf 991289)) (node (lf 139103053717661) (lf 1044940128856637490) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293449) (lf 115454224498730) (lf 3293449) (lf 3293449))) (node (node (lf 3691192343) (lf 9298122862643030704144) (lf 3691192343) (lf 3691192343)) (node (lf 118211393151111) (lf 1117015860944044104) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205353373736) (lf 134148203995216) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359055) (lf 1044936275599687736) (lf 3359055) (lf 3359055))) (node (node (lf 1269903) (lf 1117009263874179096) (lf 1269903) (lf 1269903)) (node (lf 7583965257) (lf 74773166424072) (lf 7583965257) (lf 7583965257)) (node (lf 8389566549) (lf 8560199052099731406856) (lf 8389566549) (lf 8389566549)) (lf 878287698908119056))) (node (node (node (lf 10000343173) (lf 123158389325896) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 1008898681950765096) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1004403883113906214) (lf 1794139) (lf 1794139)) (node (lf 1007711) (lf 7305793440084505690132) (lf 1007711) (lf 1007711))) (node (node (lf 1187857) (lf 8855193839290336739344) (lf 1187857) (lf 1187857)) (node (lf 11585104750433446215706) (lf 954863182198407222) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1843297) (lf 1098983324787834936) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 891820483057057840) (lf 3391773) (lf 3391773))) (node (node (lf 10330428900450345582600) (lf 783718697226534936) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 57729796874249) (lf 8855446074954330406990) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250187) (lf 666607517010395144) (lf 16846250187) (lf 16846250187)) (node (lf 3539287) (lf 1098993765584617532) (lf 3539287) (lf 3539287))) (node (node (lf 6509830161) (lf 7895963154052764991516) (lf 6509830161) (lf 6509830161)) (node (lf 102158438002440724053245970) (lf 1099000913752653832) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 91264834125836) (lf 16712130791) (lf 16712130791)) (lf 107214061027352))) (node (node (node (lf 13355835527) (lf 1135023667417153620) (lf 13355835527) (lf 13355835527)) (node (lf 7852154901) (lf 8855419032465845207080) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956933029675162) (lf 14965768234) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 8560235087493820203028) (lf 1958111) (lf 1958111))) (node (node (lf 87970662170760) (lf 9150404794865009737744) (lf 87970662170760) (lf 87970662170760)) (node (lf 8389107741) (lf 963872580610621498) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 891820484734795844) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 134148203872304) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 981880382318559256) (lf 1286173) (lf 1286173)) (node (lf 5033730061) (lf 8855419057754612645974) (lf 5033730061) (lf 5033730061)) (node (lf 16040911055) (lf 74770817613832) (lf 16040911055) (lf 16040911055)) (node (lf 3342691) (lf 8560280149878373056580) (lf 3342691) (lf 3342691))) (node (node (lf 100616656707719) (lf 837755297430192156) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327672045651) (lf 107764957872140) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554793) (lf 990893079265738764) (lf 136905775554793) (lf 136905775554793)) (lf 954870333855924252))) (node (node (node (lf 79174032212100) (lf 702640708586242064) (lf 79174032212100) (lf 79174032212100)) (node (lf 7010591510958326464662) (lf 9150422825756193669166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 6375997488) (lf 8389402717) (lf 8389402717)) (node (lf 17249050865) (lf 1044926379994873894) (lf 17249050865) (lf 17249050865))) (node (node (lf 1677893651) (lf 7822347307946563190800) (lf 1677893651) (lf 1677893651)) (node (lf 1630403) (lf 1117005965339246664) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1004423676470984774) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 7305793459875714990136) (lf 3408193) (lf 3408193))) (node (node (lf 270363) (lf 117653516124184) (lf 270363) (lf 270363)) (node (lf 1071978770998051014) (lf 105015306608690) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 882780298319200264) (lf 7718199347) (lf 7718199347)) (node (lf 3506553) (lf 1044950569250865232) (lf 3506553) (lf 3506553))) (node (node (lf 31339370061833) (lf 9298086840443081441308) (lf 31339370061833) (lf 31339370061833)) (node (lf 134704470319301) (lf 127550328922124) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389615675) (lf 120952453726220) (lf 8389615675) (lf 8389615675)) (lf 107214061240366)))) (node (node (node (node (lf 1204359) (lf 927848738104918074) (lf 1204359) (lf 1204359)) (node (lf 104465350049934) (lf 9297942731852075089960) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430036119) (lf 1004411578487455764) (lf 14430036119) (lf 14430036119)) (node (lf 139105067245789) (lf 801722101559345172) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5301723143) (lf 7895909104260166680592) (lf 5301723143) (lf 5301723143)) (node (lf 8120639529) (lf 8265105211006091182126) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520860) (lf 882810542673657912) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3244301) (lf 101159096746032) (lf 3244301) (lf 3244301))) (node (node (lf 14429642899) (lf 9298140877041540218896) (lf 14429642899) (lf 14429642899)) (node (lf 1035941177349128326) (lf 1135043453861691464) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803241) (lf 1098999263142862940) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490127) (lf 891820483057057852) (lf 3490127) (lf 3490127))) (node (node (lf 1826967) (lf 1117010363385823256) (lf 1826967) (lf 1826967)) (node (lf 7583965201) (lf 1004403881100640264) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 1098953083654373384) (lf 139104664576213) (lf 139104664576213)) (lf 878301992559493136))) (node (node (node (lf 13221666949) (lf 954876383787122766) (lf 13221666949) (lf 13221666949)) (node (lf 133602945163411) (lf 9150512894450206359592) (lf 133602945163411) (lf 133602945163411)) (node (lf 50033349713947) (lf 882796792805621798) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105595) (lf 8117450179329202356244) (lf 2105595) (lf 2105595))) (node (node (lf 44531361882121) (lf 6862972500923845558288) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126004372998078618) (lf 1080963973643829302) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106390194929471084095471648) (lf 122608700391484) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359007) (lf 990899676335603760) (lf 3359007) (lf 3359007))) (node (node (lf 6107127819) (lf 954855485616750616) (lf 6107127819) (lf 6107127819)) (node (lf 50033081278475) (lf 9298276019115222040654) (lf 50033081278475) (lf 50033081278475)) (node (lf 2072817) (lf 6789149491433807593480) (lf 2072817) (lf 2072817)) (node (lf 3490139) (lf 9002902928456405270596) (lf 3490139) (lf 3490139))) (node (node (lf 15100813457) (lf 9150341751067296202780) (lf 15100813457) (lf 15100813457)) (node (lf 133605361361107) (lf 105014500835340) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880247) (lf 4026925068) (lf 16577880247) (lf 16577880247)) (lf 113262784528408))) (node (node (node (lf 7305658333200028598407) (lf 1117010368419266646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852236821) (lf 9150593959243499175976) (lf 7852236821) (lf 7852236821)) (node (lf 6510321755) (lf 127556167467050) (lf 6510321755) (lf 6510321755)) (node (lf 2105473) (lf 801731996492890150) (lf 2105473) (lf 2105473))) (node (node (lf 5570207763) (lf 7896044212248988041232) (lf 5570207763) (lf 5570207763)) (node (lf 4094107697) (lf 8265096210403906191418) (lf 4094107697) (lf 4094107697)) (node (lf 1990851) (lf 107758515519556) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 1099005860212703280) (lf 3424565) (lf 3424565))) (node (node (lf 85837127663781805736280084) (lf 1135002771930857496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6241787917) (lf 9150593984532266614870) (lf 6241787917) (lf 6241787917)) (node (lf 1974385) (lf 990866690986606600) (lf 1974385) (lf 1974385)) (node (lf 3285391) (lf 7748542346939895201862) (lf 3285391) (lf 3285391))) (node (node (lf 819750800968704134) (lf 927827290380369948) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 64327135158293) (lf 122608834625548) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130745) (lf 5369200652) (lf 16712130745) (lf 16712130745)) (lf 1080971123422527516))) (node (node (node (lf 1138699) (lf 837748699420622864) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 963865983540854830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 860288695843356722) (lf 6241820701) (lf 6241820701)) (node (lf 17248952545) (lf 8560172046994641551398) (lf 17248952545) (lf 17248952545))) (node (node (lf 5704491029) (lf 9150512881256066826256) (lf 5704491029) (lf 5704491029)) (node (lf 5704851525) (lf 1080980466318344264) (lf 5704851525) (lf 5704851525)) (node (lf 16577781959) (lf 111063492853834) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 8117450199120411656248) (lf 3522881) (lf 3522881))) (node (node (lf 221207) (lf 136347495497752) (lf 221207) (lf 221207)) (node (lf 8781650092016033906830) (lf 115461539487826) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 882780299124572168) (lf 16443662515) (lf 16443662515)) (node (lf 3375485) (lf 9003002015344788996178) (lf 3375485) (lf 3375485))) (node (node (lf 11342766217) (lf 8043744272225569259548) (lf 11342766217) (lf 11342766217)) (node (lf 14832803989) (lf 134155384815628) (lf 14832803989) (lf 14832803989)) (node (lf 16980599003) (lf 747678905225494548) (lf 16980599003) (lf 16980599003)) (lf 981891932828155950)))) (node (node (node (node (lf 873778601320824964) (lf 1008913531397734458) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 3288719401) (lf 837761894499958824) (lf 3288719401) (lf 3288719401)) (node (lf 16711950551) (lf 990873288258060308) (lf 16711950551) (lf 16711950551)) (node (lf 17249050845) (lf 828743700665794580) (lf 17249050845) (lf 17249050845))) (node (node (lf 11745239183) (lf 9297861653864642740240) (lf 11745239183) (lf 11745239183)) (node (lf 12416630952) (lf 9298140893534214635566) (lf 12416630952) (lf 12416630952)) (node (lf 794719) (lf 891813887665029176) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 101160438923312) (lf 3522833) (lf 3522833))) (node (node (lf 963870385950048390) (lf 9150666003643397701648) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729259987013) (lf 8043744299713359953998) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093864) (lf 74770817318920) (lf 136355080093864) (lf 136355080093864)) (node (lf 3195219) (lf 1098986069003108412) (lf 3195219) (lf 3195219))) (node (node (lf 2214830105) (lf 1117015860944044056) (lf 2214830105) (lf 2214830105)) (node (lf 62128917192721) (lf 882780300131205128) (lf 62128917192721) (lf 62128917192721)) (node (lf 136355885498580) (lf 828743699054886924) (lf 136355885498580) (lf 136355885498580)) (lf 963877532305375248))) (node (node (node (lf 2617319431) (lf 1080977173353726030) (lf 2617319431) (lf 2617319431)) (node (lf 133053122240658) (lf 8855392010868080934952) (lf 133053122240658) (lf 133053122240658)) (node (lf 121510733439179) (lf 105014501179430) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105535) (lf 9002902902068126203924) (lf 2105535) (lf 2105535))) (node (node (lf 82209907429028706310520840) (lf 8043564121643404345360) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 4094124061) (lf 9150512902146787754038) (lf 4094124061) (lf 4094124061)) (node (lf 1153045214564941984) (lf 12818448444) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522847) (lf 1044943972181000240) (lf 3522847) (lf 3522847))) (node (node (lf 12550643867) (lf 1080956277062172696) (lf 12550643867) (lf 12550643867)) (node (lf 981897982089117834) (lf 9150548947436481200212) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 747672310303211528) (lf 7584210991) (lf 7584210991)) (node (lf 3408225) (lf 9002920942854914785348) (lf 3408225) (lf 3408225))) (node (node (lf 417827) (lf 7822203199355556839452) (lf 417827) (lf 417827)) (node (lf 133605361344659) (lf 6375735308) (lf 133605361344659) (lf 133605361344659)) (node (lf 2039929) (lf 115454224236556) (lf 2039929) (lf 2039929)) (lf 123158389325848))) (node (node (node (lf 40133852274697) (lf 1117012567442522202) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339772796967) (lf 9298275998224501112872) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 105015708942384) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056893) (lf 91264834207782) (lf 1056893) (lf 1056893))) (node (node (lf 12013707411) (lf 927820693310603280) (lf 12013707411) (lf 12013707411)) (node (lf 1441222253529727008) (lf 9298167921729048674362) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7852564549) (lf 1044942878508122180) (lf 7852564549) (lf 7852564549)) (node (lf 3522871) (lf 97861904072754) (lf 3522871) (lf 3522871))) (node (node (lf 121506572230805) (lf 981884780365135896) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535523139655) (lf 9150593986731289870426) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323012656) (lf 828737102253850632) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3482023) (lf 945866977925791818) (lf 3482023) (lf 3482023))) (node (node (lf 1035927981531652230) (lf 1080949679992668188) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327135043605) (lf 6375997452) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238713) (lf 990899676335603724) (lf 136905641238713) (lf 136905641238713)) (lf 927848736896958504))) (node (node (node (lf 2885804043) (lf 963849490866044944) (lf 2885804043) (lf 2885804043)) (node (lf 3825655833) (lf 1116988373153153070) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218715) (lf 882810542271004722) (lf 139103322218715) (lf 139103322218715)) (node (lf 3219847) (lf 9003056034351061729318) (lf 3219847) (lf 3219847))) (node (node (lf 85771907383428) (lf 8265096187314162008080) (lf 85771907383428) (lf 85771907383428)) (node (lf 116561454579844) (lf 1008923970718318664) (lf 116561454579844) (lf 116561454579844)) (node (lf 1908841) (lf 1044946171204460618) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 7748524324844804292664) (lf 3260741) (lf 3260741))) (node (node (lf 778263) (lf 981897974504865816) (lf 778263) (lf 778263)) (node (lf 5436465169) (lf 122604673400840) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 9002893888271801679880) (lf 16846315699) (lf 16846315699)) (lf 3506557)) (node (node (lf 12416524425) (lf 9298140883638609985564) (lf 12416524425) (lf 12416524425)) (node (lf 134705007206597) (lf 122605479002132) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846250203) (lf 8560036929110215540756) (lf 16846250203) (lf 16846250203)) (lf 1135014320159031342)))) (node (node (node (node (lf 4630585349) (lf 113262784528456) (lf 4630585349) (lf 4630585349)) (node (lf 3288670225) (lf 9297996775047603634216) (lf 3288670225) (lf 3288670225)) (node (lf 136354475983060) (lf 1099000914557960212) (lf 136354475983060) (lf 136354475983060)) (node (lf 1056887) (lf 909808493555843092) (lf 1056887) (lf 1056887))) (node (node (lf 11745222791) (lf 756683907067609104) (lf 11745222791) (lf 11745222791)) (node (lf 16644513960) (lf 9150666020136072118318) (lf 16644513960) (lf 16644513960)) (node (lf 1843423) (lf 101161445752888) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 111055640952880) (lf 3424537) (lf 3424537))) (node (node (lf 84626873552489231146975240) (lf 783712100156669976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 57729259986953) (lf 9298122896727891165262) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958123) (lf 1044909887320064008) (lf 1958123) (lf 1958123)) (node (lf 3408215) (lf 115454224498748) (lf 3408215) (lf 3408215))) (node (node (lf 2214797329) (lf 6420223628153316507676) (lf 2214797329) (lf 2214797329)) (node (lf 63228026216531) (lf 1004411577682149384) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 1098959680723648524) (lf 8121147479) (lf 8121147479)) (lf 1116999919636250640))) (node (node (node (lf 10134560903) (lf 981901280086278228) (lf 10134560903) (lf 10134560903)) (node (lf 3825623061) (lf 8855401018067335692328) (lf 3825623061) (lf 3825623061)) (node (lf 138003542139035) (lf 1098983323579875366) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056383) (lf 945837291111841812) (lf 2056383) (lf 2056383))) (node (node (lf 87970662170760) (lf 9297942718657935556624) (lf 87970662170760) (lf 87970662170760)) (node (lf 68723570860061) (lf 9150593966940080570422) (lf 68723570860061) (lf 68723570860061)) (node (lf 843811) (lf 127556167467068) (lf 843811) (lf 843811)) (node (lf 3309863) (lf 1098989367538040880) (lf 3309863) (lf 3309863))) (node (node (lf 12550627467) (lf 837765192095219736) (lf 12550627467) (lf 12550627467)) (node (lf 5436432453) (lf 9298167936022699835476) (lf 5436432453) (lf 5436432453)) (node (lf 16175194319) (lf 882780298319052808) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 1098986069003206724) (lf 3514795) (lf 3514795))) (node (node (lf 88859811084653856798556166) (lf 9297942725255005323292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206032956583854226) (lf 105015708942348) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259515448) (lf 101159096745996) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 878297595318222876))) (node (node (node (lf 79791760605869320014209028) (lf 1135030264486920288) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11437512781245968597014) (lf 837765193034842158) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725718605853) (lf 107758515421232) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 828753594928267302) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013756563) (lf 1008885487811231760) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 963883575726948424) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1099000917779185732) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 909828284765143096) (lf 3506491) (lf 3506491))) (node (node (lf 990879889489084564) (lf 102259413696536) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 131405532717255) (lf 105012488036360) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 7748461248061741924360) (lf 140753663541480) (lf 140753663541480)) (node (lf 3375481) (lf 8117513259410799607882) (lf 3375481) (lf 3375481))) (node (node (lf 57727649128487) (lf 8043708243428550230044) (lf 57727649128487) (lf 57727649128487)) (node (lf 16443416787) (lf 122609640030220) (lf 16443416787) (lf 16443416787)) (node (lf 16712016057) (lf 945866977925742604) (lf 16712016057) (lf 16712016057)) (lf 1116999921246863400))) (node (node (node (lf 111061010333835) (lf 1116971880478343184) (lf 111061010333835) (lf 111061010333835)) (node (lf 8120639543) (lf 9150512897748741242926) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766813) (lf 1004413779524010034) (lf 139103053766813) (lf 139103053766813)) (node (lf 3482023) (lf 101160438923306) (lf 3482023) (lf 3482023))) (node (node (lf 954848892909928580) (lf 8043744265628499492880) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 98531217821735768226848834) (lf 1008926169741606984) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129453998121) (lf 120952655151184) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211591) (lf 8117477220718175928376) (lf 3211591) (lf 3211591))) (node (node (lf 1319055) (lf 1135020364117164056) (lf 1319055) (lf 1319055)) (node (lf 62128917192783) (lf 1004393985495842824) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121131123) (lf 8117459179931387346952) (lf 8121131123) (lf 8121131123)) (lf 3408255)) (node (node (lf 1044936279962468488) (lf 9150666010240467468316) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9003002017000365523092) (lf 1004403881905946644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 828743699055116308) (lf 2072701) (lf 2072701)) (lf 954870335600754742))))) (node (node (node (node (node (lf 1204357) (lf 1116999922186387510) (lf 1204357) (lf 1204357)) (node (lf 26941189349415) (lf 8264925063722461151272) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577650899) (lf 882786897200971796) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227422780) (lf 990873288056373268) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3154255887) (lf 702640711539064848) (lf 3154255887) (lf 3154255887)) (node (lf 3825541145) (lf 8855392014166615818286) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520916) (lf 1099000916571226162) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326217) (lf 127550328799274) (lf 3326217) (lf 3326217))) (node (node (lf 5838675991) (lf 8265123208911926280208) (lf 5838675991) (lf 5838675991)) (node (lf 127008023044231) (lf 1135030259721961544) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803303) (lf 1044950569250971730) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408207) (lf 1098979471933440056) (lf 3408207) (lf 3408207))) (node (node (lf 1564827) (lf 981902372551442456) (lf 1564827) (lf 1564827)) (node (lf 5436416017) (lf 860285394489851912) (lf 5436416017) (lf 5436416017)) (node (lf 112434676557187077582389332) (lf 945830694042075144) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 878294295977984016))) (node (node (node (lf 1122437) (lf 131954482479176) (lf 1122437) (lf 1122437)) (node (lf 3959873587) (lf 1080956277062434856) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278219) (lf 105014501015590) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 7453367392674450538516) (lf 974959) (lf 974959))) (node (node (lf 26939175854093) (lf 9150341744470226436112) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001260109979) (lf 963870381587365942) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695248) (lf 1099000916973879352) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3440925) (lf 909834881834975280) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 819747494782369816) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 9150593980134220103758) (lf 1663051) (lf 1663051)) (node (lf 16980517099) (lf 7748299118475156291592) (lf 16980517099) (lf 16980517099)) (node (lf 3359067) (lf 891820483728162884) (lf 3359067) (lf 3359067))) (node (node (lf 794657) (lf 8043537106642709839900) (lf 794657) (lf 794657)) (node (lf 102158438020455122562727954) (lf 105013292728332) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 1044926379994693644) (lf 16712130775) (lf 16712130775)) (lf 107214597963800))) (node (node (node (lf 11208417415) (lf 981902379597906006) (lf 11208417415) (lf 11208417415)) (node (lf 4094107669) (lf 9150566937645734903848) (lf 4094107669) (lf 4094107669)) (node (lf 9224371956933029609626) (lf 107764957872170) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 9002956945263654748180) (lf 1958079) (lf 1958079))) (node (node (lf 10738606216) (lf 837748700360425488) (lf 10738606216) (lf 10738606216)) (node (lf 1564859) (lf 1008908577555415098) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 1004411581708681284) (lf 1892547) (lf 1892547)) (node (lf 3326251) (lf 990907372917112880) (lf 3326251) (lf 3326251))) (node (node (lf 33537050976269) (lf 1008901980485435416) (lf 33537050976269) (lf 33537050976269)) (node (lf 6241738765) (lf 9150566962934502342742) (lf 6241738765) (lf 6241738765)) (node (lf 16040911023) (lf 882780298319101960) (lf 16040911023) (lf 16040911023)) (node (lf 3178857) (lf 9003002007648207601732) (lf 3178857) (lf 3178857))) (node (node (lf 127005875314855) (lf 8264979100320919928860) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995624981) (lf 107758515421196) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130805) (lf 1044936275599491084) (lf 16712130805) (lf 16712130805)) (lf 963877533110681628))) (node (node (node (lf 92368171745412) (lf 756683904919994384) (lf 92368171745412) (lf 92368171745412)) (node (lf 9076653869361651925158) (lf 9297996778346138517550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 127556167467056) (lf 6510321693) (lf 6510321693)) (node (lf 17249050849) (lf 7453367402570055188518) (lf 17249050849) (lf 17249050849))) (node (node (lf 1946361877) (lf 7896134284241535614992) (lf 1946361877) (lf 1946361877)) (node (lf 1663171) (lf 963886874261880904) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1044943978019749958) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 7453367412465659838520) (lf 3440961) (lf 3440961))) (node (node (lf 270359) (lf 119852807815192) (lf 270359) (lf 270359)) (node (lf 999912930287337614) (lf 105015709261880) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 74772159889416) (lf 16577896691) (lf 16577896691)) (node (lf 3539321) (lf 1098993765584617552) (lf 3539321) (lf 3539321))) (node (node (lf 57727649128457) (lf 8265096193911231774748) (lf 57727649128457) (lf 57727649128457)) (node (lf 134704470319253) (lf 127558314950668) (lf 134704470319253) (lf 134704470319253)) (node (lf 8255135803) (lf 127550328799244) (lf 8255135803) (lf 8255135803)) (lf 927848737299611694)))) (node (node (node (node (lf 1597575) (lf 954870335869190202) (lf 1597575) (lf 1597575)) (node (lf 130854635823270) (lf 819747495990444072) (lf 130854635823270) (lf 130854635823270)) (node (lf 9076798001593970114710) (lf 1004413777510744084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599005) (lf 801722102901522452) (lf 16980599005) (lf 16980599005))) (node (node (lf 5301985295) (lf 8264843985735028801552) (lf 5301985295) (lf 5301985295)) (node (lf 8120639513) (lf 8855401021365870575662) (lf 8120639513) (lf 8120639513)) (node (lf 1135028616763703452) (lf 882806688410271800) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293453) (lf 882806686598234160) (lf 3293453) (lf 3293453))) (node (node (lf 12282159239) (lf 8855446040869469945872) (lf 12282159239) (lf 12282159239)) (node (lf 1035945575395639430) (lf 7896161339924160348238) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549880550) (lf 747672307484426248) (lf 136355549880550) (lf 136355549880550)) (node (lf 3211601) (lf 107757508788284) (lf 3211601) (lf 3211601))) (node (node (lf 1564815) (lf 1008926169741606936) (lf 1564815) (lf 1564815)) (node (lf 62128917192777) (lf 105012487749640) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104933028053) (lf 9002956938666584981512) (lf 139104933028053) (lf 139104933028053)) (lf 107212047974416))) (node (node (node (lf 1613957) (lf 963883583041880142) (lf 1613957) (lf 1613957)) (node (lf 133603213598867) (lf 7896161319033439420456) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072629275) (lf 1004410480183771174) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105591) (lf 8560172037099036901396) (lf 2105591) (lf 2105591))) (node (node (lf 44533509398541) (lf 783705504831881232) (lf 44533509398541) (lf 44533509398541)) (node (lf 137451705688218) (lf 1116992771199664182) (lf 137451705688218) (lf 137451705688218)) (node (lf 12987084341976450596896) (lf 108864469516348) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3408159) (lf 1044942872669356080) (lf 3408159) (lf 3408159))) (node (node (lf 6107389979) (lf 963862685005709336) (lf 6107389979) (lf 6107389979)) (node (lf 129207314800843) (lf 8043744303011894837332) (lf 129207314800843) (lf 129207314800843)) (node (lf 16913400042) (lf 747672308961034248) (lf 16913400042) (lf 16913400042)) (node (lf 3539291) (lf 909834882237677636) (lf 3539291) (lf 3539291))) (node (node (lf 123156108116112) (lf 9297915703657241051164) (lf 123156108116112) (lf 123156108116112)) (node (lf 120410819158163) (lf 122606686879756) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781975) (lf 107756703318028) (lf 16577781975) (lf 16577781975)) (lf 116561319460888))) (node (node (node (lf 1122313) (lf 1135024766928781398) (lf 1122313) (lf 1122313)) (node (lf 11363716799950966112276) (lf 9298167911833444024360) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725987057755) (lf 134155384815658) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 828753594659766310) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570453523) (lf 8264979093723850162192) (lf 5570453523) (lf 5570453523)) (node (lf 3825606689) (lf 8043744288718243676218) (lf 3825606689) (lf 3825606689)) (node (lf 133056612319426) (lf 945863680263340100) (lf 133056612319426) (lf 133056612319426)) (node (lf 3359031) (lf 7305739413381651562546) (lf 3359031) (lf 3359031))) (node (node (lf 85837127663781805736280076) (lf 100060390408216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6241689613) (lf 9298167937122211463254) (lf 6241689613) (lf 6241689613)) (node (lf 62129454063665) (lf 1044909887320358920) (lf 62129454063665) (lf 62129454063665)) (node (lf 3375473) (lf 1044943972181082182) (lf 3375473) (lf 3375473))) (node (node (lf 1035927981531660455) (lf 954848888547246108) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 64327672045637) (lf 111063492804620) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283625) (lf 909834881834975244) (lf 141303956283625) (lf 141303956283625)) (lf 1116999920441557020))) (node (node (node (lf 1006739467) (lf 79169669234704) (lf 1006739467) (lf 1006739467)) (node (lf 1515577) (lf 981880382318772270) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 1004403883919212594) (lf 68725718556701) (lf 68725718556701)) (node (lf 1157563659344281824) (lf 9002893904764476096550) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 83418980732527781374738436) (lf 9298086833846011674640) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97926681115941660810297348) (lf 1117009263874179144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 111057050402890) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 8560172056890246201400) (lf 3547567) (lf 3547567))) (node (node (lf 221199) (lf 138546787188760) (lf 221199) (lf 221199)) (node (lf 5436465225) (lf 127556167467103) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 7748515291257270468616) (lf 16577880275) (lf 16577880275)) (node (lf 3391869) (lf 9003056058540317540434) (lf 3391869) (lf 3391869))) (node (node (lf 15637749927) (lf 8265105201110486532124) (lf 15637749927) (lf 15637749927)) (node (lf 16443416773) (lf 860278798225293332) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 7231871355800711905300) (lf 16980598971) (lf 16980598971)) (lf 1008913530592428078)))) (node (node (node (node (lf 1089541) (lf 1080971125435793466) (lf 1089541) (lf 1089541)) (node (lf 3288719377) (lf 7822257249148155150376) (lf 3288719377) (lf 3288719377)) (node (lf 16711950549) (lf 1004423673115541524) (lf 16711950549) (lf 16711950549)) (node (lf 16980549853) (lf 7748461254658811691028) (lf 16980549853) (lf 16980549853))) (node (node (lf 13892722831) (lf 6420223621556246741008) (lf 13892722831) (lf 13892722831)) (node (lf 16644513974) (lf 8855446057362144362542) (lf 16644513974) (lf 16644513974)) (node (lf 778331) (lf 1004411580903374904) (lf 778331) (lf 778331)) (node (lf 3178773) (lf 1044936275599491120) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 9298239956233342550032) (lf 13745439023113) (lf 13745439023113)) (node (lf 40136939708425) (lf 8265105228598277226574) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549880488) (lf 882780298318807048) (lf 136355549880488) (lf 136355549880488)) (node (lf 3277139) (lf 108857020432444) (lf 3277139) (lf 3277139))) (node (node (lf 2214830097) (lf 1135030259721961496) (lf 2214830097) (lf 2214830097)) (node (lf 101553901350691461298454544) (lf 1004410478170505224) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 138554908754132) (lf 81367887151116) (lf 138554908754132) (lf 138554908754132)) (lf 981891930814890000))) (node (node (node (lf 4764803079) (lf 1117005970372755534) (lf 4764803079) (lf 4764803079)) (node (lf 133053390676114) (lf 9150539916047970631720) (lf 133053390676114) (lf 133053390676114)) (node (lf 138003542139091) (lf 122606687223846) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056439) (lf 909808493958610964) (lf 2056439) (lf 2056439))) (node (node (lf 82209907429036952849072140) (lf 8264925050528321617936) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 8265105215404137693238) (lf 8389107771) (lf 8389107771)) (node (lf 843877) (lf 6375997500) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 1098987168514752560) (lf 3162407) (lf 3162407))) (node (node (lf 14698127515) (lf 1116985074618007576) (lf 14698127515) (lf 14698127515)) (node (lf 1053955576127045770) (lf 8265123246295321624660) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 8560036922513145774088) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 945863679390908484) (lf 3440993) (lf 3440993))) (node (node (lf 1384581) (lf 8264925057125391384604) (lf 1384581) (lf 1384581)) (node (lf 8929206034056162730178) (lf 14965669900) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306077753) (lf 120952453464076) (lf 66528306077753) (lf 66528306077753)) (lf 131954482479128))) (node (node (node (lf 40134926082057) (lf 1135026965952036954) (lf 40134926082057) (lf 40134926082057)) (node (lf 11437233557518980268054) (lf 6863008546213539004462) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 51133398294557) (lf 122607894986800) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 990883183661023270) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161191059) (lf 954842291477479440) (lf 14161191059) (lf 14161191059)) (node (lf 1441222253529661472) (lf 9150666026733141884986) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 1892455) (lf 1044942872669577284) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 1098976173398556722) (lf 3359035) (lf 3359035))) (node (node (lf 121506840682645) (lf 1008906378532012056) (lf 121506840682645) (lf 121506840682645)) (node (lf 61028331806791) (lf 9298167939321234718810) (lf 61028331806791) (lf 61028331806791)) (node (lf 111225898279995991730552880) (lf 7231952413996934955016) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3539313) (lf 990902974870585418) (lf 3539313) (lf 3539313))) (node (node (lf 1384489) (lf 1116978477548503068) (lf 1384489) (lf 1384489)) (node (lf 12544308438262509879364) (lf 14965932044) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114361) (lf 1098986069003108364) (lf 16712114361) (lf 16712114361)) (lf 954870334661230632))) (node (node (node (lf 5033517067) (lf 981863889643962384) (lf 5033517067) (lf 5033517067)) (node (lf 8120639543) (lf 1135002771931070510) (lf 8120639543) (lf 8120639543)) (node (lf 123709890977949) (lf 1004410480989077554) (lf 123709890977949) (lf 123709890977949)) (node (lf 3285391) (lf 5369102378) (lf 3285391) (lf 3285391))) (node (node (lf 954848892909928580) (lf 8855391997673941401616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1630279) (lf 1080981565829988424) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 1044957722653294666) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293509) (lf 8560181064089500958776) (lf 3293509) (lf 3293509))) (node (node (lf 10551960966120767406094) (lf 1008919572671741976) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 53331750412361) (lf 666607518017028104) (lf 53331750412361) (lf 53331750412361)) (node (lf 16309182643) (lf 7453376393276635529224) (lf 16309182643) (lf 16309182643)) (lf 3539325)) (node (node (lf 15637881001) (lf 8855446047466539712540) (lf 15637881001) (lf 15637881001)) (node (lf 121510330671253) (lf 1004400583371014164) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250171) (lf 9002758786880050085908) (lf 16846250171) (lf 16846250171)) (lf 878304194132918326)))) (node (node (node (node (lf 1409392645) (lf 116561319460936) (lf 1409392645) (lf 1409392645)) (node (lf 7583703081) (lf 927833887450136616) (lf 7583703081) (lf 7583703081)) (node (lf 16644751572) (lf 122606686912550) (lf 16644751572) (lf 16644751572)) (node (lf 1056863) (lf 81369229656084) (lf 1056863) (lf 1056863))) (node (node (lf 13892706439) (lf 7822176171160722800656) (lf 13892706439) (lf 13892706439)) (node (lf 1531963) (lf 9298239972726016966702) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 945860937456959544) (lf 1827035) (lf 1827035)) (node (lf 3490073) (lf 5369200688) (lf 3490073) (lf 3490073))) (node (node (lf 10330428900450345598996) (lf 85766739034136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 57729796874309) (lf 8265123242996786741326) (lf 57729796874309) (lf 57729796874309)) (node (lf 2056427) (lf 666607514862911496) (lf 2056427) (lf 2056427)) (node (lf 3424599) (lf 120952453726268) (lf 3424599) (lf 3424599))) (node (node (lf 270361) (lf 756690504137375772) (lf 270361) (lf 270361)) (node (lf 50033618214931) (lf 74773166686216) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 91262686642188) (lf 8121147447) (lf 8121147447)) (lf 1135014318145765392))) (node (node (node (lf 11208302727) (lf 1008922877850550356) (lf 11208302727) (lf 11208302727)) (node (lf 7852204083) (lf 9150548923247225389096) (lf 7852204083) (lf 7852204083)) (node (lf 138003407855819) (lf 1099000915765919782) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 1044916484390387732) (lf 2023663) (lf 2023663))) (node (node (lf 87970662170760) (lf 819734301850910736) (lf 87970662170760) (lf 87970662170760)) (node (lf 499741) (lf 9298167919530025418806) (lf 499741) (lf 499741)) (node (lf 942187) (lf 134153237332028) (lf 942187) (lf 942187)) (node (lf 3326247) (lf 115454224498736) (lf 3326247) (lf 3326247))) (node (node (lf 14698111115) (lf 95662343831576) (lf 14698111115) (lf 14698111115)) (node (lf 6241787979) (lf 9150666041026793046100) (lf 6241787979) (lf 6241787979)) (node (lf 16175194287) (lf 74772159741960) (lf 16175194287) (lf 16175194287)) (node (lf 3539297) (lf 8117513256112264724548) (lf 3539297) (lf 3539297))) (node (node (lf 88859811120682653817520134) (lf 819740898920677404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056095482002) (lf 122607894986764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872496543863466164280) (lf 882806686598234124) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 878301993364799516))) (node (node (node (lf 92918464454791) (lf 1117024662070427760) (lf 92918464454791) (lf 92918464454791)) (node (lf 101717107957927) (lf 7822257252446690033710) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 122608700391472) (lf 6510321749) (lf 6510321749)) (node (lf 1056881) (lf 7231952430489609371686) (lf 1056881) (lf 1056881))) (node (node (lf 14161240211) (lf 1080943082922901520) (lf 14161240211) (lf 14161240211)) (node (lf 614467) (lf 981897974504865864) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1004413780866187334) (lf 6912794663) (lf 6912794663)) (node (lf 3522875) (lf 101160438956088) (lf 3522875) (lf 3522875))) (node (node (lf 120957017759898) (lf 927843783054671896) (lf 120957017759898) (lf 120957017759898)) (node (lf 113813078204559) (lf 12818571276) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 8117396129536604045320) (lf 1990771) (lf 1990771)) (node (lf 3408249) (lf 9002956974950468698186) (lf 3408249) (lf 3408249))) (node (node (lf 31338833174537) (lf 8265069172313467502620) (lf 31338833174537) (lf 31338833174537)) (node (lf 14295916693) (lf 120952655151116) (lf 14295916693) (lf 14295916693)) (node (lf 9445854497302812360888) (lf 990902974870536204) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1135014319756378152))) (node (node (node (lf 1140957195) (lf 1134986279256260624) (lf 1140957195) (lf 1140957195)) (node (lf 66524279136281) (lf 9298086850338686091310) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218709) (lf 105015306485810) (lf 139103322218709) (lf 139103322218709)) (node (lf 3178761) (lf 1044936275599491114) (lf 3178761) (lf 3178761))) (node (node (lf 116558702747780) (lf 8265105194513416765456) (lf 116558702747780) (lf 116558702747780)) (node (lf 98531217785703672605851654) (lf 1080983764853276744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 122610311200848) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293511) (lf 9002920936257845018680) (lf 3293511) (lf 3293511))) (node (node (lf 1564833) (lf 981901273039798296) (lf 1564833) (lf 1564833)) (node (lf 53331750412305) (lf 105012487602184) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867093) (lf 8560181037701221892104) (lf 68727597867093) (lf 68727597867093)) (lf 3506559)) (node (node (lf 10994520702000933650442) (lf 9298239962830412316700) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1761367) (lf 105013293056020) (lf 1761367) (lf 1761367)) (node (lf 68727732084797) (lf 81367887380500) (lf 68727732084797) (lf 68727732084797)) (lf 963877534855512118))))))
set_option maxRecDepth 524288 in
private def p26347 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9e3bd87268e371dec38d47058ef61c1236bc77b0dad1b3e3bd86ce8e9b1d343ac46c98eb61b22346c75b0d191c3e3b5870e89831da426046718ed219c2389c7690e2518ae3c0862a8e8b1df431547438efe18aa3a0c7790c5513063a084c08d6b1d1426046b38e8613020bbc6b302ed1ac635a81768d5b1ac40bb46798d5a05da000c679000119c633880008863125c218440189321002201c49908050d6e24d835a874f0b841d35059892a12aa253c495094d12a624a84a8a087127c8214e6b834e39aa81cc2c720710bd617182f481f3127c07c5021858e4082816c2e920593f862788fe09fe306947f84fcb8cc23f2a7fec51b1ff93f962bb8fe49f7f0b747df4fd1893e3f427d6c2cb1f593e6e23e8f9a9f4b00b47d2420f8596083a1b6c4a306d9110624f844085e30b8c178433b85ce0cea19ac2e706690cce173833286cf128c1b3436589460d921b5c4a306d5099e164826684d70b24135426d859209b21dbc2e9076d415e16382aa85530b1c15443bf85d20efa1dcc2e907710c3e172830e881f1284207426585920992134c2c904d10c36172830c86130b94184430b85ca0c2a19bc2e7066d0ce61738338877b0ba41de4449893e1122222c49f0889110e24f8442888f127c22344b5893a12d2188c2e50621409e17490269f730b247dc43fb805a0fea82ac53f0ab9414e08f90518e6e1a763b1869ca09f035c07e46af8d5e05da826c02305dd1c8e39e87228da31d8c368504b826a0562824c1cd1cdf000c0dc4def9bde39ba823c3ed00d513be27784e70bbd411629384cea08704fc07c4311809613c4188501d813a026400a42ef85b60bba7c2c4c7001e0742735c4950cc212aa6f9c13d1f09283e6f9892b04f6283a6f9c28b20390eee17483ba9bdf37bc6f983d51cd537be1e683c91bdd41060cc82b50252053281fc3cd1e7d3d061ea83cd1e8140f60cd873f029a1aae37786aaa05f069c817503b825e179c1cd8430a07317bc15544af892a12ba17ac02905e940de2738514a06b14ec29c84cea0671cdc3b0c7630ec139ce7248f4707963db21ddc577077539be6fb8e73079639ba818cc1d1a120f2c66e4f259c463c941e58f149d933ac470583cb1d910eee07083baa05f125433084ab1f9a0b5a156c2c705591b1e37086c6a05b035c1de502b8012003c03150298942127420e5027893e12841db502589de13ac325502385d2035c1dd50218bde0ab280fc2e90775407613c894ea037136c01b850300b61d2c342c7310d09406601280669d7b0b94272830c9d6f3adc75e83551d8937666ec8de106aa37a280bcf2d1e6a0d5479e501589ce073a157c2c7055d404e16385ef055d404632785810c09403e0d480c284270b2c109500d89a6140a0ffc1b300e207fa805c20f0a87151c2a184cea0130c8c26982ee9e630d341a583411e61401e53a821711c140168028d43015a36aa802c0af0162344a801c02b01e940060f381db1b4d3ffe72981e31d5d0ac616385690ada0ac27fec1b300ee080a37bc7310ded3fee01781b89ff3175c14e4ff787d6166234cc6e10d3117ee26184c50bf53e5e2788f969feb03b40a64369893a025c1b44ff38caa0b527f8c4950cba0e542564fef9fb2198c3254fed85ca128c2508310840306b47eb40c780ee0802060c0c702fa03027f5c02b03713fa604b80be9fcf133c2c4852e9fcb03841df46818d021bca7f1c01d003237427f0c25f1f2d3f7e00a8f9d045a09a27eec17f031e02fa7edc7350d4b1dc43524fd98bd617a42674fd7812a03127eac52506663f4e2f884ce8dff128c05086fe9fa317c41d684449f9f12540d38fcb095a3f36375873b8e7a1cea7e5c1a705b13f262f3812f05453f1e16385f70a72192a7e2c49f058e17e43254fc38b1e18627e0c57701c208d20b1c567099e16942ca416182c205e40b14fbf89be00e418046818ed61a027dec11f1f771c6c3bd869a9f7316cc08982689f6f156c2ac864a9f6b15d42fc82368b9f066c0bb84ab0d5a1dec39945c58b8a173c3254fb3824617047d8c69f0e7a1d927d7c3f300d53eb629f821281ff04142cf825d0b821b3c3bd875c81f317b4222406b81fe001c07c406980d6000c0344fab8b963ea62ec864a9f4f034c07a4717899e152c2b4864a81a7034c06881928d6f1c5c35b46ff8a920da2108c2cb04211afe25183688cf719ec35f46fb8e621bfa339c6730df51c5e3b4874687f70b8c1fd46c18ed21b0233bc6770e2d1d2626d82fe8ceb19d43a446fd8cea1bf235cc76b0d710fee1fd82f4841b0b2c1064fa587e23e8e17182f49f431da435b42f385c60bca348c7390eaa1a427cfc10d022200527cec10f021600527cdc5ed026e11127ccc087042e02e27cbc04b03a519f639c867d0ea615527cac0d504693e4e02f80610029284e14282710502284a7c8c28504e20a0c4ad4f8f81aa3e362b682349dfb05ec0c1815e9dab3b5477683451df93b561a3834f1dcd3b4676a8f8d1da2090c7834f8d849208ec76b4ed59daa3b7c11f8f229f1705f40c2815e9f13097c14b4f87898a08ac0ea4f858c6a18b41574f838c6a18b409a82ac9eeb3dd43f882170f353e0610c822111593dfe7bb8f7b1efb2c0c1c588de9ef70e0c1c3836f11d13de614182850f713dde1c2838906e62b827bac21904421e227b9c219044222ea7b8c1a705a9) (q (ReplayFast.packedGroup 6 0xbc1794f7b84fa21aa31ed0211ef62b841ba88dc87cb18f40c383e507ea11128c4c2c90596461e278804b03a90fde01683f71f450bf626d82fca30b101461ec041061d30d61f48fa2984f0b1c1648c2181c215dc11c4bef8a4214ba5d6cbad17de0b1c1648c27049a090461e8c21185715b41194bad975a30f416482c7222a30841218c26975b2eb41fd8c2b069630d28c1c01101f546061e082f0a2ff0b248bec5d7052d45ee30b8598a2f316d414b5177863a136c8bac037060145ce18a84db201945c620284e5061d45be06b80fa85eb0fbc17a516d858e0b24118916b800e06e28b4c4c50a2900a601482f2a2cf0b24165803f0399448629a9120a2cb0b047f951638bca1d028b0c2b702121684113827104b63fcc36786e2a2bf131418683b38766103a7aec39b0652114c7ae50cd8aea433212cc59f044e09dc12c515da03a08428adc081032e053a8acc66d20d5434604790d0a2af16740838402a2ab05042fc8444a037194c80d5153834201541c890d8812702440498014a2a341e416c514f8bca0a8a8a6c44d06520dc47ab514b834a0e442575149820e1674200460788e20af430351478e6e1ce43b08753228b1704313855084bb12bc12e86d50e7d037e13f80de84bb09fc082859f04b9450e27c8a54a283044c207513f8342048a89ec59d0b79037e082913681b7037c06d8192a2770ea421049f588ca119c22689f4a2731194233845f13d544de32c90b1834242c289ac19f0582195414182d4a26711dc25a5131826a0aba897c5f30bee133a896c54901420daa886c109221944ae1ca8b04a1bb40844888387160940861b8838b07062352369c38906e22caa353c13520411a8e2b685948d2304ac22b8ff483931d0486e40b78d2202da0bbc1090b4205dc369825a815302740e48212814f04a40cb80a90296029c055811d8d5a1a7408e40a98d4e1a8c34e867901520472894c035037d443e2a4910ea24f01540915125829a448e0b6811ca243086c2aa511f8d3e1b4a7dac6371f6a09a288ec02500c9446e3858738a233089c7e45117844e0a8a889c1092225445606a8230a037416480d8604a22712642d0822704b61b54315511185d20b9c221510f8142084a886c5a104b5442e03290b5801a03d2384d0b50e1144263168631220f111c882c1850d7d181e09485e50c0e053a881c69d0d5944063558604886304ac21850ff830a111a87ec1c1041e083431f818b04d5417e050905ea17f06ac85f50cf858e433a87dc0251f86005287cd01b20b143de34e86e705b141ee0d6907aa1eb04dc23b815ea0eb069c83a50f381aa03ea878c141055943be17680e91c5143b62648594a1d70b5c0a790e98d521baa873c6390421428e85190e58e361ccc25750e383da0832870c13102663e4a86fc13102660052383c7290e0d43763a78554a1b704d480950d9895e414409250d781ae0f7c07d50d58b56192a869c32921a314dc1ac50cf8be60ab4866c5710c95432e2fb82aea19308440c290128d2b021c29a8694a13f0af484f50c788d2194c25650c58c5a18c415781850421430e10890c18c720aba85fc66d096942f61768f2ea177069c33084aea1731d64372500ba0161b9285bc1c104d6062c7d650b58e3e100a832c66720c942ce0d28055216312bc8288122a15f09ac7c8509b82de426a219c5e7065210ca856c061018142ae16a9067024542a67ce826aa14f023c1ad50a58bf21122851c2f90b4242860848402a13f04a4234819b0e6a1a94040814ea13b0e541109074a1370b5c83c80b68c0f181c355c6ab0eed42660d68fe8a12f17943035095812a403a849c1070245424609b8446a11f14cc1ac508d879a3cda845c4f1061d02fe0c280bea113178c21950878dc21dd2842c0e90299420e0cc907ca0ef41dc840c6eb0e7612ba83fc19b08ce41d283ec65f05ad41ee04b80c2a0f31a4c37550658906419283bc66105ad41d633082d720e73f3425650719d5a0d2c6db506f8a660be41ad47578dda1d5a836c6710de141ae0d684b4a0d3009c0dc50678d3e1baa832c1ab09693d2e19482f91e95418e04a90618a7e084282fc549042141762728514a0b719dc37a503ba0b2181c80dc7590e69402e3ac8606a0131bac7efc73b1cd53f562f186068d8f1bdc35946b58d8e1ad27e1c03b007a064a34ac0b70aaa1a543ab4f998a7a0daa031c00b00c51e0629e855c8eff194c3bec46920b11dee1e48e008ef314fc107477181c215dc11b476f8006003407e476b8eb218223b4c2c91fbd173e24a85ce8ec70b2c805475b863a406a255c659095503fe13f80fe8eab125c81d4749803a4022155c2cb0555031e28d80c68e7b0b743a4473185ce3f52396c6631f85080e0d982028ddf068c7cc44ad892a12b217ec2dd05f90c0616e8300837f06c40df41bd836206f21d2c2e107490bfe16e82fe87430b841d043a385c20e8a219c49708650d6624d83588d631bbc35846ed8dde1bb236fc6ef0dbd1b5637786d48d431bbc35046958dde1a520bbc73d02ed1c6639e87188d531cf435447038e7a1c0a386c73d0e191b8639e872c8d271cf4349469f8e7a1a7a365c6e10d951a1e370868680031cc4000468f8e621a3a3a9c7550ea51c2e3aa870a8d9b1d8c366471f8ec61c7a3acc7710edd1ca63b887288db31dc436c47418ef61d0233cc77b0cf1) (ReplayFast.packedGroup 6 0xc4466f439f8e1a0d6217dc39f05f619c2665c3471995476e25084a309ba136c663cc2f0622331a8ecc03f00cd475e25084a3187e0c446754cd399e647341f8834519a547560168fa2a3a7128425184dd09b630ec1888ce4982f305c1a38c0e819f109c06751d18ada46be06a82369a0707d48344cf7893a06040c4849f07f646ba5f3cd0317ce0d0467b51cf8782473624e84a1083540ce0d0865920b240cc2e051cb8e3e1ab27f6c0411fd947262eb9028a38f128425190eaa38b157429751c3800e0ee28e0c3e905e146fe5a08219151546f62b68236811b127c2518335000a3e8a045c08b011a19c28ddc7610b8146de3ac8602a36742e430151b18942127c8ce51678942127c25183090616130c005833aa1671274250842099ef463c67b42d38cbe0b4a5eec1a70cc2178c22782c122ca2ede85c8604975f2f9c8b384d317862edc5ee8bab004646c417786f10de63e8433a90b30b6a09041238bbb177e0a7414b8f8903ea094c5d78c1916e92f768db8bdd093a06040c4849f00d6057c8d6c617090d2f768db91ad17ba2f9c5db916709a612742508bed23660f2417786f30cea42cc8dcc5b5083946b6250849f235946de5e1818103120fb41f9815f17da090c5dd91b581aa400a8d9c18d0c66190400e8b7520d207d40f68bbf0bbe42ba8d8c3c107aa0f2c5f68bdd204f15ac81351af82b212228d6c0d707712ede0eb8bb703ce41a45ba519d85d23f925d6c501175a01628c8c49d094216d42104bcd979a0c445d7518f893e128c8c4c5210665459e25084a306460c545ba8bcd21d7010418550b389a612842519173179a0c445d784dd0a060c8c185804116e9426e238838d0102065c32882c30442426c875508b8b3a041c32d828f05b21b9c34e871f0ec2048c201831d0b8141262fc8141055d3ff623285bd20664162673c04b2115330e24a84610afe12ac64fd0330b7902fe0bc80be993300e40de4c858bda110263cc521066d309e2118c2718a319a43254c2b826e1122613c4230b4e106a17fc4db063a00dc17f4c1989ba44a25fcc25f04692fce2da841e8d9316cc8a046bb837a088c36486ba97d30e0c8594bd985aa2f3e5b885bc9763066487540cf819e15941d34bad843606f25d3c6170b2d2e662eb8594970f175c2cc4b718dda1d9a442c427074d19ee33d86f88f171d2c5f48bc505b6309c03b8bd917620f243c58bbd22da075c0fa81f716e22f8c5d980350e92137410386f11f4206f23c5cbc1059a2eca14dc2c90bba0a6a3a5c2c7059230aa37bc2c705924452346c32509b600dc280805907020bfa342c4db0a011a0e2b5901e80ef2eb416482cb00ee07bc80a468184f60a3c55743e78ba6143a1efc5d31f2108e634082ee84530fb407d407f803a0bbc340805880ef40845d6918905920b2c8b391ad047201fc64281d703d632345c58c9323220b6c34684db006e31b40da86f70ce60c041ff80770a32130c26484c103aa158c2b2800d194a327c1ee901e80ef46246498b8b006e19cc18083ff036a323400e82db05920b2c1ef8ca500ee01b4005867103aa033c2628c9f07ce032c5fc4077992619cc17f83530d8206d434183371882130464c80771ffa08a433843dfa312324c5c580370ce60c040da8c8d003a0b6c2b1868517f2130434183ff036a2e2c8c48c93006e323400e82db05920b2c036800b002207542628671019e327c1ef901e8def007433f88848d0b158c0da82db01960f5417786f10ce61304338806d0d07324c62082ff0a360d4c19b8c9880ff0b24165807f20910cae0f4801d0df21bcc343867500b609fc806407fa2ce464403f8b8704762e3a03fd191231201fc63c823b195d01fe8c881d722ce08e45cc8c19235a063c0bf82c90656314405e8bb900fe02ac138878a86572e648d691670472075c60c81b500ff00748c4868d0d060bbc03f832a8d07136c16486f30cea1a12195c2c907821a0c01b84db003a0b6c16482cb22e61d6c3a3811b0ce62e9c17f80fb06a60324008800d0ce2075419584c3066e2f3a03fc4db23121a34164807f0d0b1a0c806407f806e007416d87470e961a1437b919f00b20bbc08d80ab00fe0f045f98671019203ea5ccc23922ce46246618b93006e0c740f48c851732316c3a58685178a00648ce4c8585920b2c8244c1985920b2c00181b703992e668c48cc322ce2e4c18e84db03d632340eb91ad0a0616dc8c74885992631545de803723391a3618a832317311a0e2da8f90847346b466a8c4d03664624673916717420c5c01b801d05b6063c0bf8cbd17c6319c05e8071015608e402c867f0d061a1c338868d0df2032404182ef028a051c1e08c19005603f211ccbe322ce2e840558cbd058e05fc0c381d703ca08e46508c8523160a8460c8159028e22128d6d1ad05920b2c0f59048a35b46b46509191190a08ec65e51ad85920b2c26984d12092463e0f58c8d195208ec8c7516783da459a8d5c4c30a5d46a62c891a7899214ba8d2c107227a468e7d8811ea343185c2c8519f806e016a8cec0ab00b1466e2648592a33302ac344c6710d12020a8cbc56b07cf035c1f3901ea32b000c00680fa84730b1c16482cb039a073c0068238a32700dc08d805aa3230b1c16482cb046608c4262800d03a9463e16382c919b230ac63a518d80060bca8c5c1eb1fd508e62628238a043))) (q (q (ReplayFast.packedGroup 6 0x9f413d899481df196489e40e58cb206848729148819f0c5482640c98ada164a03ac0c909ea2ebc07280cf00ea01740198b97063a03bc6488247195903be5d781eb1792038c0c08189195a05640a3899e81cb033c03a80e500662e5c0f38c5e81cb075c7fd40cf819e03940f4807509ea03bc5d740e5819e01d427a8baf01ca03be01982471721039600e805d062a134c8e782392325033e07285d7019e075c14e40e5819e01d40198b8d03ce315a067c05d062a134c03a84f501ca2efc5d7803303d6473c0118b7505de1bc437c86f30ce61a1c33a80ce81cb017418a803109a6305c00f91cf05de1bcc33a91910a05033e01885030a02195c2da80e30af612740c08189006e467c3468301023244f4814876507d61cec0ad84af01ce26a2065c71b0eb902360f581b880eb13d45d7811701ca30fc065855f00ea16d42ca4075811a30bc26991cf00ba0c5406580e5187e045c27a807505de1bcc33a80cf1872128424f917301de2cd41ce8b3881df063432085d7184a09ac1398aa48197473c02e808d185e0c5427a807509a60bbc37887130196033c61c83a7022e1be434c849d093e0a1c077814508b606d42458c3a850f039461f8117239e01740468c2f062a13d403a84d305de1bcc33a90290b6a175c8b98287184906d68e7805d011a30bc18a84f500ea134c17786f10e26032c0678c39074e039461f845b0c2e30ea072c117239e01740468c2f062a13d403a84d305de1bd43a680cf18721274250856101ca17f48dc858681cb02346178117093a127c24380e51875045e08b8c3b07d630fc1268c28822f023461780e586860392046c08d07d230ec61b833f01cb463c619408da39e01742518c3706320234619835515b5033e250849f05d23f9461180e507ba033a072c4a1093e0ba47f28c23204e033e1228c3e8197128424f80cd019630e48ce8c22811707d4033407580462eba037c01b2325017602e84d301ca00bc7d1805d09a2475c269811680bb01745be84f5175e01bc03a811b192e334c8f64075a39a01bc1ed8ce307d20b8c06791d700ea0f0402e8b7d09ea2ebc00d8ffb011607ac1258c968117022c6188c3b0852459c34b8c330e262212067c06f01930fbc8e6406f80de128c250831101ca463c5e68345186501be27a8baf00de475c12680c880df30c407282db239a0f0402e8b7d0e921bcc33a86f90d321bc427a8baf003600c41ee8ce307d60efc67284290236325c0f581b9000a033c14c825f00dd033e389849f094606d42b280cf0982337c28c833a8853022c077814901910efe02e8b7d064600c42da85d7201a07a464b411787de039625084a3198d022e06680cb0116338c2bb806e819312842518cb08117128424f80c9019a0efc671405da38e017203ac4a1093e15842b18ce31fca01ba018c4d709ba136c0188b7d1fda137426d803116fa0176618803383da41a2018c4f5175e136c26e805d23ae2e748ed8323003a136425b84b9093a124c24f83d5048a0bbc37886f90dea1c4c34c86870e9a01bc8d88ce3006203341d280ef074e0514095803309ee161c2fe845d091a474a018c4dd09b601748eb824500de46c46718b9d23b60c8c00e84b707aa0bbc3788713097203941d3811909b613745ce91db00ba475c1ea80e50062045c24984d909720c8c00e84b705de1bc4389824500de46c467183a508061c94358842d231e4772037c4a1094631ea018c323003a12dc17786f109b6137425d84bd006219c40378bcc80bb022c26d84dd173a476c191801d09b212dc25c84bb097a128424984a323c22fc402e83c107d60f7417791d319c61bc40668713074a0e9c21485050232045c20187250d6200c43388075183d141626e84db00ba0f7467183eb23a612e41e0808b23c22fc40668b9d23b60c8c00e84b705de1bc438983a708520e9437c86870d32175c26c849d092603bc228803309ee265202ed1c9011500ce02e805b032e00cc01891cb0805022e27a8baf09b6137464b91ef23ae2e748ed8323003a12dc25c811b01160f041f583dd05de474c67186f10df203343898699074e116c077408b8236136c26e91ef23ae07a45ce91db0646007425b84bb097a127424f84a3204e40a467185b507960334177898112e225fc37886f90de6022c34c86870cea03bc02d850502561144019865d0b9d2e7626d84dd173a325c8f791d723e30fbc17851ef89ea092c5d74b9d89ae2e7426d84dd23db30c40f58ffaa167175c85951d983ea009c8ec4cb199620c446144c7b98f60c446114ce38942128c61c831119c52e7625084a306112df625084a3173a0c445be4c978942128c64b831118492f3625084a3179947ae7d0867ea3c3175c8f051e98d0e1c028f0c49d09420fcc20c4bafa3c2305c5d58baf07ee2f223adc4d3003a1d6a8f3c28323cb047c8f1d06705a9478660b8bab17c247841a18fa5179147868c78bd298970f848134c1f98960c4460f51df802203f260bd18f182d332e06a80f4982f305c66583ed239906f626e803503c606f2195c32306552e9e2b683f9174d40260d3866120120b6267bc3f519ed334e25084a3231a0c2a665cc17181e06040c4815919960d146044ccb893a127c1f48488982f332c60b4bf18942128c26e84db17e20c446064ccb99960fc48e64ccb99a60d3c66551dd8942128c26e84db1866) (ReplayFast.packedGroup 6 0xb147fe46a5832a416439b87350d3a1a9484ed09d023d3ff623485811ff91d163948744a44f024c0c9522589c2143a143c545050d10be2178358a26f067489b52238c9e15fc2de5221850630ea1d6c3ad110930ee0cf8c3aa3cb03ac2c191f499a709c48b94c3b81ce0afc8f245c39876334a200c2e90aee133a084c5a1021218e431f871f0da21002072c10701ca44f41e68f2687570eac2114401880244341cc82250af116fe2e1861d0b7d487e2ce85c0a437194c90d521d856e17942bf8604993f19642c1845f193d41ce23282c120e63fca90dc465094d48663109010961b2c342c18af0a23f447c12d470788661c1c61752178892060c207521581d6268a4c6c98d06de484e047870982121c22908c3291e35483e0838fec8ebf16042c28a888db3193c3af85c28d5f1b64357520d864e434287cd0f9212d459e37386e50ec21d648b34f3b851e3cea384c2f90b421c22905c6d104b548062c09200a3ff10848ff8422a4130b046bc520785863dea902c64f226a0b042c0876aa4073c1477983151dd113062608f4906323cb264fcc9f094d4806327846503423ff680d86211ff947fe1d486c8a267193c2bf9132a2cf16048b351fd81020b0c05951f98cc2067c8fc51fb81d204928fcc465095a1cfc3769134a26f015489b51f791da0dbc470475f8ebe1822464c8cf06e22322444c88f06e222228fad1a30b7947ce1c5837514f5414e32c84ae8147004400680a28953414c2544fdb833a039c0408fda9d0f3a1c1918e80a3df044c1364fdb858a3f6a8f6c109080115461c78550a3d7039c07589e8987730ec793503da07a12b28f1c65914a145de01b917723d201628b3c6030c4216f22a8c4f90aa1379e68c8de70646374235ec38f22cd059e35e8166a3c3041432b80df227e153c34f876519a54776329846120b1476e25a817908891c26384835aa3af041487a51c7835210a289bc107238e3eee7dd81228e4311a41618d788b6f16dc89b470b820a0be42d084030e421c9438586a1184a05a409151d389823cf28e3c107238d473e0828b34a39b111c220813b203d472e27c81a722754726330907317e1471e17c859d08051d7e3ac875ea377068412e51b98cba12ba8c9c65d094d464623a8446a2e70afc6c5516789f244ea8afc3771b1545062cf827f0b8144ee32e8739095d44ce2358608a207440c08f50f58cc242c2872c19f01ce0afc8f181208ed71dac37250d9a276108a706c2271c193ec60918fb10b79434e089826aa18f1a740904e85801a019264cc3c91d09059e26f8c9882cb3ba46ad83171de5054614e8eee824b05440b28152824304940b38120a157065c2348c171fb61cdc39a80ab0d3a1a94892509d82da05327edc469182e3f6c0a9506f87fe1082813c42308420f64207500d82723e4a7bdc65b1fd9231646282891ef52316462827510f93fc67f8828904ee25627f8cac104ea2662696cff11ac207746964ff183ce076c7314fed833e42aa35bc04b03a1140626e81bd0d6e14027f2c19f1e9d3f3e2c0913c9f7b0124206830e9877006c61d425181d6160c1284f9b8c9e16042de4f998cb206842574f718cf6033a37dc10521611af635e86fb1f7d317e0028c5e9e9f0b548dd86e69e77067c6b54f2b8dda0b52793d053095d3b8e17c84029ceb047c0b6814a9b17069c6b54d7f8b423ef420140bd831602f26bcce6b1f9a2fc26b5c66121022fc2672c429012a152a671c3eb0845337e2eb842299a7167c2e04cc780823af23a8ce7503b636422a8c6570b3e15442e087610ea1330e04a820c8e731ce43a985509963177428b4c97850a0a0c4cc4c918b020a147714c7b8352031262fc00b00c9315e00e8323187700d40de91eb00b130e60d48158986f01041864bad806a1bc437c86f31f421a1c33a8bac9867150c1084177893205da34ac1a121b1086e10d86948ed313343b44c318c9e330a2b1c4e10ac502de0d280b6819f134c0674c2f811e434a219c12f086530961bc906e96eb069484e44ab892a12aa07fc65901fd07ce0f98b748977043c25d43558b660d5260cc1e318310ece2d583b2984706ac8994c1f835643d260bc19b218d1d2616d8748818f06cc0634bf18cc23dc25e6c0e3175d2f2604b8f98977f127c7cd4b9d82f2061406140b386ea02240d18ff320f202ca5cbc43506712e3606980fc96fb009407d4b758ba640da5a6c4e109c6192a4b8c47b12e12cd62cf825a930311dc85f49718752221609b84448e9b18fc31c857920691a66263850e8d2f0124185468d830605ec0ad4587801a04348af45658a460cea2b1c51d099d157e0fd806889ef13a418644d9808a064a25ec383070e0e1448744bb838a09aa25cc4d9097212f418e84ba8973136425c8d6d063235ca26cc4d909ed14160fa806889b312f426c84ba89ef12e46b544d9897a0c9479344bb89763cea25ec32109791306260831506263daa260cf53063e3d4225ec323062e3d3a25dc32506363caa25cc4b91b160c546bc44b9863e0c4c6bf44b783f241a2216d0cd046d10a6251809703250efe0cf811e873b0b942788fd886ab0f748a043118f62133a180c1990346067c4324299892a12645a642878a82133a139c4b502f205f422386390d7d02de10d8087072a02dc7f842398cc23f3a0dac07b08760ce20c0c1ad018504660cd814c822f)) (q (ReplayFast.packedGroup 6 0xfac027829706de196c8728c9113c90426084811d09ae1af606086ad80c2489a2a8c11d09ae030402f915900c230d429e84f70aa1042608e84d722b214f420f847307d63e4435e8829155e29d44eb8ae512be2be45809035032a126c047810902561ab235ec11d09ae4564060841f24a2018461a853d00be13dc027855113c60dbc55a8b2d020a19541618fec8aa3191c31c86450c7e3edc2a84685862a1a12089c63f0226491a2ffc27d0f4d135e060811d00be135a2a8c2972405135e29e84f724564a0a214c27b100d0476060805f0a62147408e84d7035210a435e84f7247641448708a59133225f432c855112d625244bc9113034e457c88d82c11316057c0ac899b0d920f8c23e902c8aa326644be8aa70aa2472a214c4d70352047428e80c10d7a41447c890e114b22664298897d0852125432c896b12b225e42cf8377034e457c25787370e66057c3b087410b7a17fc4cd848508451af68eb84d781821af44fb86bd20f6135c0608f9100be496408e92250c722664553829709f2398c7708b5b1cfe081c93646bd823a14c44be8999034e1af44b5911307064a746c546bd8d7a2a9a2a8c55112c225a22a8c38f06f225da214c97d154e26642a8928a823b14740608429035a047483d905121c22966297848302bd04760608429023a27de863851d0c7218fc83d923b0a9613ac94d82670306042c1578236823b10a483d811d09af03047f8851d0a96135c02f84f724b202940eb8639052e2d6c9358e5d1cf23b6c10389c380721aea08ec11d018248940278639052e3e445ad86d31dc213e495092788da70864936411d8852030483d804f0c723e443698ac1020a2d6c08e46d38182013c7c892a124e510a606090f9018229644e19113009e191c31c91310852196c3698abb15a604141598f7a8da706a402781a123ae4144870815902be038c2258ffd024110a60d4804f10be1b4c870922b0851270e59580c114b2013c32d9113154627dc4e190f98c7e48ac94d49c3809e18e45ad838313852d6e1579057201a03749374aa3a1ca49e24e1c1a120a6037c39f89c3247e2a8a595ca59018227f45ad804f0cc2444c8724ad788d243e252cc0c1244a431c56b91131656296493084f9070a3c128f0c51d0a5d2966060804f0a6218fc0d086bd23c248ac94d8a58a3af025c8074b2b809e498c93a865d071e2cac34a80e301d60584242928895af444c56b50c783ea0302595c65d03420e3c257873f0dda4a8a56bc0c1009e14c4595865713ee069c35e8ad7218e49e2595d263252e49ca56bc38920a504764fe8a9d15ae047459546d3a4c61b4c8eb8ac0a547086489a8aa0823b04a40ca80e70936023c08e500d827a4032950c65f21c94a7e32f82d4a53b0afc49050c781ce431c39b529b83ea07b413549f7a1ca27da94cc26903e209b294bc65d21c94a5632d82d4a5270f742224257820a095a948c09706cd3d3e32d8f4ea2270a148894fe58cb63f92947c4e90611444e1418999a2262662946c00b000607147ce804c94b3086452c528b843224ea944c2191511444e10c894a954f086449f497d932608644a3495f820e0414553476989761da24a8c53112a225b41b7897a92a325741b7897d12be2544889897292bb25bc4b2895d2226253a943c83706de20a2942c7ab06de1eb2384c7a70f621eac38487ac93970acc15f82c113954a0e1d58420817b05ec05e43ab8c7e103c1d582e920694a061598ad5058a271a93fc107187549f607a83fca4c34984581527b8cb6197c584527993aa08644d950e995da08645354153857e474c8748152a4ef29d410c8b08a4eb086453a5273937608644fe49f793ee08644db527190660dbc4124c91858232420a5c199057e474c874814aa4df133411a526d857e0acc4d8526b857e0acc4e45051898e4142933d267043249a615f82c11379499e15f82c113fd496632386390c8a18c492c52658a460cda931cb5b04322a62930c21914e1497e15f87c0a4bb0114186525b844e4432795cf2b0e49496681281d493c7278c1b789d682270a5c0f886c9022610041365227835a14ec29e863f03022e74060818b012230dc20782e90a7a191c322863f206a3e7c2c39226a4af0fac1ec874ca45f0a3c9175255809e0302929c48122b1494623f9158a45705ec915524f851e48d2926c3b10e991aae2f1845d02561aaa8d1c59d020e468c2e051138bca193c889496186fa25821d5c3ab081d170e1b88ae284bb068482987370ec21964082825d0b86037a1d6c47b0759492e22583fca4930dbc8774691857e1a42923c63f09763ee408984f70802103a922d135185e490e38686eaa2370ddc17c911b095d49062708512a237446c85351d383320afc16a44c18982474a91fc6ed056a2fc291ec1a506fe12ba904c461241142f61b790bca4771314264854aa473067c32d916508d60b0491486e50c421d64808523781ce0afc84e4745893610cc2f38744a13b065484e82d49feb11b40cf82bf18760b540b686eb0d523fd291ac0e9033e0b0c2378ff3213b1b9c375869d0d524272355c14d0d564042919c1050b3e47d2918c28522c948be2338d78a45b11c4820410f84d2099c08781d0a4030b0490046a58ca6039c352522b8316030a914c28f226a16045e747358c9e066c39a50518996152a7fed05120b11a9623486a48e6b) (ReplayFast.packedGroup 6 0x2ac4b041bf8166024c030869114b22a5c32781951fe61bac354824f0b02039c93f81bf082248b4466424f832a3fcc37386cd0c9e18e42c080e724fe06fc12786ab0822089487888fc8d23018452c8a970166065404980d30a7614e43cf865b252a039c93f86e70dd6241436686a9099e10442cc8a7111f6093c3488225249a24323bec8c311c502ce3be8aa70efa0184069853d04a20b1404080b28efb018454b806104a21954049927f120610444fb44d791da085c53e4251954224620dfc06b0b32388a049c0d30a7a018431c809304a2256c03080d30a7a18e4049825112a2196c0988289033a3ff410b84d7151a44d44db8a7b0dce1bac92780e70d3a1c3454286ab15220ea40df80af0162448c0a541bf8a620d6c1ac82f7064e154201cc039037d094603080d30a7a18e40498251071630d2128c1a7129226ec55084690ca60b14073828302a602bc8554093952e024c48888791226223c1808a59252a160407386e70dd61aac36686a9120e093c112922d21e2233a049ca97034e024c432887f10e24594375873b06e2305a049ca590cc20b54375873b01263cec72e877d111104c610b8a9a81a7018432386390c8a18c412886bd0d5a04c43d888b3075606ac241861902c23e2c06983f3112122ce0ce838b051222d453147b18262018435686bd0f62088455a47b180c21ab409886bd0756088454f911324011b661f68422826318c412880610c721b643d883ab0356120c0af81610c320fcc0988891836e03ea3d8c2510db201843188a970d5a18e40d087b1116a234456982b31af2112c1a6834902c218641fd8dca8f6301841288a97116a1ab40d0838915a51b6603082510d7a1ab454b88b3075625742c0865b183e1b644849135058248a42f186e50b3a1d643d886050822115447b46d984a2018435e8a9711660eac60f895d121e3e0415d895d1122160422c8ae50db1243e12888b58c7244c2459cac10d59224610c88b484a3224403086ad0d7a0944144865b042e26e487280ab121d22461108250910711bc842477d8c9e1df2128c0610d5a1af432d8a9704a222444418ff511ed220e03086bd0d5a196c54b927f0f62220c20883aa91070afc917425180c2220c3568a970d7a196c5578219129a1b9c36688b308220944458495f8c2e38824a6c2190756257c6c54883857e220a477c0811b7922ae4be88aa91a7085c4a640b3842e29d40598a7c917b22f447788d3121a0acc61792432529437647688bb12324914485507388ee4242828c2c122ce44d2546c21715363dcc5464c3b916e23a44898a97226a48e437588f50e1a30bc61d89069ffb02240438a7a9fe32544488415381ce054a059c05501653dee10b891d129a47f44a04f738b02193c0d1828522ca2dc489e4edba4323e6a73fc40f083d2ad654f864f05122ad491484110b3a2402487c2890cb6243a73ac2211ce939e63ae8f9a953f085c54f4e75842e2a1a731c8f7043222c272ec37111dd358e0d29052986b0a1461a4c3b826e11ec2234c35834a085c9348d6a94cf069410b8d6b22ca0acc5334b5b834e12ba596c1a72102069c59648c9894a0dc446482b711dd2cb66b591650566234a595c56d07d61652572c4f90e11298e11082171ad60acc5314ad39ad60acc7c088d0958348044ae490f8442085c48789b892fb08844be4abb894a246486e81a70cc241ca049c4a51232024c0d3866122ca1bac39d90dd095926ee10b89ba9543085c5504ab58442085c5439239153d2abe8e988838432220a553c28505062522551c0e107792a766b183171de12a6615988c6952f0a0c142887c951f3cf47a883171b19230e1b788ee915722ac4614a718b02160c47d4a5b890242fa52cc2c1057e22524fbc87d1126246491a88f893cb085c0d19295123a0b0c4a649e38ab248924cdc179096926663cc9034931b085c3d2497d842e296a455c219115525ee182804c92c306540738e7492bf0e2445c495d917a086448b41138442044a092c6a90249243e0738c3b02da052a459c8b9110622cc32f927e8e131c2446f4901921e1ec648088b287571ec41d5490f842e243a3d8c2210f61243e1108a8e87570eac4874901843224024adc217128d254610b8a989293085c4a547b1842e2a5a384c219115d1af635e8f73042e2a7235ecf7312291ab63568221043221a2356c87b042e252226bc4d7042e49a226bc2bf111d0eae10c88b6823b29c410b88dc8227085c539409392222464234889280c3024c08e80c100c2044c913805f0a7a13dc91583aa845f057c1f6815882271084929841e821349c41b883831039024e060805f023a14f427b85390a76135c8ac81090126044c20f8473066608bc35e9158845f1eb494287ab0f623d2c3d94093823a135c06086ad1f2214c4060811d0a7a135c084870922b2107c9288061186a017c27b9257206a0604049822f0a6214f44ad895d0c8e18e4322863f052e3edc4a892028e131eb43d29285011e1c224adc96d12b6252c4c6897a8213030487c81088d7b1af404881808d7b495c81a822d1f25042608e84d70d7a04222a8c6390c7e485a084c109051e154408e84d701820424030804f12be456420f925112c2495c81a8181012608bc4e58f7a92f33c1c70a824d1dbd258641592070f811546084828f023a135c06081090aa2456420f92510a7a)))) (q (q (ReplayFast.packedGroup 6 0xe542574bcf99362ef41a58c8c876b0ed42244ae585064392504cae51412085c4524bb79cea398a557caaf14412dc6184928f166b13b43254b2d969a143a561c2c115851c260898708953b2a7477c4ae58442086444b4ad399ce084c2a4928e9597229c1108a5095870acc5654ab5956a0d92560cea91d820f447014abd89f21702487c90f1e912aee262925c9387270c7568ecb07aa381a55ac30f008a1afa557ca3709f228d2553c2c10caa2edc89a41318dce1b8c36886d70262096a551d0650712241a3bec1a70ef92a862838fd880eb01d45f34a9f8a1a1386334855c87cf13841f349ff856e27fa448d20311223bbc1898ef69187199c4614a9b8bda464254ac27f239d2a4e29b90a68b0f16ac2c343ad8be20eb2548c5b321a51ade27886b6876704341d942fb85ba0bea546c647173a33940614a7f8ab249024c2c28b051a261253ec34f0692370a539c84b10a60e6c42045238a460cca538ca2707122892533c04109ed29960cf855291db23b410f821514e5298e1c28a4a94c30e1459d4a1986260c7c78c49f7870a0e0c1b78b2493cb13a41ae8c36912b0d0c6ed46b5912a1ad233ec3890cf927861e68dd2921f3dbc1e58e4a8ef7243c3bd8ec8939b0d341a78ea89387270c70583cf1c01270e1e983d11d6126f610a821f150d1a2e387868a93770a344ca49b9a39a31e4008901f208526de561837315911ad64e6837313a919f632e867d232513ae27581ce8aa7154c43640c78a361ad4063499994520a3c4954949929221b239cc65d0e7212b24c6cd431d2e078c727497d85da13e41948f3283c334740f08d0e8eaf03a484e44a9834212a22a9c7570aa525864a4907c92b73a5c74783231a85254627f84fd167d25360cf908a92931d5c2aa4947a08631e249ec207127925165028219146925067088e190792385a49ec1e318ad247648e83d507963c2248ecef1079a3baa48cc9191a42349c1e48d2a923324641ea83cb1b1d24666ba83cd1add243e76483cd07aa3aaa45bc8b71d52243c6a348b7916e243c1898d48916f22dc6a5490f86360c84752490d921a352c76183231d512436486831f064a351a486cd4f06423aba476ca030432289a469c9a9056a2862468cf051cc2078c6ad48c99dd2356c1918f04918711fc25a47778eee34f46a0831f1a7d1dde74383250eed22f645e8d691aca0c7c6b348bd917a0c941918f0e917b3c4c1908f20917715dc55148b7862e3aca45ace8f1d220c5c6a14869916a21a475783131d6922d67548eb3062a3b0a459c405083522561c2836f13c1224e584827d15592246901831f06323b92444c6470c8a21f606d83b88d9b3ddc5814117822e1b341478956885317fc21448719c860f24716486d8cbe0b622ffc28f0bfd155632f85548ef71dec702486986320c7c75247b185da2cea3bed0811f951dde1908e828ed7069c33090768aa7197c2a9439f88b20e7a381c0d70af11b3608b8abc8c13137c4e1442988521ee226bc21714ee3dcc53640b3858202cc8e94351868a3bea128c6cd22c9093e5e791d282db2cd4098c16d0545034e1108a9e812715fc230901a80c3034c04981310a5a0d4403088d31292193c85f844b1112160412782bb0c121ddc37681a3246101861a8809301a604c4296853d0a72085c85f8a5b1302112c199859900c2481453f8a9515160dd419485831eb5018604980d3026242fc225898106a2085c296853d00c2094426b8a9311120e7c53243518126034c098852d0a7a01841a8887f10e242fc4c0844b10ee0e7c444886c86a3024c06981310a5a14f40308351217e26042258889240a0a3c0cf877d11791a461d8841e86a3024c06981310a5a14f4030863904a20d4426b439f8caa0adc2199087212d0d4645d819f152e47dc8b290dd0dd641cc386920c8263024c069853d0a7614e4296839f0262234c34880891292193c4c686390a62085c0d1894723e6133c23284ad0e661c141ac832706521c0c4a24131873e034c296806106a23fc4098865b11121ec21a8c39f01a614f410b91f30a5a0d44444876a873f034c29680930a7a14ec29c80610c720e7c43f88790f0621a443e887108ca193c0d38371099e12b4399870521a230bc19388770e0730ac1d683b108390e7e069852d012614f40308639152e1c0c1cf89131332481491c845911ea0eb4483439f873e0184069853d0a5a2a5c381865b033e397444488c922ca160491486e50c4246da444c8b501250e7e03080d30a7a024c2968a970e0618e4898839e8b7f16042df91348f63160410b91350582298437285e5236d1dae0ce90530e7e1bb41478a6686a301841a8439f952e18e4298876b122622dc4748c3b226a023c193839f0dd51dae32d8b2c8e072aec7f843519fe20e2c8fc82508127024c29680d2816711c43b54093812602cc4a480d3042e1aac29e869111a624fc3d8828513ca3dec1bd8323010211c4375870306a11ec6469828513ca16042dfcb710b7d1b365b88f9a8d57085c48e4691842e2502127c2171279024e03080b310ca21fc161830110fa193c0498a9722ca160437386e50ec21d647cd913d0c4221d4808841108de21ca059c0b300c2093c4dd828f042e196c82889bc849f224c44a8a9714b244d432d9166837f370c0558d5a816702cc0df828f042e196c93491d30dce1bac34e86a921ca) (q (ReplayFast.packedGroup 6 0x13541774487890e126c24b84990d962fac5ae8b1515e60e141c38b45179223f25f5c49b0932125458b8af5070a0e1c5a58bc911fd2d7621d84350d96121c0ff849b0926126423984b308ea0bc45ae8beb161e2b7458e838505da15fc58c8b6b198a333c58d831b079a14345ca8c071f8640625f5c4870d9610d423982f116ba07fc21c84b108ea0cbc5f5853d0a5d3126573838516652fae249849906d6063c04b864b0b962db45ed838715f615fc57c4bdb920a15fc4814b6d95ce0e1c4784b5d802e07fc24c8d0719d2335c1e4831315cd1b2e24382e70936126424a86cb086a10e45ed8b6d162e2bd41ae8b5d17d6304e1c28b4a97d7124c2108d4918a12d7600b81ff0c6a2dbc8e08c3d16b92db621d8439086a121c00b81ff092611cc25984b105e22fac1af835d16de3ef461e819316bb2dac5b6801d16b92dbe24984e509da2dbc3254beb89260c245b884e516dd2f6e261832f06111b2e243849709322bcc1c388fd0932125c24d8b1506be12540c08b42890f0b9c00b84970926125429086cb090e2f6c1998339000a01e41798cd716d6153c5f5836b162212cc57e8385070e2d4c48381a91f6e183c2464beb892e124c24a86310c7214f4596841515fa2f961c28b5297b71b2c245c52109152ea6912850f0e1f13941b544878d961484243870f091701ec19c44878d960b9c0ff849b092e124c24a817b02fa05fc2598b1f090e2a8c1b5840b06062ea459b83d50792304c0ab848a9753125436584b3092e2bf419080170826263c5aa8b7385122d7e314816b02ea187c7d9448b89163fbc2114aa38c7e0d7420744878d96126c24b849509662c7c0be840507b20dac29e8b53090e12241c681a915451c3e365852106661c3c2028b5f031e191c1b54b5f8e1e10242908493032601e45cb470f8d9614840ff849709261c3c1f6833317b60f241a58ae916be0c4c5e58b11881a0d7c0c9470f83fe1b2c290870e8e2b126c24b8495163e1044588470f867201e45ed834b09aa124c5d48b5f0046064c177840d06262f2a365c521002e10e43658beb0e2a12c420a870f16e52e8e1908ba296db13545b68b5d06420bba387c2e709260d2c5af870f16591c563658c4907da1c541a58ba88e2b2f9429086cb03fe312420984790e2a14bc26a843900460bbc1a5831306422f2c272851518ba07e45ae4c5d8816124c7db4be5802e1b2c5b9c34b17c91c56624841317d610e421a852105ce005c683854f0e2a143c91284e516e51c561738b6d0e2931260ff86cb086a31241e48bdb86962f6a624c0170d960d2c5af8be505ce148421c84950a9e124c7db8c2d96760e145754beb83fe005c29086cb087210d4173849b092612541a58be516be2f6c2a783c91f6e14bc23c847516251bf65a684ce8d9710e421a852105ce005c0ff84930d960f048e08cd716d6333c1e68c070dfa12c420a8477165a2ed419b870f8a7a1c3a5dac00523bd1bf637e8bb50dfa07fc00b84350d96470466783cd180e2dac66b84390a42124c198802b05ce153c7cf840f09ca0d747d4850e976b126c24a8f7716491bf636583c10872148400b82f119ae2dac17384930a9e3eda365c4390a420b9c00b849b0926125436586fd07d2335c5b58bb515c2153c7db89f68a9f138c2a74bb588721b2c37e84790a4214bc21c86cb0dfa0fa45b5801719ae148417387158ab61c525b9cd27204d1c5629e84930e1f2d342a7864a8dfb005c24d8493092a2c4c21185a705e22bac66b8b6b070a1764325853d16751b2e21c8521002e124c20884b1082a0bc466b8b6b165a2d345b58cd705ce124c7db854f8b56133a1d0cafd072f0e1c48342fd892e12645794017a042005a111c521099d005e799822303fe0d2c1a4833d0d961484268849b092a2f7c5f58bdb07920bbc1d08017003a1c545b986fd0e1e2ed417e854f17960e5c02080a500c92fae21a8b97000a004403c807b16be124c1ec8d0d07720f542048ba917d6064a388c6670c311b2e1a58bd08d1714f41b442239e662f1c1118c07003e126c24a8c5d189232ac2a780af00e2051c1cb868b0105088e24d8495005632ac62e8c490a9e02bc1cb87110d9606e40eb8223040e0b34616918b191d3cce0ff831f06320c948108cc5172a01040458c8f049232aa045c0270115343624b8ae899b70f8c81642ef87920bbc82d83a1892e12642b083a097d7055c82741ff97d607fc66d4beb85e20fa45f5834d1a190bf624d849905f93c660fc8f09804e019a1d1c497093203341d14ef9851e47d20ffc34b17d50166150820703fd006600c80588657137401a86f106563e848944ec98cba12b2063c1b3018d3af60d391c89d6b16241434e87859216a43254e838a52133a73ac53f153d390e0258e429cc7141c2674e5d8b4e177a727c66d0a7a12d40be836a9c8713c41864e2d8986145270bd0cd04652c3658685850b022bba703ce07108a160c4314e078b0a1604421456f8ae615bc3254e0598f202641084ddb9d7a139492e804b1f59363e27381d29adf177482e4d658ad2159c32548cd920a0adc4664d498b4a168c2674d4185b205cc373869d187534fe29584ce9a7b19a482285a30b12177a05cc1a30171349e0c5836a8173454405c4d21844221b2672c53d18af19b42ae4c3b833a449a61ad06710d9305e32e8c168aaf189c2ab4c17834a) (ReplayFast.packedGroup 6 0x2aa41ae861713152aa62f680170926192c30b818708892a6e13f8fb093e30da4484801713e20cbc45985d3238a298619782e7002e14f47f348b3878222cc21149f18e1e1afa459c4150782005c459859892ab3ec41928fe4910711bc88088829167255400b83c106d20bc420a8c230af618a40b581750c3e11d44cd84b520d605e407c840506d6393c45989f1071a27544c8896a93e3221c437899181d23be24aac3c106d20bc420a899112aa11d425a906b02f203e4202836b1c9e22cc584838d11c1255620a8954932310544cd8955878215062cc801686d324241b489550d7e0d9c2a082e5099d25561b4890b844624262a2830306d522ce29e835d244a1b2e60d831f063233121f3cca3063e323a1b4c0170c52125c249816b02ea187c24a856d06d20f9c36585d7082a174c7dc898f157209d45b38ca31aca0c641ae8c948d97125430f817502d6125c314801707ce124c36588b312123592459c4970a7a0e145ac46cb892a187c0ba816b092e18a400b83e70ada15ec24986cb1212359429e88b323ea0e144c848b3851222ca484c2c922fe3e445b346cb892a187c0ba816b092e18a400b83e70782108c075907b0d9522ce1378fb904ee25521f3c56d07cd0da600b856d0c52125c0b581750c3e125435f853d06d20f9e57e841512ce2c048f2826f04fe3ee455443698782005c1f388b305e20da2459c31f2302341a111c2e7044516ae628864b0d7e16ac19784ce86bf06141af844890ef06a47f447b1a0160b52365c38710ed121e1c3890a860b126c24b8305070a2b7c04b838d11b50c1624d849716422bfc04b8387121109ce01480c0802f121c139849b092e125400b8b1f15fa0c14345c6bf072f025c1cb4305892a005c139849709362c7c57e853d17c90a461b283670c7e07fe0c5840e802f1a2c2438273002e07fc17482910d962faa148c273002e0a441e088b283ff126424a86bf06ca025c20288ff070e2bd200bc9f10d1609cc2438a610aa20b9400b8d0a827f17b422440178d16121c13989f114c2154418282e505220f0400b84950c7214f4224813f027607fc581801505e20da41c69241215a23720ffc385090e18e4224813b027e1a2c29e827313e229842a8830505ca0a441e081ff092a005417887b10056333c1e68c0694c3126424a8b4f15ea17b42248185070a1afc29e8b4a93e30a442c281fe93b70d941b3863921fd262e22084430c724412345c1ff092a126c13982910d1616145944973a06a309a482c14121491a2e1398291090e005c0ff868b23822f4468346ff8936125441983c109262b8417889f705da199481a8b6b0c951a2e2f68441088e061c1e08499092a126c58b83b1080e17b4419849318ba43642ec85630c950a4613984870936126424a890505221a2c58b8b1316520ea423c8c848d171a2c1488273090e12544b984130dfd25ce575883f1a1614f453046ff890e0a444b9829104e643642118487002e124c31886390c8e14f42208b2d07d20da2148c273090e005c24d84970926126424a8b43163e2cdc37f841315fa263c5aa82911316290c35f86310c72191c29e8061165a31a2482c27303fe125c24a868b120a2cdc209858116a9262e24a849709362c7c04b890700aa2dca482c2730d1607fc24d8495120a2c4c2098581164d2416243868b120a25ce1b282e51a1524162fe870e8d970ec4143468b89321254139848709362c5c57a868b0d7e025c1c388fe8d17126424a849b162e14f46094273890e126c24c8a9b04e6105c5ed89050d962c3c573838516da1a2c59949059336126c24c8afb163a0e141c38b510d162412365c2730cd62f6c61184171536121c00b81ff093612644c5817902f605f4259844708861b2c31b86390776177435f826912e6276c558827b2469262e54d8487093612644f8896512e60e141c3898b0d1621d24f8c2730cd612d42438a9b17b6308c668849b093227444ed8385070e27c4345888c99a309cc20b8bdb05e219ac611848701d2411c5e88c0697b72a6c2438d0c9337199c4cd4b1b867a0cfc668436999ea0cf466b42739536121c24d849904e6343423a847316362c3c5b6870f06d12c6e58d81ff0afe2f6a58dc49b09322c6c57c870f070e0da44814bdb83fe126c24c8afb163a0e1c387836917b5343624b849915e6126424b849b162a0e141c38b450d1623f2139ca9b092e12641398af3070a0e1c5a2915911f909ce2438d0d221209ca686c8e7153710441788d0c933711d44cd8a9a9a1b121c6868bd186960cf45e84d0d890e341a685c3650d7e1014181818518a21122683ccc906822f1a2a8c55106c931462f885f5099d1c3e29e91e08dfb0b9c628832f0e1e12d4835817902fe23dc37e85091fa61112387c6310cda23dc28780970e1d121e2438349069a40845e34487a042121c668834b17bd2fce1e08499083e19ac25a906b03562fcc46c89d1010211b45ef4bf389320e1c176888d08da334258cc3c117e5239e24d849915ba126424a849b162e0e141c38b1922b2239a674c499092a126c58b866b20d62b741c388e68dfb0b9c21f83b10df9317624d84950d962c4a628c5170a2a13947274b5f8822125c38a8b3912fe2ba41478b5f009e015484c88f2983733a41898cd68523015c1484b5d812e0daa365cd0b079e0f4c66b91d518350a461488b5e85df))) (q (q (ReplayFast.packedGroup 6 0xac424d849502e2125c58f829908f62c4c41984930c7a3ddc5708b2505da2dac1b084c90bea25ca1b0c171178e0d04664900f00f20cda158c1710936125c24a8b1f053211ec178429982e2126c24b8495163e04dc0af81a90c79088e65d8cab07a230020b8c01702e2174411186110b25088e0b882b10cce19ac00b857b0ada088c14c84110b310a66314849702d6187c24c8b49168e0d8414c8bd886c3125c24c82c3056e27b47c18ace865f181485c929485631254111849702e218bc31880170ad612645a181f315fa132431a8493070e0e144838b53012e19a433286bf067201ec1588b1103521234197842284470d8c0b8862d0c62005c2b583050446455444283610ba2108a1b1c1710c5a18c400b856b060a088c8aa888506c219ac333859886c3005c2c6832f0cda2fba197c0170b1a12541f7928119560d2465d4223802e0fac111430586ca0d7c35f42fd81022ec2111c171002e1744258842283e707fc1b54171802e088c17e81f3092e1254182801704460fac00b817105fa07cc24a832f0a7a30b2197c5670ada124c24a8d651f8a2d8c5b28acd05422da20b8c17106c20d8c1438d0b065e133c2d78a6112110d8e17482e705ca15421b0c22305fa07cc00b8497092a0c161f58b36844705c417e81f3002e18a424b861f092a0c1459b836306c20c0c1b4822286c3125c0f9849505fa0c1459b8171002e15ec314816b02ea187c1aa8ab906c2162c5aa8afd131e09dc1f78ae71f610d8617e8305092e1254428828706c20daa1b1c2fd060a125c0f98495166e005c314861f06c60da62c6858b16ae2d54914898e86c70bf41828495092e21441438495060a0bf424b868b15f90d861cb8afc860b05c4182898b080a276a182c171060a06141b08a610c6e101c222430582e2005c48483050ad2088a182c493002e05c4485856b088a060c0c38aa31ac905c617e81f3002e125c2498499092a2d0c4248b3102e20c145a7858d0bda0a1c883832f099e0d8c1b584ed16de2bd4325831f07ca2daa1b1c49509320bf40f98b31002e0c145a78497168605c42f6818525250c1617e849509320c145a5849509320d8a182c17103e60bf424a84991662125c5a18017060a27bc424853d075a04dc1b485fd0b26141c2ae436998a2133c1978446860b05c41628471197505c60f982fd092a12645988497168611e423d8b4f13de0b1400b82fd03e6125424c8b31092e2d0c23c847b060a14f41b489ef169e0fd4225857b0c4a05c40b5861f0c0a1dd4354915b029e23fc1a5834117921e0466484e504450da624c849513de2d3c2498d65058a2da2182c2fd0932125418242fd802e0bf41f5836903e61264624836903e612641eb88f1012e06b45e4878109ca30f406243d7893207cc1b480a516d90da617e801707d607cc1eb8497082a2ce4574897f002e15ec314816b02ea187c1b48b5e87af105417e8adf002d0da614783251f610bf60f980170af618a424b849302d605d430f906b05fa104420a836911e621cc47c88d7051e0bc47d88b1b070a013c19088b30dfa33221b4c4b502fa0bf44848415082205fc0bc81f3002e15ec3148497092605ac0ba861f06d244441c3838d15da14f42d5436992fe2ba459c8055090d0bf683581f3002e15ec314849702d605d430f849906d223f44c38b2f05fa105c02a8487168d0da625a817920d607cc1b483d6890f0a3c7d843d7802e15ec314816b02ea187c24c88f110ea105c1ee88d9120603e48aa828f119a25521b4c4b502f207cc83581ab06d212645b68081070e005c0b5861f09320f7407c915515f6181c5624369893222341c389d08533125c24c828f130d07ce14c81f316310c161b18b4a85330c140f98499092a0a644c44363870a2bd214cc1f3060a0a6424b849509322d0c00b836313de03ac1eb8b4f177e465c5b0836887af0b042fe80170782165c387849316d235921b4c499092a212424b8b43092617b475a8e870c962adc2e4827517f50d8e074814509321254424849716860f04312849302e205ac30f8363169e17b475a806b05062d845fd85c90c95054e141815286c715ec1b1430583e60c14611836903e6005c1e082f10926107c2e385d30d9622cc61e84c50a8a165c1d0c5ed08ea192c0bf84b486d3005c1e082f10af618940b8816b0c3e12644e8896506c62bec23a8bf286c70b0c441430583e6125c24c8b4715e6125c0f98499002e174c3c08385168907ce24b8369012e27c40f98305082a121c5804305892e12541d041f3892a125c4f881f315fa27c41b481f3092e12541cb41f387820bc41b1836902fa12d422585b513e2025c0c580170af618a430f830509ea16e43b2871912ce2b9c1eb8313173607cc2af8a911796325463080af11890f5e2bd83d70732103c14885670b5e088a573c321063633124b3c629092e05ac0ba861f12ce0a248f2430586d227c43c0830486c70da40be84b50b6a063c1e0801709260d8c6b291a0916722cc5d18cd695bf11d42cc49f186d227c4530840713e20da453085a70c6e063c24980171aca06141e091a108892ac646e838d160529860c7818b0926192c53082e506063142530c40f087e0d924f8c63f06d2062c1b1840f002e15ac174828691670c7c1928b9486d30da448488b313e20d9c530836a95530f0421149f1802e0da44f884050816) (ReplayFast.packedGroup 6 0xba42ce859f13d92ace24c8497108d109e17282e91afa109c6bd49ff93620b94173925322b21f0c3e0847308220dbc3e48f4b0f8d201e17382e913fd187e17282e90ff61b2441745cf8336416439f849505ca0ba42e7861f020e2acc403436d85ca0ba4083810506d903be32c82e505d216f407787eb8b3e0db23f0c2e505d21f8436487ea93730b94174859d0b3e26e2579c2e505d246949198ae9908e1b2440046dba4161b6a05dc53301752b9e1b287ac95c3112c33081a7095a1cfc3768ebd22ca497c242882a95bf0b94173837d2522207256ec6610caa217256cc65501711fbe29985351066262c3f74acf936214ba566c84309021f3a565c81f09021f0210dc38d043502de04080b6958b0664095814c957b06243254ab98b52099a55bc13505511f6604a82ab14c208323eac7d905f21f5226fc5350a6620dc4c587f28073137c01c4ab38d9221321b6c8090d92213a0ffc1ff06d904fe17382e9027d2a6e2fe849293630b9417389768f7f1f440b687be88bb11744d887d094f711d44cd4a61838208d252bc63f041d27fe3d989050f5127c617382e91016241441149ef85ca0ba4082810713db200c364884893bf0ca441649dd8f1e003c171800905ca276e03284b893a3274442d865d10bd274632b865910b127260b688029387208c8a6881c936326c442e49b98f7e1b243e349b188a2215a4cdc2e705d2321222ec99b08ba11a4428499b8f96113c3e4414f8102053a4c8c47712e9263e15e90969317152417282e701420db24c4cf0b0646357a4c3c2e505ce14f41b6497f88be114c42849778a7a0d924bac137222125ce235845310ad259e17182e51e8a35c418e8f2892cb4194249483b85ca0ba408281070ffb1ff4364883a92c347540ad4959856e024a4aac4bd14e1250630a860f0c95248610b8a02923b41742ae491584d613b42d98c3c8b1f198c2ef858f0835242e27685a718792426232845f1471240e0208f088a3b147428f864a91ff041413f913e9173087c45c48fd8ad6165a479c21d122d23c68f580ed12412336466893491d318b42bc48e791ce27241618ad891cf0ad44ff48e58b42041c7dd90a0911b09c444648cd843a21ea45cc867044224d21dec56b077922ce565821f043a2452458c8f7043a28d2446c28312b109d613a86ac910719a40164875842a0874458478189921d8a394c21f042a1ca23a5c17d04251ca610e88b8866f025c04883368e3b14fc03047198c5e18fc2ae47158c2e14ba387c02700c91bfe1c691208d9716cc8f743e187c21b2a292c52508720ce237ec4c50a1d1b3e0e9901500860842365c56b0d8710d41de46b9a0f202d2358c59d1579086e0cb808104351a2e13d82191291053e09482bd029d18a626485968c4b087c11088a88703128486a4169878201ac4e140bb84420e044b040b5816a05a405d45578cae1b9c37487610ea6155c2e0461f820a1ac2151c6210545181e0ef81e30b8117d6269832300fd0aee262859682db0aec0b645c9923a25022dcceb11b760d2c76245ab833e43da2b4c5210671159e7898f0f06323c322afc50b099d15461a5834519d9151e1a58e9e8a830d446df8dc3067a37021a8c3511dd20d04773435186960d42249c4cb0a5d121e261850e888f16a413442a19952316c6238447054231d43a586f719b2093460242a1978a01dc163817f030e0b2416582a100b2295c36182550d7232342438feb180a05640a389b0890f01dc0fa81f7172606f466a44578022001407a444780ee081c62344318ba614521f3c53724250f960d980710ce109d613a88aa87af128425182b087432f848c78cf3068233fa1cbc3891d910da632a828522ce3fca13bc0cd079a15841d3416d84ee089c2cf85e51cf21b3c36b816c86c7305c7e68d2086c304dc0d5847702b90d5622a87548447115c21841758e521c720b8c58b099d05ae16585470c95057e0d4815e805b40d42ae40178932187c0ba816b092e126c31480170af605c40168223162a1c5420a897516460d544c889dc86ab126c1118171092e00b424c8b15082a104414c8016856313941844223805a0ac4111841106c1088e1588355005a005c1118299a0ca1662111c2b1005a05c400b849306c6199c2f6899b096a41ac1738179088a15ac03582f11372148420384cf05320e84111853b0d6a11b460a814717bd0d8e1588355005a005c8d485910cda15a42b591da86c305c44734355805a05c420a8ce8856300b40b880170936126423982f1056210542e98add0d9643ac45942b1805a11d42398540853305c424d8adb070e2392016c02d0932125424d8171162e005c2bd862902d605d430f8ae11c860a6420282b107d6104c4bb8b2706aa22cc0278fb104de09fc5488ab286ab126c24b8495163e390c5708833198e1394628850f088a02fc6ed88e914f601545c08b7b040e2e12158c0170562174c21142b182e200b414c849509362b844598c37098a2c4c24c8b170816125c58f8017056216442f686fe856300b40b88299092a126c5708e4309322c5c00b85d715220f9c4bb827515650a6617883ef002d00b624a817109362b8424c8b17002e15ec314816b02ea187c4bb802d164e108c1f7835515ce2a6c559402d892a05c424d8ae10532277c24c8b17002e104c2e98b130d9603a417a8fa3005a302c18d8b768533)) (q (ReplayFast.packedGroup 6 0x195c225827f20ca0dfc2f3849705ca0b9c1748223137217043a187450dc21f0c3aa82910f8d170617282e70a6214cc1b287c286f737441bd8de28447093c2a6844b06fe037c2668199056a17048d082230dd641f494a8221043e3dd4137827d0f0e43f43c64223856a179c17182e90445170613f81ad056a093c32b844b06fe179c24e80df099a0b8c17491a10b82420c37582238d521b84820822301c60f3479245c185ce0b94948854d0896132c26382192456030c546818f012a25043f3859b0a661d121bfc52d10a609fc17282e720ca199c12786570f92037c41e846d0b820dfc948883106e6133417182e923420ad478e8f0f07923c8a1bfc7c901be20f426682e305d20dfc3cb45c1825241ac3cb8221056a0bf226fc39b23d912ae2ce859f0ff910be29985350c3e262c3f0442785ca0ba42ce859f15d1093e127827f81be108a12ece41079238a2127c0df1086097412789b1106e037c42184cd00260b8c00482e505ce0ba413f885514f626442c89017250e3cdc1e680f71c5109fe12789b1106e0b8c1738329250e3cba127c0df1086133417182e910be093c54d886320ca1f3c13f879d06ff0e340408de31ba246841bdc3c91bd109fe54d886314f6215442f80df10860b8c17282e7252220dc1b983291e5e09761768828849f217c06f88430926199c53d906520d621543e7879d08a602041c68de481df0b9c1748f5c81bf037c12e879d0f7203bc255885506f6173c213885b0cc209fc41b808921b6093c3e7427f81be109c42d825d0f3a262c3f9827f182e0dfa13fc0df04ba1e7410b842704fe216a213c0ef01be1ee412e879d033a109c41b88290a5a262c1c3885f0d7a3de426f894886f7037c3dc825d0f3a06741bd883713161fcc10b89b110be20a483e839300aa1bac34986ee86ff26c442f437b81be09743ce842710b60dfc1bd442781be09743ce87b901de12ac42a800f00120b94173847f08222134414806500aa0be42138d7686f73de46c5425d81be097442f85c110b610bc83187f284bb037c2e0885b085e1fcc12e87b9034203bc266801306f6087c3ee8f791ad6173c81c8a611985173e06f82b31031170607785b78cce11fc835442f81be03bc255885505ca09743308b5b0e661c141bd821910be2f24617883686f709743308b5b04ff1cfc3768f791f95097606f82e505ce4a441b88836849f04ac22885ce81bf03bc29682e505d218ac364837b0b82093c07784ab05ce1a64148842f0fd6029432c84ab01be3e64253844d0f65037e32c849509560b8c17282e705d21cdc399869d01be12e4027825d0f662c443db87ad09f214cc7b28f5908561d0212ec4ab05ce23fc40088050b6e1fea06fc7330e0a1cdc3b086590f561fe440e810504fe167c8dd914101be1b1c303801b04ba45dc549442f8cb2125400782e300120b940328f7f0daa277425c8733034a1eac41388230ff2207438281050b3e14cc0448679085e1d020ffc2e505ce0ba431b863903fd1b567cc8d630f051b1e0d08f268b6f0e247cc87330e0a4534194908f07d63d640b985b71eb51a7e26980cf09b61b1a315c42106f7093c07784ab099a003c26584c700120b9c208884710420c44315925113621e54032882f06f601541948d828c57093c077841110421a64461800f05c6002417281ad13b5170612780ef05ca0ba44f688490d92200c3da827f0a5a274442c87ef0c561f2c36a869f0eca170427c88248dab1ed40ca82e505d21b24401810501ce047a315c8030956214424b89ed099a004c11a86a7102a179c113862b0daa2a52403c38b0f1d1fae3ef8adf104d1f7e1bb838f106912ae23c899a849f093c837444f83523f5a127c24f20ca03ba127c44f0956004c171800905d203d43d083fd0af616747bc865b049d12ae1ff80ef08fe1082227c0ef0a5a196c144927f033e041c2ce83ff01de0b8c172844f0af63ec402784210d32419425c87c0889f0ffc077842100260b8c00482e920ca11fc93e42d985ca0ba42ce87ea81df113c43187bb05120db4266859300260b8c174865b1626067c3e880ef07fa038c8f383bf05661a7440d86e7026a0b640af879f0442085c10e88610fea1f7c38e9131055218dc10782351f1242da077c19f05120db4225848110ba35e425587370d3a1d8408f824d01dd1d9e160828517e1113e3b384cd0996131c7bc844f0f722c443278f9b0eba27fc3da841106221264566874122c6201a566c5350a6e1edc4d887ac93ff2c447cd875d0c9e0b9417384950e6a1e8458087b30bc61d04298853715cd113e4ff8f79099a164c16091350dce1a74579844f0f9d27fe7bc84cd0b26195458948078bc6201a3b3cf79099a164c3b387b90caa2c52227cb01159a215442d844f1af11d9e26685930c9e16041608b1913162c5c2ce8f73227a48a43c187670dda474c5f887b513fe124a58bc4cd0996131c579831108222c5c3da4af38582160432782e305d248a4589819f0c4226e41978b0108960ff4071845915e52c6632787a5245216742cf87e0962f0b040848d8a962b44d437386eb0d3a1cec58987cf159a2c0442d8855089e39aa589c01305c600241748145246e03d49254acd87820b8c1748acd07fa1044071884d020e0efa588c4cd0996131c17282e90b3a167c18886c90f4d2c3e29b911a960311ec4ba49ed85ca) (ReplayFast.packedGroup 6 0x53622580fd01860494072824f05c60ba430b877b03fe0824241814d102a072413e90088413037c009800901ed07fe06f801300120ba45df80f681fb030c07e82090926185c249820904a60ba41738905024a037c26682e30ef607fc2448f950d4d07fe06f8013001207fa104c2e905ce241409280df099a08242c889730549082609280df099a16542f782e905ce241415e40fd85d20b9c48280c3024a132c10482230a5e17bc07e82bd8c32199c4bf82a585c60ba47658ec707923ab207ec2e3024a0ba43bd82e7120a037c009800901fa0536127859d024a0b8c17382e9090605341cd8eab1d760d146da414d90a20e240a6422381be13342ca420981be13342ca84930bde10bc17482e7120a030c09280df00260b8c00482e50ef6088c364884708a619f41048848844710bc00980091002114c33e88030413199c30c81ff890603da0e4c2e505d2204436487f6829b0a1464f40c384fe124c0728a7b0186204c09280e5049e0b8c17382190fc6262c34c880b12fa2032061d0db0432088453d812501be133417182e705d2030c3cb878913161e4419483731e5e3d542ca83c91eb5030e09280df035a41ec06180950432004c17180090f7a1f9c1b987e501ee43bc3d2412581ca093c06f84ab101e0494422814d1082195c2f784cd00260724110821f04321e4c3eb87d90fd107260ff82e905ce241441e81c90a6214d486487e883ff0e1440f41c9892e0b9c1748eb91d7e10ac0e4414d81be04942968844824b093c17380df05d203944078905107a12ac32784cd0bfa164454d89b1105a0ca4092879306ea381c7ad4125936220b417482e7120a20f42f1849720c61fa429b87430e1a30bc1b7881e81cb03940ff80df024a1f141048991107a1164255824f0c9e17940a68e070c021dcc3b082850b7908260ff80df049e0394327814d1c0e20fc23285e50c023f7c3ba41ff84460824072824f03fe2722111c24f029a049407282090f7e2644152846b0afe193c2f2859d0b3e088a152c46b0c9e48743b987610bfe488a104c2d9054a0b9417486c901ca11ac127857f0c9e179409284cd01be05342c882fd13221f1c24c82bd0e8214c417182e505ce0d943e18209202d0bf617282e90d92037c20c42d9854a03941278125137226440ff89ec854b094c072846b049e15fc32785e5029a0a942ce8223884e04bc16c822321110b662658329159e187a152c2e505d21b24072824f029a124c559846b0c9e17944d882a51062211c15e87410a6e1fb48318f730f2d0af632782bc854b11ac2bf864f054a20bc2198727057b1db490e42a588d617941aa82238e4e1db430041ff8bca069c4ac417589be05d41aa40e5829a0b9417482230d92213c09287d1049e037c42282a501ca215c3aa839b0e561c7c8a487ba81cb053406f8845024a1f4415282e505d2088c364884f049e26440ff885d107219641b884a70e6e1d843dd81a70cb20a3c07242a5889625d44b94223829a04943e882bd10ba264442b824f01be21141118809054a20e419482e305ce42f441542a5892e0b6417282e705d2262c4d887f510c20a9432b87430e46137c148884e857b129413f41ff829a04943e8899105ce0ba461580df03fe1062152c5370a6a20e44d8886084470b9c17485e10bce30ac42b412585fa0af42f2814d028a037c111848f054a13342c8824f024a20f41ab837f05ce124c6ef89b113bd0dfe040849322b21e4a1abc2fd057a093c32780df107e066c56b41258c9e0b8c17382e90afe3d847b68f470c0a0d141e581250ee90bf60a284cd01be05342c8801305c60024173884501fa381c0768e411c760cf471842a588e211b4422422384fe0b9c17482fd044618dc2248441173a0a9217ec2e705d218b425884408447088c88882a501be0b94174922b1cfd0a9626680df029a164412782e305ca0b9c24989b1054a1e4c3cf87910afe376480b834506963d6a152c14d092626c4040844b0252133406f814d0b22093c15a915b0d521dd415288450c9e263a152c2e705c60b94174913310720dd46ec8de307923742111c27f02f212d411182e5030e127c26680df029a1644171843d0c96124c7db8e07098216e438e878f043a1f4a111c185030209fa0a6c14d14f609fa104c2ed0f8105361bf827f0cce037c17282e720ca082425a906b02fa0d9c0a687c50f861e14229832906ea3d5a0a6c0df08b605343c9882d01020dd46f2414d856a116c12784cd0996131c0a68223062203bc3d642238cb60a3c3ab42098b82088c225827f20ca0dfc2f38497049e037c17282e705d208244c5865b0a5a1f3441a814d065210cc4258a730dc216747a68f5506ae1d0a104c223041214b43f842098446112c13f906506fe093c10487cd137226c43e185370cb61d12104c5c10446112c1bf824f03320ad417e89b1029a0824417870706de2082104c65b025e179c24b859d0eaa1cbc37086ed0dbe1d0c16b82090549053615a8199049e196c09782e505d21b2421482d50dd61aa4370814d086603a43d642fd856a196c09782e505ce0bf494888350e0e0dbc41342fd8f363dd417e45c18446037c29688408447112c1bf824f01be0b941738657044612ac2e085310a660d9441644ab849e037c17282e9095517062f3849705ca0b9c3a087450e9e20b44c592910fd21bfc3c94223849e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c171800905ca0b9c0cf9291106a02f420a8417109603ec42082f901d6239471283211c6502f617282e72522049c061819f00ae2014082808f05d2216433082a50fbe0af402785a7017a103a084c00f0212022c09541098212030c28682e505c612e4047412b8212030c286808f03fe0b8c1728890824f023c02b80c3099a132c26382e5024e1edc5e487a70f5a04ac3da841520c60c443d2928507cd04ae17281270f6e2f243d680570f4e023c2668013046a07fc1bb915f19a60b0415987a10f761a9c3d44127811e042406182e305ca0b4412787b6811f1eac09f812b103a015c3fc810503fe030c0cf808f10560b0432a91351fda48848f386eb009e1f04075873b18f6207c3c78417247a2092047c19f0256207424d80570ff20414413827f0fca023c2668013046a049c3e086a7025e0acc405413f904e015c3fc8105030a05f409f852d105504fe0cf81ff0582195491091e70f82038c075815b08962b2c6bc8824825726c4413408f810a023c4c3881c824f07fc0739103024e04ac09f8822825f015c3fc84cd002608d417486a7177e202c411812f0d5e446213fc0c3021239d4413420983fe030c17182e5097217746ab82cf1ab1015e06180570526042600481b881ef19843be405781ee04243ed87b703fe003c17184c700120b9441380670a26015c1b88d56821303dc06182e505d21b2413f820901be3e144c581088413062c4c382e505d21b24084d02b03fe0b9416c82090f461e1c3e987d5021108260ff82e5043a1e543c1879104121e3a16cd02b03fe0b8c17288b51a861e3c3e980530f5509fe07b827f0186037c8318f8484ff002400780670179082602b82d8824707fc17182e51dca0c84779410980aa356207bc10905fa082441a81090f6e209c17282e90d92212c17e812301ee2164330819f161e43f43f840f785ca0ba4364884b03fe030c00982e30012105c1048827108220d413f82f914e63564772899106420f2c07b41239096041c0cf81ff01860b9417382e9009e048c413869b0e360a9442c8417041220d417c8ee31dea18745398fed120a264453d88e6854b07fc17282e7054a43d217ec109001e00243cd806502121edc17282e90d92212c08381ff05fa21643308be9104d0bf63db82e505d21b240ff80c300260b8c0048417104e210413f805514e6355c6ac899107960c4c07bc0f71c290b6617c8d588213003c00482d900ca030c2d4822305ca13345e4852d0b2e105c061850d03fe0b8c17288910f562094415810923f10b6606185a9216e088c28681d705ca07fc16c82fd06aa1e241b687e500aa0dc21b6c1ff05c60b947728eef1aae0c743f243558186143417281ff05c60d547728eef1aae3a3c18e82170f1d0d56061850d05ca07fc1aa82170f1e0db41b8cd59062a35821b6c1ff05ca0d5e18b83231ded0d560ff82e71d260d146d542fd83fe030c2da82e305ca1e943c182171a863a5c748875b1d1d0b6606182e505d21b2426684cb098e2f242968597082e2b7416c83110f561e943da87ad034e2c3a16cc4cd01860b9417486c90a5a165c1f983eb082e07fc0b082d9020e0db44f787210f8d0b6626682e90a5a165c1f5801305ce02f416c8fb508810b660ff80c3099a165c20b83eb07e62b740b0922108ba1f044c4896685a3003c0048064859f0c4c6ad427f83fe0b8c17282e91dea3bac18b8d5c83ff0b3c13f82d103fe0b8c17281f910d10b460ff827f05c60b9445b42cf85060a043d142a5a5221f7a0ffc1ff054a0a0c10e87a283ff07fc16842a5854a0b3a168c2830f050b3e14187a503fe0a0c10b878283ff0a0c0ff82cf0f4608543d242cf83fe0a0c83187a3043e1eda15ec835100a2164851884a83ff0b44167827f050609bc06184cd0996131c17282e9054a09c43d287a704321b242d487b70622088c5e487ad161e1ed420b81fe854b0a0c137827121fa1e9a13fc2830f55093e28684b8844719a428685de83ff14b42cb41c985ca0b9c1bc838f252220ca0a6c5a92535049672e841a81cb18e430c40df8b5209aa061c0e505ce0ba4061814d1362037c2128905101a0dbc4f840df824a030c0a684cd01be088c2c889b1049e0b9c0e481ff0696378417382e9079237720ffc2e305ce3cd42bf883906de20aa0e4c22301be0494061814d099a16444d8824f05c60cf41a082a50afe375a0a6c14d024a037c26681ff0b2a07220ffc2e305ce0ba479783c91ea907261738f5a829b0494072824f01be133417182e705d209fc0a68425120a29ec2c8881b0afe07fc79e414d818626c4092824f01be13341118591054a15fc17181c902990a9642b83291071088e29680c283ff0bb44f840c3824a039406f82e705d2030c40b890510a607fc42c822314e60b8c17282e705d20a4441a837106523cbc17688268447093c09280c301ca205c17482e7120a214c22981ff0b06037c17182231e7e46b47a14223849e04942c180df099a165417382e91ebe0cf47b341ff92ca049406180df03fe20d43e6801305c6002407b87b72492209a0ffc0c305d20b9c0728817120a037c0ff820985ce0b9494841ff8f9a0b8c17382e90f3602040ff8a731ba6377419e8de283ff0b9417382e9052107261a28f3c829b0b8c174837a81fb3b546e240c3824a039406f84cd018603f4249814d1336204c22985950549) (q (ReplayFast.packedGroup 6 0x646138886a80ff01fc37686490c8a18ec0c886330426179c0f781b9000608440e8421380fe1bb40c6826f0c8209ac1ef407f8dde06ec03f8213047e09241378641031a09ac31d8189022631ca109c26f00fe19040c686ef037609ac31d8189198208ec6438113855e445203fc26f0c82063437781bb04d61bb425b807f02262e9436681df04e2249a089c24b0492300a03fc18d0dda12dc13786410dde06ec1358675074219140c8849d0942075c1098f9104460f5c20d83c107d21bec03f8ba519ba1b34675831704e2253a03fc6ed096e092c6048b79181a135418b8035022601fa37dcbf5049631aa377c6ed0dde092c1248c030daa30a2377c6ed187e1b5460e824719811bb65d7824b048e1bb403a8cc08ddb1bb4320826f0c66177c0c681bb215d1bb65d7823d048e06ec1378c730c820634135863b031215b415782328dbf19d436f83a08dc30fb45be46df87d61a6a366cca70d9a307236ac1ef1fd51b3608d8ba48d630a04141892a8d5f139c28946a58b822f3227ec4f909fa26b234dc5d32051065e0cf81968d33069c2ce82508cfb177414e4679a31232ca33ad18f0cea33c41a68bd280bb00d401b805c8ceb0d1c19f8bd68cb3293c2c08a4c8b4b16942d184ae8473119411c45bf851216fa328c02d0a1212ba1cbc44d072d18ae15b8d7880c70014031461f8342039c23491248c0f0a14059c5810165054e32a84710102054a302c4651d79180610b821d140d0e9606683cb07490f6e1ed82f08a070c3c25c44d99f4219d460c825309b1065e08391e6829f065c238814e816f119c05b44d9a2f2140a024c04909b10b4e3288581050a180c85c82d28bf305042fc915507760ab22ffc465072d1126224815a8bcf06ec81284e700e9173e04f80148127069404945c183ee3faa2dec6511fa916e631f86310bbd169e28680bc89d313a459a4251850a0942004c0091105168600487808abf00242af4171801205c22b1c0091a7d153e0048c508a8700242a7402d801200b229bc00921bd137e0048aa0899f002469e44cd80123522265c0092151131e0048eb48983002473144af80123a0a255c009201912a600490e0894f0024946428780120a1a24dc0090e9912660048562892700248ae4483801230ca23ec0090a851176004912e8893002487d4441801240d221ec0090ec510ce0048fee885f00247f341638012058a215c0091fb110a60048716884f00247ce441980123e7a1fac0091f250056004801487cf0024267412f8dce1b8c36886d7025d0ed631c855c8737061c55e437f8cae1ac2195c1df06550af632d82bc86fb068c690413b82760ed200bc01718210dee00b8c6486ef005c666436d802e2e7a1b1c0171a010d5600b8cfc8623005c64042fd802e327217cc01717a90ba600b8cee85cf005c67d42e5802e3412171c01719c10b66004901c85a3066c81e42cf93ee1b3215ec28f24fd054e0cf8152854b16b43b442a3851248e2148c283246d09fe16286a484bb0e2c7ed425b812e1afa104c47d02bd02ce32a80b283ff005c65b40bb834602ea0bac5a102e907262f68618827f0e2483f412f8546096a095c1ab0902056a093c54924c9048e2028ce68197487c06591568243171c2e8864a82130fd47d141018b4a13ca077c6690bba1572061c0090be617dc73140bd8a7a1382033c7291411015e16082bf13d5004e4588221043e227a007c8b91199002602b80ef070a019c0778013021208240618b7d017a04fc076800f001201943d08b9d1871030e07781090412019c02b81ff0186133400784cb098e002417282e70826105c3da831100ca197494887ad034e362c58782bf0f4a42543d040bd8f5e019e077805703fe030c0078009017a019c08081090412019432f90e5024220fc41d87c50cd641ac7f6848305822112090c1010012004c07780bd00ce03ec12e410181de0e1402b406780ae030c20b8067072607243cc40678186104c20b884900ae07fc007800905ca0b9c084820900ce0194948883305f21c2c0958ef2817b03bc02b81ff0186003c004865d071e068425787370d3a042410480bd024244fc37d806700ca104c07180e70202041c06184cd00261ffc3e385a903524a648258236821307fc06182e305ca013c25c85dd02460c5c77440ef821203bc097812684bb03ac09fc1ff01860b8c1748e3d1c2a175c12e412f8896015c0ff8821025e209413f841b0f562c04083813f0951049e08480c300260b8c00482e90522105c4108823103e03ec3d580eb0736049c715833d1c790a4641280ef00ae07fc148827f15c10a46084841a84ff2b7c40340ef821209fc077410980ae07fc06182e505ce0ba4364841508260a443fc881f103a20943d581050cba0df4084427f83fe0b9c1748425088244444ba899b0c5a05e425a89f10f8220ac41287ab05721a92077c0ef04fe015c17488211046207c3c7839b071a114c7b1427f80ae07fc0618417104a1e3c127c1a506c504fe07387c081df0b941739291027e2084411881d01de207a09fc0c305ce105c4e18824825f015c2a68a7b092504ae1498802824f07fc06182e305ce0ba471c8e271c260f242eb8e3a821303ac36340bd80ae19740ff90b10d2a03ac41d408f863a3b9202bc127001e002402b8065011e04243cd80550411015e0848057100a049c04781ff0186) (ReplayFast.packedGroup 6 0x1f36696898c8f973a3c3e4c34b1b551f1e3c38eec8f8b09c414189268f87165c47e841b098a30dc20747c1a0d203023dfc2bf0566271a3ddc7bb13f11ef62368471167917ce2f989d68b3f2c1c5558b0513a6167c0cc82508f6306643d847bb93f627040b689c68f232f2420583b50f211ee614a8a9f052d161e118858704651ec632a87b08f6f2afc4cb8ad513f6039c70647b58caa46cc7f947338e662c1a3d9d0c705291ebe4e58d788f3b37947ab83451e711e465e48791080a15e425745f3938a27640b689be883339cc2f9903f0789013620c840500991d563ce8f310ea91eb61c187ab9b123ce41918f68899f1434332855d0a76133a304c2070c1106960d280728f53069c1b447a7833e0da61608368866b01ec19a47a5808e07423d1c3191b0105de03b81768f4305c4178479f85160a344b6479d9e723cc46ea479b9cbe078c6ab4799868a3a723cbc34b1b5901f60c1807d084d1e562268467134d1e2623287888c830abc09c864120ad04ee00a8c7902751e4e23489ce8ca7194c81d479186062f2213dc27b14210cfe1a6833f0692373a22fc46708be268a3c7ca4308b626a23c6c4290b211e2623889a88b5f16bc279478794fa3c0c1a58dc48f0b36ac74a834b1d1d1e0e26680c28f030b1c02e477d91921dd63ba832506423bba3bacd57063e35823b9c2c907ce16c40c6810e8edb0a1449b47699d4235140f18e508ecb3ee47c846818ada002213ec68112da09f44a7433d8bce0d2c19e8db08983063426047639e7a4234714475b914e0154514445d8b6209b2156c45d05590e061638073021304241c0475788422a447c84755867a377a3a7c4290b25045600581148e9b3ee46734733958e1ccc555426384c619021dac62d07691d168f588f113051d0e02381cc82b706a40ad426384c609840fe47418b6201ca0e9c04303a51cde39b88668e7f14fc1658669099a01ca39bc27b11310e7e1cf88da87a30f441e245f3878a0f5473943818be60f9a0d2c3810b5e0f9a092c1250845024e0d280930c4230c2399c16d16091cbe47d88f9118205b4465472b87ba2e62394c3cb07aa37aa06dc0db203d1c9e6cc8d9d0792366a391c4e906191c866ad8f05063a3bca2d8c5b10b5a0f9a08ac0110229176e2e685db00e51c7e76f8d5506423b6238bcd3b1cfa0c8473d470b863e3b62383c2a1171e0c8c65e4705971e310c49e8cbc8acf159c50c8f21062a3c5a255c4ab055d1bfe26685de8df73b64377cedd067a3b7a376c4f308551b363668dcc8dbf16a42ef46cd815e02ac6b346b3837601dc0c682630a360f9a352c41319cd1a6e31b862d0bbd19e628784cd028d19d630884288c971174157464981aa005225fc4bf01d603b443244bf90e6039c44543a7897e14641d384250675191610b88d8842b22bc10a889c8c83063411a463b93963b7a0a1c5ed0285030e16380c300e518ce29e92408bcf36bc75483411d4d17564348a67121917161c790ba8aef0a4c87e456fa09222ea29bc13d2185011e023804300b90386070857717f10e962b083a489ab135482643c58a6e0f1472383cf1c550f161e183c51c6114de4388e488093017429b80748003000402444e9800213a2224c0010891048600081208a3b000470b451b80021472268c0011281128e0008faa82d700040b544a1800221f2216c0010859127e0008b2c886700042b74429800235921ebc00116e10e860008b8c842700045a641938002309a0c6c0012199036e00080da831300048674177800240920a3c001086504b600085c4822700047db410980023f1a03fc001085101d60008fa680e70004325405d8002064a01cc4c50a2500c61498420805f04b40bb401f9ee200e2000c2130cea0e84000801f189646c4643401f800201fc10986750742007c6438c831a062e240178be700ea00c467b8c768063078c018807f0d4a084c5fb801b09a60f2c1918749175a314a017c07f042607dc7fd8c771776127c2519189068a31f200fc00100fe18ec0c4849f09460abc00f81f71ff606e40028007046e46f42648bed19ba0cec1a28cf8803f18ec0c482af031a000433a83a1093e128c5f38baf028e0f5c00f802f2312042467c80731749007e5d7801f07ae2f9c03f86a5022634246278ba519ba40c417080cd036601c402e906d0e910f5e681807e828f18ec0c482af00022fb4089c07f0cea0e842b6811280e7051c00f80731a120334170807f00ba0f5c0f58c3f18d606c48cc43d79ff60d1466e418d800233042b6807f0cea0e8431d8189055e044e8de8233000e06e41498b2a8003044c5d7824d1786127c250807f0d4a06348ce8113175e093465c80cd0ac20b845f384d10062007c62281b300e20f5c359800100ba340c5c843d7893e128c28d8678831b084c639824d17ed044e03f81f71ff6044c1268cad1786127c2519189068a32ca089c07f03ee1a947fd849f094630245d59189068a303a03fc21300fe18ec0c681890c8231bc1eb8ca7191609345fe8baf0daa09ac08943d780fe084c637856d0c82063436f8075037609ac119863b03120aba109c213048201fc12183d70baa2ebc5fe867507420fe434d43d7983a0f5c5e645d58cea0e845d785d507d640a2109c07f0426091464590b31981127635680eb176d0f7e00190b487af1704653421380fe322c60185c1175d))) (q (q (ReplayFast.packedGroup 6 0x156433680ff0a0e2f3c29484cd00e610542a7809f0a8215a4398807906d5027e158830f0016027c2b486be81ff030c2ac866d012224740df8bcf0a5a1e1435880ff153a17843e288a7115215fc44f45e1818619b404887850a2a2f3c109852d0bc206fc52d84450f8a112c454880f0f62220207fc66d01fe1112358c1bf0f8a2272340c2c9054209e41768a0e86271a041e48d87062635ea340c5431b1918ae1898d2282eb24e44938929126205d449740ff87d61e32061c0c301fe19a43158ab90b521a042ef462b818607f4140862a8ca712e4358442d8582293a085c6bf06ca027c18740c381fe194c1648ab901be16a408585590cd2030c216465381fe1434048871705420a042e98ca50ca6090c8b68c6c8e2f03fc2e9850d05021c5c3e287790a1a024410a85290982202c76847178ab2141c74687f90b96051c0618ac28ca71dfc1658c551716085419087fb1025044608888108c9722dc3ff81e503b234d41898d328b0f10149474543862636021a3c2850b0d03fe3ab862b012213d42ac855b037e14a4296864b0ff2108454885430ef21c5c3e280ff0a1219441c0871f088a2f3c671818d068e0e0c76840ff9132229c43388a3112e081c07f464b8a5a14a40df84f5012221bc47088dd11c6068422285410f0a1f1423281b5113a40cc28486210c962b0c32947f99d1e20346a1462b8f9a07f404883b5037e11142a088a3089614840da852d11520abc315889a8f8b1f1440a834b0ff1205668981db1b41204e6c588a29023027c4bd44ab8f8a12aa407c881058622a2406c3211d29023e777808f1aad202e1c383831145045e4628117072209f2132c26704ca16c40c5852100f920260c5807c900f01e402e48058506201219ad01320920cd2402c28513290ebe1d7888490070e0431b9130900316341f347fd95720a0210ac2150ff91fee02a87fa8ee726143b943b788660eda249c53f09251ffe3ff81d903ca34c23ffcd4703be394a3fec92111391fee10b89248ff3356c0ed8e608f8b3a3c6ab81db1cbd0a0614087c48437197c10d40bb913a287c05d8a268f4b05dc3d2426b9c8609aa1e9c3d304691a5e84f819a837f40140df8e9489db084c1f3426b95220c2434b84ed04d51fce86583e683c31fcc0f081e903be369a367c4e70d9d1e6e3cd8eee8fef16c413347f5821e40523f9cdc71a26078c6d04787833e21b206ec0dd055d111622287871dd10d9614383648fe329341ca88a68f6f16a423e81008f3b0b0415f89d8868f244c15b88ce867f0cfc3ce87b7068d1f8e6cb83411c39040608081468faf184430587408f6f0d3c44a463583061eda279c38314c51066701824d1d890f4e06c87d6878f14ec27943c588320f141e983c6885f182c0bb842e868703ac0cb41cb8c8618d42ef40fd9daa03f43f183431b8104060e581008f033e342b680dd01b21e0411947ef8e2a185c8cd47ed8cc6177a3f5c96301ce273a3f4c22d04d91f9e8cd852e868f37441a38f2e8a8b43ac61e854504b51f96314852e8edb0a04141876c8fc73b546df47e188ce27623efc4630a5d1f7633186fe85bf2bb44b18a6b05be2a9228dc51b0a5d1f6e33186188e830b243a047b38f6636941a28e7088c7130c289446188c611844ec47d9937a25123eac041011509ee10c8a0c84f309e413d47d3882a12423e3ca17056e28e227fc17f02b113f627e89fd09fe26aa3e1c28706d51e7e3cf89988f7b3a2c7628245848a380a3ddc5b109951ede0bd8158818719a406142df833e0b7a0fdc1fb0cf916f622c85bc8eff1f543e9419b83361dfa29bc0990a6d05de0dd81768d17195c8a342df8a6a1a2a063c2df018d14060f185008f6739a473383411b45179e3de846b13f5167e89c87bd13cd0cf619e85e71d720d146d9413982720aba2b3c207112d088e43a8222866f3c8c78783d51c3d088e44f82171409085610e82148123030411187b718ae14f453382730a72060419b87bb01221ecc2a0858b10d20fd616685668123088c0c080910cda167c016822d07e91eee111818100763c223dbc0c10446060401d8f188f5f0a0c14089328eab109c134463b8c7618221e8c34d0692372a19fc33f0ea90f1e1e383d11e851e4600581d08ee728dc147892c898319a42ac84c08e1715642ad84e70ee518ee14589ba8c13293414789328447030411190688b3f48ac38c9298844703040fa8222865f193c1974223844603040f685292456164e2d8826a8b0f0a0c4b642238a5a088a255c4ab1cf5088e11180c089573b943048e5e84471f040fc8222888b1e1c3e3834d1b7d088e06087b304461f0401487c31f222e741da84ab0b0e11147fb80c90b260fcc7e8815f0c76167c781463b93ea1eec94084710f6d161e11184210f663e44014840521b22f248c48540888b1f043d983b50956088c01487c308422e7431d85871da23e44385815f088a272c8c486fa8e17112c1f68c390b3d18ee3e087b3076a12ac11180290f863e44210879123ae46d41fe844b0c76167e7c887af0b3e4a043858ee08f87108c111c52d0445169e141827112ad162e1388283129d088e06087c10f66169411185a50b4e19a491586510b161f0a3ebc0dd00b91f5603b81df03b22e0a3e9c07718aa076c5c5427b84f624b213cc28b04f2254a3cec7550f391f4633485de8f9f3b8474681e71aa9) (ReplayFast.packedGroup 6 0x1b1a068c099121a0cdc068806686bb38a471f83231a49034604c8337121a018429584b903d60a5c2118421059216c43eb80d1080a13441fe433787a212e2065c6ad0d7a032c48042df816202bc68b418988b62d5a0bac18902e90a56243852e84c3182c308849e8133026465881f70131086e93587390f7d082e1ea8ea8839f0b64106417b9caa3b0c0f18d4a818f38fc7148df91be2380c71b84dd09a6081c063414383ba079c69c413d9efa0e341c488dc82030f4435b40c39d8237940558d8881772c2c10c8a76813302ec04c91a70a5e2fbc21e851f020244c406087091586030a080c0c1017602648d3843d17de1c243ce80c39b5a1e6474d40bb837601dc04c80bb018619ac2e6851a818707ac14e4099813202ec333829d0dda105c2eb906500d6030c476817b20ca11d406088ed04361dec8e181b8818702ec295809902020a742eb8667027a030c25a413d8176080429580990202443c23a918902850406832829d0b9a175c20b86ed052a199c12f810111da04f40bdd06b02d2086a080cce70592105c08087b70c72082c072857908ea12cc2504143824e0cf209ec6b7037601dc83286670966183c0a187a50b6206140da836706b9049e09e821d043e237a061c0e50e95026604c80c30bae1fbc0608704818707ac04c852b01760304832870901860a4c2d880d10e0a11fc20f821b0d9614743bd40c38e12419414b8417082a0b7c03581690ef611d41dc80110e85026605d8667036e07ac3ab905f07a21cdc106820f082e175c2e6906502f6061404c812700d6112c80980c315da273c4b1865f0521030e06186b5136e03b415c87e281870cdc13081cf0ef637bc061850912320dc43b180ab12791226366876e859f0b3c1c485c2849f0884556413d913a088451340bb818202ea09dc2b314bd04e6369926a817702ec09c85d722f619ec38480bb0bae04e48bd85990b2a15ac82f85af067d02ee09c826f017614741a486530ef60f141b88919089602ac46e8d7924120acc15f88e3118e436c44340bb827204f4384905f1efe093c05d81b703d610f4106820f013202743bf91a70bd2039409d84888177098405d43d1a0be390c21e8abb0419093e015918b0e0504f6137813d07a204e403586c9005603ec55b80d7049e2b0a1e8cdad0a8e3a6a1abc1eb1fc10d2601590f284c30984707824d1dad098612082431c81093e5df87428177359c79081e7017504f612787bc827304f429791e10a3e04e42c6826102c244c42258ac304de0f446bc83aa84c30d5c2ed866f052e01cc13090570691163616585db0ead04e68c585a1027244c43848ac307a104e680181390693272c38483d0849f0d24340413d8a5604f42c686170c1618444008177087a1c1209ec72f049e1c24397847d04de0f443889049202604f43a147118e221c9c3df43d184de0f42127c24f08fb12140b043d187a23a7a127c26f20be3dfc20c87870312093c80990c9030a11f4106871f03d60a52127c7bf049e49aa3c3c8dd22e6221a20cc4191d3d1cbe1f6802b23161c0c382c7090cf70d248388ec0869327346d783491b6509b633d8c1881a346d480180d104d90d5e3978077054231641ab87048f07466c22e82968eff06140be81588eaf0a7414b81b703d61cde52b87368e07083c21e820d0c7e18e416c80d50e051d0e2b4833c8e6f10f4106818b0fd20b62397c2c713951ac658582c313a9173e6ba83251e910f461e8868086bb1ac4039409b8136173a021c04306d50c0e1ae9188850f0a1c18147299ed63cf41918d8c8e4f0e24935471f845640e2318c36b013615a2072c63101c91c5e3ca878e8e2303dc3df45af928e4622181c3030b5d1bb620a829c8d9b055c0aa805c8d9300148c146b182ee152a16fcaed05be0e3446b421b939e2bb4535821b11ad1a068048ab085c30b6c1708f368a23084c288465395d62bb412788d68aeb15d4898443f884e09b203ec42300fa0a5c20f86670d92186421585ed0606462419f417b8c3218e4376407d8a3a0a5c16485b104da1b2c0bd818b00fa1074250843f0e21192e2ab87868c8710cc8114641a286294a2f0c46d08d626ba2e4c2b315a115fe16082b315a9014e4b18a2100a6235a221c1370885147645d90490ee102d604080b487a70f4c119923b0a390f4e1578641030a48ec1e9456f8c6e18fc32181a4839f15bc61041cd98f20cfa0a1c1cf02ee17bc0dd8077039e07343a18177001600340a14509921e3d0472283c91c5d12ae10b899c84470bb411143718e4e1ca44f08dd686af2e3c62c80ab178109e61f9859483131b3405780b11a2905d66d68e9f015a3512061ce8119323a2204fc1890fe5012602480c303fa027c336855d0a7a05d432941e1882a0c2a0bad28f04d61054509409f809207f4048877d013e03fe0df889c813f1e6c0f0834b11a1023e047835706e10126061866d0ab2027c2868509009214a42578f910e8216c42ba82668093027c284850d0186156433680910a9a14b425781b70f0a06fc07f8a5914b606ac6118803083e16645618a910e5e2f3c2a082ed086615a425585c9001601e47de804881ff3b7c76c834b1b79027e06180ff0afe105c34080c30afe0244336855901fe141c2948417082a1e0c29684a30982153c55c809f141e09e432582ed02ea1cdc02a83871ad915fe3b680ff8186)) (q (ReplayFast.packedGroup 6 0x3c521bfc2c702f2061409a837e84c3149c1304441a44a15ac2204631812a0312309c66d20a918362268459149d027604e912c8b43039c90a416b82d614ba155d0e70555144e46b838b15d5010e673912d008513b6318918889ab408430f41138ab6044c10984cd0a29127e1ea84d4890b07bc357447d8a2e40dc02444638b521fb2217c5dd0a2910ae6738fb900f9103e0fb8d6e8803024444643a1834a16820a1c1430ea10e6e2e983eb09da16420b1c073024243b40b1437d80821c3a19bc2210d720df2111c2850506252a092c39b20ca14b4092836f04460cdc01c852b0742000c38743a198be0144032803b008200fc3dd90e3074221a413a889087431c242c58e9487374194296812504460cdc01c80510952057c61c84510db10dbe16791d70279088e832852d018204f419b803921b6088c092c1251fd60582111c52d00a214ac0fe816b04461df448684b907a20dba111c3471dbe06fc54c416b8cc610bc3ee4125a0ca14b419b803900a214ac24287150c2a04920aed065084500e601c852d20ca14ac11186170c22182c1d0813d066e179c200850f13c6127c271816b0fae0e6c0bf82c700ee326c0ae91d118c631fc12a88aa880316242af43a1896e3e2c63d4223844608de25b80c0844700e40db90650a5a04f4295803905e6179c111850b08561214768840103de08dc3c28ee912f23c1c7808703074108de11b8f231d3e3c3c78e824b0792387c3818bb6846f09241668ec484470bcc2f390650a5a04f4295850f0dfa139c86d8ed1046e03642c98232807300e47f5847c807314b428b8463066e14b483286630a5613343068513007204f411182130bda103a111c2a10446318a306c4b71fba14ac266852d0412118c01c840fa0ca158c24c902d09ca134420d8efd081d118e27f81610a5a118a27fc18709fd0cde19b82f089db184c306842909d9187e0fb861e8d03024481b80690091129e14b84a7053919d60858b7c8cdf175c35145278cca182c29385590cea13b2330c221072602e22abc2210aae0df232dc1071875192e147864a8173067402a865b051e350405c465da0122c0a062d0690189195e32b865d23c5195e525865714990f8e1f1916e8ca71ff43b64645911a44ec2d346259b923bc41a28efe8c3f07bc0fc80488087461c02181d484470b2c11182148bcf14b402842c385861aac43242c381020b0c43f45cf8c8a29b22e6c93f042e21ba1cfc8d5118e0e7c47144a18942079c0ee8d2e8b8718bc47445bb81220142139c09104e601422d7c5af064a1e8a2d7cf5306363642204cd8d1ed60c747a840db8812036a231c51708c629fc3ef84cd09a116b631085ba8b4313a4187454b8dfa1652099c1331359114630b8450863f382418f8d1e818f2abc4a880c6828f152c0a3442b88561f6a2cfc3ab081d16364ea838913a5160e6a28e51006a3a6c6a285f51d4115f618b8e3289e713cc538455789f2155a2b7c1e31d99151e0e0910e8a3b3e242bc45099a8e02b46d744fb9a22078c6cf44bd9b1a37a40558ec4887b16a421e44b385662872061c789018626ba250cd6903b639920c4c18913ea27ec22c89f2893b085c500411f8b3e44e42f340c388ce293a057c0c3015e047a245c2070d7501e603c87c2890f185c3f244518a56185437f42cf93ee0b3a0c4c467031109e62e98278841304dc10443af88f60eba131c62f04c50136001804c858b0b1430f42d385820b4a16ec2dd0d3d04ce5238451149903ce3648133045d03c607980f10029037611a80dd046502be05880af1a3510f6404826888073bec77483451b85045620181150ad1072633384750391100e24588070ad1043e26285ad021d0b6616c8482875718bc2b74371900a0e2c54b433f86e20cfa1d0c3c9176d0dfe01583a086e30dc470582471d450dc6124824b1bfd0dbe35e82890d590d9e0839220867f3a3474c824d1bf906262388188866f3e9423e431f83c637b217bd02100a104f625e813c85c30bc402841e18c4a23cc529411f9a9a02b46db410b800e3a12081c38506de0e1c47540d381360daa063caed09f62bba028cd0300a1028683d81e08133103421040518182014203ec3d1230d01460288cb103ee014604c826f00a2028448684b900fa031c20a91ab234e2fbc8f0810b0611031e25c82f70d7a034c20889010b3a031a069c6bd0b322edc2c180cb8e52173c18f83211b2101f604c890d00a2028425c806705ee09bc03e8293082e105435688ab093a24040cf81051afd01f605080510132243435e806700c24194333852b09720bdc45e826f052e0b243eb85b10e8213442f7839d24d613e432b81b70196104403e40d181a62572063c6bd0d5a240408384030e4a1c6c350875d18760dfc7cd89168143014404c84b9013a10543ab409d95a60274050830a80a30264137890d117a01442eb833700ce0eac14986ad115612f408281a10e52093412186c7023e187488f4051866e02644868067117a07ac028890d0d7a12f42978bef23361ca42be824d018e1b6419f40518132034419b890d0eee06cc25c826f097a379c03886bd0cb60eac0a286ad0846108423e840501c60b848a986950d8e01447f181030d110cde19b809881a3026419b890d117a499c04c88bd121a0cdc25e80d100ce026448685d70e5209bc14986ad075622ac12681050cc2) (ReplayFast.packedGroup 6 0x78e0eb8ffb1ae5077e0ef817b03c6077468741e39a3a077e800817b83be36e412a81d71ff63ffc1a5817a83bf075c0ef8feb063d077e0ef822f049a1da20efc25503ae077c3e68ffb1ffe078c27d8769048239341a780b11cad098e2b5872a83bf07a40ef8e5884ab353c27d81d71ff6351c1a58d4a845f35442b78e5a83ef3c3c1668ee8831f063c6cb82f107d238841a68e1e831f386c6cb834b1c3d061e131860282ff0a247e74159833a30d461d4139893216e2052c2a9030a0aaa041c4b9009d01de74a8ec50496380a038cec309b63aca031c5ab077d016681081f700c602441648059111a086416482cb04e20a0c49d405980c602440528255054231045de8021177a01c403b8c8902721bdc63680590d8a1a3c15f808282733224163817f030e0b2c0ac813880c7095414d80630542063c117831505920b2c38782750082324a117c2cb009d063e165804f00c6095414d82a1058e05fc0c383150a5a063c4e584ff045e19d20c7c18f02fe0b246448caf008244745ff823d18e21e041258cbe8537018c27a807703760b2c0fe80491fba019a12ac06305420b2c681825516fe0c8c027425580ee081c12a82a100c6134c27a807700a2340c2a687070a022e3a12ac2a1058e05fc0c382cb0bce272c02782ed045e04ea031c077058e0b2c1b5806318ce2f8c626820704aa01446818091174202ac15988ac84ab0b34650406380c607de150829b1765018e0fb825509160dac15082c702fe061c165804f00c60bb45db822f027109563c5825486d70a845e0834b1969095624581f7177209545de406389160a8403b81bb0c8e063c02484d51206018c2a8836b18f1095603b82c90596076412a88ab0c3e127444c429b8696318a0fbc1f70535122e25b8fdc88d3139c3fa44558372001c8de40b187d619ba056c4bd015a02c46dd43d38c8228aa1d8ca21043a235a1a1c21d09550ca644e8375143d0c9e3b48582858b0b14190857c858b18ac69240c5812e06b406242638c3616b2026c00b009908562698684839703243c141478c7e098a05dc6ab1239024e1c6837515c5013e0498091042a051c05d804f0f4e49da0a3c0930122049493c8215009e49ec08cd25515c9013e0498091042a072c0279261082e4194874927908da03a408c806b057e257a08cc0930122072c0279261082e23b429582f1099a179c3f684b70a1642647ee8146809f072c0498091024a49e4233809301220854252819f01220afc14180e709161b9c375869d0d52030408c804f22450a8e25480be8397024c04881cb24c202ec10a91f9050644d41c4836f0dce1bac4ea869d0d52495416241cb8126024405d82c10396024c048821520420a0c5f786fa8397177404982730395085649f821912d5072e049809101760b0433581ad11da06dc83d8215082e177c34d86ff03963e8c2d483d30a42162c3778526842b024c04881a7882e1f92049c7090126069c10b85b2834f1c2404984d6823b0ec420d4093812604740d382c10caa085446b82a3082a17341a185ce8547401c15185cc842b085c10a8a6b14de11542c285e3154e17320d3c093023a105c0d39006842b085c10a832714e9085610b87090b661c2410a85b50e3a0a140d182170cda0ca48b28a5d0dce3f143b0859b1f350eb623b85f8834f024c08e84110b9e1674128819f0b99024e0d383ad200e0a142f8863d11c60b042c087670d322f7437386eb0dca173c46d87610e761d648ee88d71db60ea480384a5089611a48aa8887118e25c40b6862d012622fa31ec52d0e1117c638482170f5216ce2968a76875b0eb4193c3270b990eb638483ad09af14b447143ad8e1208542868669094a157429e863d23f217321acc271117d024e16490070e12085438e811d01260a142c0869917ba173c46d85b300e617c43284093842a1c2410b82850b020b045ee809314de29ac1d6865086530adc2f285fd200e068c10b82850b020cbc2358a6b0822135a193c2150e122a7c0d18283042e1c242968a7722ca1bac386873b0caa14c431c853d14d2022491e811d02a60dd44d98359064e0ca48398a6e8b5f14f4204c0910c7901e619c807906650c962d7840886330c6477b831b1ac10c6618c83251ab1159e7c383e7038e08d21d5c3ab0d451476073819689070254241448ba53e2fc4581442f92d221bc1ca896a86bb1c3c0fe4317862e4084028851d1c310c5e705831703ae1a7c69581db03ce07946fb8e4b1c32139c21743179b3a1a7c695854d1c1602ac18b8df7006a0d7426a8e4b09ba122c6fd435d862e1a7c6958e0b015637dc70580911bf61de42b343178d3e34ac70580ab01220d7444e9021020238c418b8e3486bb382c0f5835c8d3f382c83481f506bb0d7470c451d9c160d761668e22832714f40c942c3858611c423289d285871f8458340cb83ea135438c83b50a5a024429483e9097224341f683d907d6032c28e88bd0ef20b0c89884810afe09341c1835c858722f44e58a59055e0e1c0da8de70d3e0b0a28ec4f119ce12bc209851c8a47148c19e46ab89aa1572351c4cd08411a862ae853d0ba91a7e02a83870d2b34646b683451b051a2620f8473084109a62ac8281153e3e420e9c3f319be01ac8328b868317062c13481d28c5f18e4442856489b31bc426c86f282c718bc31b863f02c5149e76c8ed3047e)))) (q (q (q (ReplayFast.packedGroup 6 0x43c095803f0cda339452d8c23030e1aac178852283ab0244087803f02560dc438c812503aa09bc7c8834709763ee421180c900ee44741f8890c83ab043c01f80911f2209bc87e8223042e2a5a01fc26909921314137812b0cd21bfc3d080bd0ada0a84087803f0fee0a8c2c583f50ba900fe13484c9098a09bc09586690dfe1e8405e810f1cea15b415081d51c8600fc31a8446851b013c19e403fa4b2162c01f84b884d304ac00441d584de0494095810f012216940ef87d107e6165c0db86c90576465415281d506b9043e3b6826f025614a414085a90fa20ed4004873f0ada043a095c4d502561db20c1c28d051e24e2095c4d520d209bc095804904d215640c186690b52139c26a82fd84221acc0c541838b521354234866909ce1aca095cfa50256060c26a826f23821a3406f8280830713540c1918d1b1d060e7d2812b04de141c33484d514fe4704359868d040104ae26a826f142613547d28e2d206e164c5488183084204ac20f403d89be079a01dc03b007a0d3217cc46514850bd62bf844d08ca1722151c4d501220a8c1ae42ef9e7a3cb418d8d7485d311ec182835f035e10ec02e42e789361aaa172c1d31d890b8e33686aa83a3135417a81fb0ba61a020bbc2851245029e0bb81d0802f005c053406f9d2a380c0388d4b1d6645d48f4806e855319243aa42a3808207f214dc53f0d5505ee26e84d880a7014c0bd415d82ba166214cc06b20ca1d9420e42918a260e0c1c388f484c314fc08784eb009109161228b0713a611bc575424588c21e4c578420987ba1a0a0ffcac3156e1e72096c1ff093204b20ffd1ab03fd04b6130860b025907fe24c850f04120f9a067c4310ba602ee26a850e804347442b6859706fe404a00bc0bb052207fc0108017174e0c441fc917b0042175c11d82fc8177033c173824505d602ec122802105f20a641a282e8853314845cb801107c1033e17c824500420f2c1d186770dea0a4430b834505d22fbc290809105320d8c3a480cf06da0b8c62f89e5008214941d081210962338a14cc61707d6156c2ac85d3076d0a4612282eb0175091601091f106ed082628f812c82270fb4154836b19b6101c21b807280434084172802105fa09240ff4021804202ee17c8355069e0dda010c0510a520dec10482e505f20ddc1a2802105d202ec21c843505ce0bbc122836309aa044a122c31506460b8c3ea836c8177024424b849506660ce482f853d000a004406980ef017619b459b890715fa032c300420986f60b941bb8209079e0d52104c2f907920f5410487c1002e0b9c85683e284130b9c24b82ed068a0ba42908b97086a317c46d80ab06d9080614084470ed9076e44480a3077104d60ed8309053604d42fd41db80020c2a0d6c4810531004e3ec8013040a04620c3c71d0d55046608c87c082b706b4318413f848a3a2a09dc28304e2254a08cc119027e070c09d80950122030425b91d902b608443f285b882b712dc0ed87ed0b46158a09fccc3023104ee08c8423012a438c1004119823204fc542813b01222a1c32f894302b626d40738415030d065e238829082b70464048813f150a04ec5438943033e0a0c94f86e50eb2197c83282a3151616f4541847702b610540718187832e2a0209fc13b012204fc4a1819f150e0a0c94f86eb0e760e248b985ff072e26d410491be827704fc048813b057e0b044da91bf0352412c1a486a6827f04fc0c389b5024a0b045454187857e04fe4a1819f01222a1c83e86eb0e76061c542813f0bfe0e5c4da8a8b0413082454141879286067c0488a8720fa1ba43a98a6b070a1554299907b14f104665448091150e29ac27c8943030e0a3c08c82731e09061e5358091070a2a1a08cc091150e197c4a18187023200e44da418792862a2c89a86eb0e1a1cec25b8091150e197c0c38a6b0b8a2a1484c841514f22a040838c252442021463d89b4830f250c54591350dca1d64373876105820a0c27a8091150e197c544875f030d058e02a8a2480b301640b143d780b2471a0c9c0590325098602c8260874301641d0439b80b20e6a089c05902250efe02c867881b7016406d43b780b21e3208ac05902290e0602c851086d70164321434d80b2122218fc059076d0c6602c851a859f016426041a580b20692165c0590e9d051e02c814685930164391404780b2011a000c05900010b1e02c84e8855b0164224412180b20482155c05909a10aa602c843285430164214429b80b20f5a109c0590425063602c818c825b0164096407f80b201fa03ac05900e901ce02c807280bb016402e427b84420e543b5427595b60dd446b425586321c82126c0590cca17b4109422fa2d2164210fc21f04f5079e02c84a2821318dc08441e588120b3a0e7c005039d078e294853f04221de40c281c307ce0e042b882ac83bf01642d2850d0cd214fc2ef8429095e070c3bc41dd80b2176a0edc5890905073e00881ce83b3390c24284b882f7352c1788d47069634420a1c1d720d205ec0a181dd03c6076c0ef834b1a69050e0ed81df03c605ec0eb8d3703b21f342508feb1a52093412081431aa606e400282eb00a214a422a904906720d146c241db82f607943e681db0286075c7fc41db82f6079c0ed822f1bea0934250422f83ae3faa0f1c17b03ae078c0f381db1ff639b20f1c17b03ae078c0ee8ffb1a61) (ReplayFast.packedGroup 6 0x28e0518a511166086450580b1a0d2113a051c08d024a295404d803f0c09026e1608a54811b02341c588a6811b02441c48a508117021c52a89ad0122054c4534087935a295404387c1114d021e84d8a5081070a0c1c9805515b205cc0ac407b80f624d203fc93701ce26b203dc93709f224aa038c3930aad01be14e804880db0a0c491405d83ca001a02dcc790679016629e80ee80a31d3455c40478cd61b7a01dc66d076a339430982c9010500be29e84f6802b026c00a802f0d7d00d629f853b0a7a1e44932402f80f60172012c5a90995008e29f853d0145008604880510401007e834805f011500762088a40803704a488b4007803a00d400e83db003a007c1ec8e03000e00940108e95058e0eec2028eb307fe352c08d801b03ae00bc45b867f00de19cc0f78fbf1ca9007e00e83db0cf5001e00e83db003a008c1e08047000e007c7628ea9079e3b0401d91690d860cf201dcea9004600741e08047000e007c76283d51c060f3c76085d914fe044a00fc5d3019e08bc1de824d0a2d001e00e803b00460f040238059000e035c1d98e03003e0c147d18ea915820f547628441073500ee00e8023078200ea00fc0470ba6007a02cc4e5080a45c4184800d203e15cc8b4863303cd011e01183c1003a011c202803b877600ec701801f04c60b1c74a404780763b0c00e80251a96007c131804703d23a5200fce0300463b1400f820a808f00ec0128d4b1d863acc18e801d04c601bc1ff916b041100ee00e80358056435a011c0231fd6380a011c01d048a0f742b58ffb0b2a174c02c401f87b6007600f801d1d8a0fbc1f5867a803b15ec00f83c1004a408400e40218606380a00ec01d1d86008c70183ed0cf5007e00f8ec50042380c01280351d7e3aa41e4801d1d8617041248e94806b00847d28e028043007c01082f10045008600f8ec51d7e0f3401a401f9d7e007c01d802103f6380a010c3fb00b63aa41e18ec1004a24340108e951f5e011c2c5405b9fd6174c26a854a8077074c0588e02803f00ec70183fb00b2174c0e98e9504f215b400f4059804a0074761403b806a174c2ca856d048100d60128ec305e20072017c2ef1a95009601282651c050096012802f1d8a00ec1f8803504e6009201dc025005e3b14178906903ea00d674a830b047e3a2a017c09107e601ac02c8125212a475c0ae86290576174403f4025804a01948ca802f07e219ea017c3ed0075007e14c8598803b352c75484f50e921bc4360801d1c0600ac00f8e8b01aa00bc74a832b1caa09247628feb0ada3e3c8e8814705b20714154829f0ace39dc0368519040500be0158ea90e920c8c26984f5011a39540a1817a803f0074701801f1d2a0b941218e9e803f08ec74f401d81c600747458035047a3a5200ecd4b048e3aa405887490de21c4c339832309ea0074762802f1d6601c401b91750e7a007c75f82770ac2016c0d98e7680b703341a9871305f60b74036832d074e3ae200fc4f51f8203841298e550286007a01ace03027e0c52017c7490df21a1c37887131f4209bc00e84f505b608941ab83171caa050c75f81b104da00d40de80cd04ee0e942fa867100b6021c0ce802e862f3f041ab82531832395218ac0b11d8909261248e9e86173aa41328e0301aa1b84760834f1b650996132906884db09b43a44303816209160718418816302c48f8867a816302c4120ce8b04823a7a0fdc3cb05e23aa2011cec51d7e091406681fb1a963aa401182db081e22dc7598db3093e00dc37883e51ced092e27280ba848b092c74a41fb83f63a5412281d102590bbe45b919f1d650b1e11e8e8a84cb07d4123ce95048e3a7a122c24b1d89075630581d48437091446b8aeb16ea2bb2109c8e3110e237439a88e080ef080401c8125060201dc30a860f0c2e3e44267852b08a213d410983bf0a62099423f82c680ef14ac10086150c1e1d0403b85b1097612641f381c706b901de2d882010a5a183c30a874100720494180861705de11fc09e821b0fba43f4030904700ed086e298844b09ea411c1ec85790456086c0c7824b1e450bbe100852d0072049430b82c780d60b1c18582cd031d0b1e035833e855744ac58442658b1622342d3838f0c89080601c8617046e0a0411b8039024a185c295845104020aac8238f9121fa018419f42018b623e4201cc0390a56185c100847f07da0eac1558265009e0cfa132c54903ca25e2100c12500720696035812b02af03ac3f5415591c2088458440398c2a183c01c82ef238222443078615058e1df461b852b187a06947de9185154647042a0403988a212dc0ab85590a62055427a8039018201ac180812b0e8a0c2c2a941578c1e079a0aad1c108f211fc30781e7096e1564060813d02ca0c0c2014047808e09bc0ab802b040203cc213404782aa055c13280470daa09bc7dc8125005607b40e3803f07ee2fbc21e8503068d0996137802b04c90c461248247062d04b609686fd0b12469a185c4bf04421d12182c4c30175043e0878a8e85f3079c177c21301750a962ee84d505390a864bb853d09d90a063b68463050109a630682f9149108d611885750469085e4848a4f08d628ca05dc0bb0a29014e83483b100a504ae70a812b204238420eac61100e504ae1a58d9481db0e3c8dc40eb81d603b448f410f85de0c842a1403f807e043c0ea8420821f)) (q (ReplayFast.packedGroup 6 0xbe00782f3000600bc037c4e10539003e08083b5001e19a405e8e6f0591003e834806e800b41a429483b5000a012407b873f0539001638c83c720d214a429683b501220bcc002800f113a22a4057807f017a1cfc3d087d118f203ca057c2f10b020fbc192400f801e02ba07bd069009203cc14e80bd18f200140dc40f392ee03b48348091204203ca057d1c1015d03ce05a83291406227419e87b30d2a081c0558da881db050c053c29d0d6e0ed433480ef014e00d400182f3016a0a32071d0c50ab90176336805c818f1bf4125836481870aac47040b989aa04b205ac869013b12e4681809c816321a42dd809d87ea2242041c42302460ba41fe407b80f60e441c9899280f721ec1c7887880ab138c05d401d800203da009c0390c31003e00e8125003a112c03d800f042e0274009846b00aa42fc0f04055927222a409b81ab12c228ac03482ed0161004e04e801d001e085c03d844b125a227c02a807f002628841c380b88027003c00e8217089642fc00940559472195444f892d082a28bc510810700aa020c00983ad007e1f1c7f640839442227c49690bf010628d2058c0551a8d0276007809d1472114c524409d88d61164518400f80f602c4232800f0caa228c0d1842d0186188404e80b48187003c0588465085a01ec32a809d0162003c03d8465085a228c0d186590c121ed205ac25100fd02764518413144a24cc3d78a3b00aa483a007c0b100f602d4061841700fe031c04e8867001e068c1c682d30c462522063c07f114a10447b98a3c8187105c3b640b594b60072058c07b003a112c45480b1016a42fc52940b5882e01fc49c8661145502c603d82691152293c1c580b1050624e2058cd8b209212ca03dc07b04d2007422580b480f7024403d80b101c6030c23580c6818702441e940b1889600740d480b1018601fa071c01d0352112c061c66b096902c603d80910b6a02c42358119146a24b400987730a6a2992058c07b0896007451c818308a6292409b8a2b0b6a06a404882ed0a2e25840a8407b8122007420b807f00f6294c49c8a2b07a60e1432580b1043d01ee00e841700fe112c048845901861e9c03d40c3882e01fc05a85bf126102d609b815e80e3038c1b0401d80e2030c05a801d08e2246c04ec417033e0da403f401d80e2030c05a809d012226bc52989390cbe065400e841700fe16740c183d31e9e05248d1409d813a02d603885e1134611c451c409d80e2030c05a891b082e03cc440841100fe0a3c4cf894d226e02741a140b580e2030c238893902160072038c44b01da01c423681090e2e28cc15f893301f2228c2968a4b12aa088484186eb0d26058c05a40f98122292c32f8933032a03e42098367147503e60488a4b0cbe24cc03f863b01f2050446982d50dce1ba43b08753144a13cc27c914481f303e4809810d11a63caa086c3990752452451d41098cce112c835807108da14b4084889f144202041c38a35144224b402a8283066d042e20b82bd00fd0426038844b08da116c08488c302f203e41ee81c8821328c451188a1021214b452241099262198420b807e80e303b422589a900e201ac48d85a11346267c176866720d60bc444083871c5101c607689a9021216dc03f899f1102246c14780710a5a26aa084c0ed082e26a2076c44b08ce1e5422f852d123606842f689ab0712267c076872d135601fc27e828f0d15027604e89a081e710444d240e99b2636ec1ea8dae81c3068c46e40db80ce001a06ac8e3160e09ec58540d3827a001a00dc2b90035033629682e0818b18b40844093870e024a011c091004502fe3859014814703cc22b409b84de194a04bc2df0a11021e043808da0420122045c53d075607cc21040878a7a02440858069054606dc0694001894a022c048808d0116026c25281e5012e021c225813701460cc40008b5d0c7202fa000c087094a0794225808b012e028c1988137013600042f680bf875e02fa000c4a503ca112c043808b012e028c0d4813700020cc404880c523560c3a051c6bf0c72424204dc08b010e12940f2809b026e028c12d83310896106c062c3d7021a02fa051c4a50896021c045809b026e18e4442811d014502fe0d482ad10ed028e0d481e5012e036c1eb409b81160244252808d88ce0e0c2c6408b894a04f4296838b08ca0e0c471408787060e2c1c4844d11b6024457f407f811629440438219141622cc03f815b1499021e0458a510cbe01fc526808720ca26b40cc809b05ae1bac354808d014628dc2258475148e2b1407489368147026c03f8a4d010e41944d68a29011a28dc23682ed05e23c4204dc07f149a021c83282bf1359021e52a82c100fe29340458087126e067c528865f05ae1b943ac8a550b7a307c523408d8116294403f8a4d20ca26b484186eb0d2624dc04685b7114e1d6c05a408d8116294403f8a4d14520e4c1bc88a7018a28b2045c07f149a022c4d6906514aa24dc04888a70346026c01f90691fe61b9c34e8a290eb6196c51f8411146e0bc4176829d1aad022e0a2852d011624da03fc07f011a028c4538091010d028e49b807f14aa023412e89ac80ff02344d684a50a5a294403f80a30fe222cc8248133057e41d2051c07f20d202fc809407f943602344d68129094a14b432b8a51056a0e24233807f05a10236046812514aa028c49b82830471) (ReplayFast.packedGroup 6 0x1d4052800302aa029c027828500ea004c47180c91921004e00190130bde05e40c280a5218a1e04009407582aa029c1428075024a0272053c127009e000c87e400d8442224c556927b009e3f0415f91d3013e1b9c04c823304621b4492d84c50992003406c905f15ee0c342cf40a3844a0ad4094914f0dba1aa40a7409f8442029c01d809f15fe05048098b0b02a601ba04fc04f014a1094110804f024e417c5718537013e0abc0c282110aca028a04fd0c50c720a9c10781c3013d029e110804f20be2b8c89890490a6e17dc19d8aff0147024c908409d801200ea00bc37306b5002603780090132005c082824e813308845644009917e0024463408b809e14fc26a852d000643f40ef827d013a01d4045866d19ca0b2c70280990146120481080fc81472b0c13e88ef0be502660018b0d05e21892045c04f0006077c29690fd013a02640458732813b013c86281e28133417c0f2408b84fa2b0c6c5401781ce0ae400b4075917e2384463816d11c501be4b5822110dd006e00d810e80db4954037806d0052015a037c06d05d6007c0378091088a370c1a8820117dd01be175801f2456001c01984b70122330c02782ed013a24547c8813b1216105c209858f17de1512036c0031ab6359c166800680bb0004817405b89ca0ac420980ba80b3172c18c4057800e000c0fb4031900a325c0188223016e2a5a016c02d080100860108bee809b14bc8f0851f02410116015916e807727541108886806305dc144806c805b162c1c785a6804704b415280cf09ce07448f8804880370f54162400f801e27a40358745057e063a007c983001e2bb447b8125168219540d1913505061b9c375869d0e76196c8a58b33167610541b48b3e801f003c5a08983226a1bac32a801b1666008c0cb89e880471cec011800f1682105459d836f2435006e0078b41130644d4373869d033e006c92a90928047003c5a089830f4e2cfa00dc2831305003e4c1828300060494005c06b0e8a04aa004c1290506066415f8105044e04bc16a861b0c3a1b6c00d4003801240840014009801e1d5a001c00f00de0bdc26a83b50016002429482970046390c001802d226213dc1d0830d0d960b8c02e84c5235e108c02780cb02c1008e68182f7001600240078125012201bc26a80b5009e017401d8981217e296c8c481ad161a3adc6a880ad11a9003e03782f709aa0ed40058009012239d40ee85d7000613dc81080b5009e001c2d781ab1302296c20a827503b61dec24d802b01461922005c00305ee0244037800b001e3e942a384d50a7a157407783b519ca002488e8125084610841f680f112e237cc33d804f117a0bd43d6857e801f01bc005854705ee135429e855d01de33940048125001e12bc810816108460f647fb83c10196170c027825f045607d456180ae801f01bc00582f709aa3394053803080170bdc29e87b88007000c17b82f300460a5c00780ef00160bdc29e805a801f011400182f305ee01bc26a804d0a7e003a026c2f700461ee2022c02300120bdc0378d030096003411a8045052e45f402682f700460a5c02c82f7251e03ba026c669009a0b9a011c00305e60bdc00485291a060034005812500de0a4c0e28493084e072c22e8023008a00b4088804d060e12bc02b84230076017402780cb0399015e006800300de0bdc26a80910cda10440c680fb0e3a001c2ea877b04e900b609284d5006219b467281ab183e04d2011c00d0006129c7c582290efd002617b8091001200ac0168057035e03d403a802301dd015e004802b05ee14a403784d51996115c07a829701ae16c421f81c7095e0ed40e98578807707940c38006805b0bdc03784d519ca002401580911f4a442c22b83df18f200ec19e4009805a0bdc296809100de09bc04580b3030e19b402b809900120e1c1c18913111e181c488409985ee01bc065852d09aa00a40f88421016a026420281cb07f9002601682f700de09bc296808b0166061c02b80cb0cda135481087ab031243648aa800881670bdc03784d51cea2a7c05e8413009e4a3c01a408b805a0bdc037800701162a7c20b85ae81170bdc01680910166317c17b902100de13541da852901220cf433d856918f22e5c23986890a7a022c20682e881670bdc016902100de13541da83c10a5214b40f5833d0cf606d415789cb015f05d4193405789aa02443ce804f053639d4309864d04260b0c02b819905aa1bac39d80af071612b2057cb0701662c1202bc9d307163af2016c2f7012200b402b82f100de1354071866d19ca184c0c386a1015d015e17b806f09aa0bc429680911cea2a7c05e8057015e02d453388bc815f013c13a8006805b0bdc03784d505e214b40168e75153e02f45c380af0b0e4a3c3e983c4815f02d402780eb000e03a41a58e00805b0bdc178852d00de13540578aa90cda00b40c381690ef61a4424740e385ee14b408f849101220a4402b8f1e819b1e5c74d40af819a1662053c4c5038e0a1a037c2f70cfa0012017c5eb0bd2157c34d400f816a013a004c9cb1179001638c9069000a003c00484e10fa215b48f88260801f003c017879f006b408405a402f805e003c00290690122095407f402f801e0014834852d0122050c81080b50f3e06fc3e788e3056e15043c2804f118e00d4071400fa042003a002c02f00de14fc07680a70009))) (q (q (ReplayFast.packedGroup 6 0xb47fd8016805b00b453f820e805b0014357402181260dcc016401380260082036c01301b500fe009803e80d3004c061406780260642018c01300610196009810280c7004c06a405f8026086a02ec0130601014e00980d080a3004c09e404f80262962025c013097d012600980668083004c5db403d80262a5a01dc0130d7900de00988e28067004c437402d80262352014c01311b9009e00988e0804b004c443401787a2005a00cc1ff1d190036006806903f2009c0328041005202d4016850500320d1c3c24019801a01a40fc802700ca010401480b5005a001c2828c5f0066009400c858b0f9100b6013800d00ca010403481f9001200a405a402b800a000200fc3eb000a121a00ec06b02ae063a000c001161625ac001800905060b047464001803a41944b5800300020a0c005401d803a0a0c4b5401d9606002400e865c80030024000800f8026034a000c417161200044ea896b08220af457b400192d6000457f90651616178c20b8b0908b2160455340018002105c000800f161641944ea896b082200ac57b400f8002104457b800f082e25ac584864f020e0024147807100c5003e007896a80030004581838b0059000646f801f161616dc000401f91be25ac32a82c1226a1b9c3b0801f0822105c57b817f161100060368b03001211e42f6872d068e000432e401f80da2c0c004805c801f067c32a80090bfa1ac416b86eb0d521cec4ea801f0076003c01b819b160500ee23791fa806f27542088af7082e00ae15e8b08803f275404088df00270304006c06d001a00a400f87cb003e00a4834922b096e004c05a858b029a0d1a009c03320d2017c915806d122a004c7c840158006370c00382cd1b99001600185292042001426a85590ab60be48348637009211f405f84e7059e062c8304005a04200ac00a80910a9a000c05a803d03ca0d4c29e803b010e001401b84e123fe045a01ec04b0cda005481080b5001214b4672879d184600f2025c02b002a408405a8009019900fe1b487a901c100f68c4833c80770054150403783ae00247478e971d2208543a3867305fe07b46a1402b805614a400a80032042012401684b909aa15642ad82f909ce02fc367863705f900b60048006805700a400a8007001212dc05a40158122000c00a8e4320420df402440158056005483484d50a7a1384673852d000600dc7dc80c9005900de015905f230d00b6001852d002a0244020911d20d200ac09184f11f7a00a426a8ce50a7a0ed4270819318be020c1fe8569091a00fc2a0402b802a41a426a80910082000c1ae4015800600b426a81fd005a000c01b802b01223e9426a8ce509e23ef4025853d095e01f4215822d002a06bc01f877d00121e1201bc02d09e2012c26a852d000612bc810807d21fa10ac7c3822d237a00dc4e58ac3007e1df201bc8bd00120cfa016c53d000a000c2ad82f90496147c16780511f2e0232010c07b085d006600c906903da00b413780b5004248ac06f858a804300648348027005a09bc00b80b500423a9c29084cd00ca12ec2c54021802e36bc1a08056803300b401080171d4a3abc02b80b50032030404b88de8033351c0f4803700761c043438daf012e006201dcd4706e60bfa016c01700063a3a010c017016a19a42ae87190a7614e400187d11d1e05c401f806b02ae380200bc0b50011004e050802c801b002403683852456030400f8033001208dc01480b1122a02444468091088a00842a040098012013c04a905f03020794036400980060024006808b20d23fec024400d8012004c296800c802700240458013002e13d401d821d00fe16fc495403b91c216fc43740178012022c00240138012022c002804f0012004c29f808b0a0e079c01e80c5001a005c01f806f0076014a037c89d051621ba029c21d144900ee004808b043a267c34b8a14802f0024027853f03ce141c062854f007a022c034905f037e0e7a009c0090116013c29f866d0026105420b805305e20014283802303ce172c01e854f063e417c39885410a7e00fc507848f01520f140158bb50551004e004808b206e0012006c009011628ac10e88e2801301bc004803b024e003402780170aee0d6400988e322ca1bac38686e70da222fc82f81d700ea0894052407591be23542998205221a095c46c81bb02ce0834042835b082a3dfa00bc0090076237c006812703ae013c10288c70566417c2bb88d5117e0d642998227253e1b9c37586d10e1a496c037810504ae04bc0b3816f002d00ee0cf806e801300ec04c82b30442068c006812703ae013c102905f0aee2b8c556808904e2089c00489d5024a2c2c2f2916522c21b9c37581310da21c34313806f04ae059c1ba835a807708840068127009e027c2bb82cd01390036093804f001a070401d820d041e0614860403b809e049c00681c100ea08840aa803b1616028c3658f7315ed028e0aa828500ea068c110803b1616160404c82b30bca0cbc22592950dc61b5c0278127001a07040e78547044a1dc40518fc913aa2bfc221862f041d00ee03a809902aa0a1493d8125007601bc09480e7029602ac572400d80ea08840d18155050a049c0eb804f040a2ab405380990566089c0b6929516161b9c09280030da200ec12c925b001a059c1e88ece814f01d41108155050a013c04f809d80260b045854075809e) (ReplayFast.packedGroup 5 0xf440164007803a00ac003838d2042000c3e5828300650076010801c800b00145d44021800a003c0118011000214ac00b81c90dfa092c03c80c6803b4084486401b84de0a0200bc003002e006c331802f0032186200bc00f024a105c03580170036000c19f401b8b8e004426381d48033000c03b4015800a0e02009c0030071002e030802c8003002c00287e70026002c0008011000a005400391130a8e3e4200ac00b000200140018f07002a001c02985810075005682f80108027004482f8005000201b2005c00f002619ac0058005000640848d380510d36011c00680dd03fa026c00c4013882a19ac0058011000a000c27791a700a204e40238042801700140264001801e000400281a700620006000800b001e006c02c800500264084001800d0ee9004e64b83930079002e00780010026105c035800b0726013c025818e801701ac002800300161d14188818e802700040028003070a325c00584112356408400180bb016a30f43be4001802a0074009805d0f3a001400080030cbe00841b48af113b225bc20882bd15f500860108963082e25b2010c283034a104420b8af90a3a275a009c79d000a000402f80630cbe00fc034841300260a0c010839513a60d9c57a4021804a09fc014401d801e0014000801b071a00dc01387a7006500561e080150f3a007200ac015001e006e0088005000619ac20a81ab2356469c61180510272011c08a8ab4802b0f040048003161a0d1c74c4011802200140328021000100460038011002a000c8108057068a0d441668f1a8023003c00d800517de31e419a9189039200448de4019801a000c00c808f12b60f4402040198012006200dc00d001e001400180150092008c24280070012408402b805b00aa105455c82b102ca019c09d80ab00360114189405580924084003800900060034125805480b7003c0249021000e0024001800d082e016c02ac05502c90126810800d000a000c0038009002e07640244059800a0a5202ac0031f220d1c13580b501760154273826680a3001402c401b896e006a020c003005a10ac0244031800a1f9a007c005001e00240208005000640840378031222600343be4031801201bc810800500a20104001824b060a12dc2978165024a00c2037c04100de02ec4f184e7041d01be81083d101690106002806f000a0104007401b8036015a020c0410b9617640388005063101060018049001200140289021016a015c35282ed07a20102038c005000614ac007801700e205ac0244071800a003c00b80030a56142c05c83bf00ee0392033c28300cd01be00b800e809300340fe402d800a012200bc0050092)) (q (ReplayFast.packedGroup 1 0x1c25a817d0022001400140078c1e007c0098019002e005400d4003800e002401a8003001e000400b8667003a07f4673839d081601cc1e8800a803b) (ReplayFast.packedGroup 0 0x1e000400680170cce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26347 : (runProg 6 (evenMask 217) (s26347,get4 s26347 0) p26347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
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
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u86 (R u82 Z1109 82) 86) 118)
  have u94 := (R u118 (R u86 (R u82 Z1120 82) 86) 118)
  have u70 := (R u118 (R u86 (R u82 Z1121 82) 86) 118)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26347 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4452,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1046 u22 22),Z5209,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2212 u44 44),(R Z6127 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3198 u54 54),(R Z7085 u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u38 Z262 38),Z4751,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5488,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2387,(R Z6423 u104 104),Z2387,Z2387⟩,⟨Z3352,(R (R Z7446 u85 85) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z512,Z4891,Z512,Z512⟩,⟨Z1789,(R Z5781 u100 100),Z1789,Z1789⟩,⟨Z2670,(R Z6643 u104 104),Z2670,Z2670⟩,⟨Z3651,(R Z7667 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z746 79),(R Z5038 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2040,(R Z5971 u85 85),Z2040,Z2040⟩,⟨(R u26 Z2978 26),Z6855,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4568 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1202 32),(R Z5270 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6242,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u63 Z3237 63),(R Z7124 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4779,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1452,Z5508,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6482,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3439,(R (R Z7519 u88 88) u94 94),Z3439,Z3439⟩⟩,⟨⟨(R Z589 u44 44),(R Z4918 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1831,Z5829,Z1831,Z1831⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6738,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3721,(R (R Z7715 u94 94) u104 104),Z3721,Z3721⟩⟩,⟨⟨(R u15 Z765 15),Z5065,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2104,Z6018,Z2104,Z2104⟩,⟨(R u63 Z3037 63),(R Z6920 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4664,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1294 26),Z5302,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2342,(R Z6302 u85 85),Z2342,Z2342⟩,⟨(R u127 Z3258 127),(R Z7157 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z4831,(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5650,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2524 49),(R Z6532 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R (R Z7548 u88 88) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z660 79),(R Z4958 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1928 38),Z5851,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2846 127),(R Z6790 u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3765,Z7756,Z3765,Z3765⟩⟩,⟨⟨Z948,Z5123,Z948,Z948⟩,⟨Z2136,(R (R Z6058 u70 70) u94 94),Z2136,Z2136⟩,⟨(R Z3096 u44 44),(R Z6974 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨Z179,Z4728,Z179,Z179⟩,⟨Z1371,Z5450,Z1371,Z1371⟩,⟨Z2360,(R Z6367 u88 88),Z2360,Z2360⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7336 u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4866 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5764 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6575 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,(R Z7640 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5013 u76 76) u100 100),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z2019,Z5883,Z2019,Z2019⟩,⟨(R u49 Z2920 49),Z6826,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3860,Z7814,Z3860,Z3860⟩⟩,⟨⟨Z979,Z5169,Z979,Z979⟩,⟨Z2168,(R Z6088 u70 70),Z2168,Z2168⟩,⟨Z3124,(R Z7015 u70 70),Z3124,Z3124⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4468,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1133,Z5219,Z1133,Z1133⟩,⟨(R u108 Z2219 108),Z6132,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3203 u54 54),(R Z7092 u88 88),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z309 15),Z4760,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1410 26),Z5492,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2396 u102 102),(R Z6450 u94 94),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3372,(R (R Z7473 u85 85) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z531 15),Z4895,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1812 u100 100),(R Z5786 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2680,Z6672,Z2680,Z2680⟩,⟨Z3683,Z7677,Z3683,Z3683⟩⟩,⟨⟨(R u79 Z750 79),(R Z5043 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z2044 38),Z5980,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2992,(R Z6865 u104 104),Z2992,Z2992⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4584 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,(R Z5275 u100 100),Z1254,Z1254⟩,⟨Z2302,(R Z6252 u94 94),Z2302,Z2302⟩,⟨(R u63 Z3242 63),(R Z7130 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z359,Z4783,Z359,Z359⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5612 u100 100),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2476 u44 44),(R Z6494 u94 94),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3456,(R (R Z7524 u88 88) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z621 15),(R Z4925 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1873 38),Z5834,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6745,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3735,Z7737,Z3735,Z3735⟩⟩,⟨⟨(R u79 Z786 79),Z5069,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2110,(R Z6031 u70 70),Z2110,Z2110⟩,⟨(R u127 Z3051 127),(R (R (R Z6939 u70 70) u85 85) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4680,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1301 26),Z5306,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2347,(R Z6311 u85 85),Z2347,Z2347⟩,⟨(R u127 Z3262 127),Z7169,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z406,Z4841,Z406,Z406⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5669 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6539,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3547,(R Z7556 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z690,(R Z4963 u76 76),Z690,Z690⟩,⟨(R u38 Z1935 38),Z5856,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2852 127),(R Z6797 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3794,Z7767,Z3794,Z3794⟩⟩,⟨⟨Z960,Z5135,Z960,Z960⟩,⟨Z2144,(R Z6064 u70 70),Z2144,Z2144⟩,⟨Z3101,(R Z6981 u70 70),Z3101,Z3101⟩,Z4172⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4736 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1390,(R Z5465 u100 100),Z1390,Z1390⟩,⟨Z2364,(R Z6391 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3295 127),(R Z7355 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z472,Z4879,Z472,Z472⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5769 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6591,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,(R Z7645 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5017 u76 76) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2027 u104 104),(R Z5911 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6836 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3866,(R Z7827 u104 104),Z3866,Z3866⟩⟩,⟨⟨Z990,Z5175,Z990,Z990⟩,⟨(R u108 Z2173 108),(R Z6098 u70 70),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3151 127),(R (R Z7021 u70 70) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4492,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1179 u85 85) u88 88),Z5240,(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨(R u108 Z2269 108),(R Z6143 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u118 Z3214 118),Z7108,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z328 79),Z4765,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1414,Z5499,Z1414,Z1414⟩,⟨(R Z2400 u102 102),Z6456,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3395,(R Z7503 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z556 79),Z4899,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1817,Z5818,Z1817,Z1817⟩,⟨(R Z2695 u114 114),(R (R Z6717 u70 70) u88 88),(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3696,(R Z7693 u94 94),Z3696,Z3696⟩⟩,⟨⟨(R u79 Z755 79),(R Z5048 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2048,(R Z5988 u94 94),Z2048,Z2048⟩,⟨(R Z3012 u114 114),Z6882,(R Z3012 u114 114),(R Z3012 u114 114)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4632,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5293,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2318,Z6260,Z2318,Z2318⟩,⟨(R u127 Z3250 127),Z7136,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z372,Z4806,Z372,Z372⟩,⟨(R Z1499 u85 85),Z5626,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2492 108),(R Z6500 u94 94),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3463,(R Z7530 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z645 79),(R Z4932 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1912,Z5839,Z1912,Z1912⟩,⟨Z2806,Z6769,Z2806,Z2806⟩,⟨Z3756,Z7744,Z3756,Z3756⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5090,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2121,(R (R Z6042 u70 70) u85 85),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R (R Z6951 u70 70) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z150,Z4696,Z150,Z150⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5310,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2352,(R Z6350 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R (R Z7309 u88 88) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4846,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1624 32),Z5701,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u49 Z2543 49),Z6555,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3575,(R Z7571 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z696,(R Z4983 u76 76),Z696,Z696⟩,⟨(R (R u38 Z1950 38) u54 54),Z5861,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R Z2880 u54 54),(R Z6805 u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3828,(R Z7781 u104 104),Z3828,Z3828⟩⟩,⟨⟨(R Z966 u81 81),(R Z5151 u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2154,(R Z6071 u70 70),Z2154,Z2154⟩,⟨(R u108 Z3109 108),(R (R Z6994 u70 70) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4743 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5469 u100 100),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u38 Z2368 38),(R Z6406 u94 94),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3317,(R Z7370 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z492,Z4883,Z492,Z492⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5773 u100 100),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2636 113),(R Z6604 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,Z7651,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z734 15),(R Z5029 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z2032 38),(R Z5954 u70 70),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2953 113),Z6844,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩,⟨⟨Z1004,Z5180,Z1004,Z1004⟩,⟨(R u108 Z2177 108),Z6108,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3162 127),(R Z7061 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1191 32),Z5254,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6158,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3226 u94 94),Z7117,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z340 79),Z4771,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5504,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6462,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,(R Z7511 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z576,Z4903,Z576,Z576⟩,⟨Z1824,Z5825,Z1824,Z1824⟩,⟨Z2700,(R (R Z6724 u70 70) u104 104),Z2700,Z2700⟩,⟨Z3713,(R Z7702 u94 94),Z3713,Z3713⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5054 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z6891 u70 70),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4648,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1287 u81 81),Z5297,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2329,Z6272,Z2329,Z2329⟩,⟨(R u127 Z3254 127),Z7146,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z378,Z4810,Z378,Z378⟩,⟨(R u26 Z1506 26),Z5643,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2515 49),(R Z6512 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3500,(R (R Z7539 u88 88) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z656 79),(R Z4936 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1922 u102 102),Z5845,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2834 127),Z6778,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3761,(R Z7750 u104 104),Z3761,Z3761⟩⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),Z5099,(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨Z2131,(R Z6050 u70 70),Z2131,Z2131⟩,⟨(R Z3092 u44 44),(R (R Z6956 u70 70) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨Z164,Z4712,Z164,Z164⟩,⟨(R Z1363 u31 31),(R Z5433 u100 100),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u38 Z2356 38),(R (R Z6358 u88 88) u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3270 63),(R Z7317 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4862 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5706,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2596 49),Z6566,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3591,(R Z7633 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4988 u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2001,Z5866,Z2001,Z2001⟩,⟨(R u118 Z2886 118),Z6820,(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3847,(R Z7800 u104 104),Z3847,Z3847⟩⟩,⟨⟨Z975,(R Z5156 u100 100),Z975,Z975⟩,⟨(R u108 Z2163 108),(R Z6078 u70 70),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3114 108),(R Z7008 u70 70),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4747 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1399 32),Z5481,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2380,Z6414,Z2380,Z2380⟩,⟨Z3325,(R (R Z7423 u85 85) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4887,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1770,(R Z5777 u100 100),Z1770,Z1770⟩,⟨Z2664,Z6628,Z2664,Z2664⟩,⟨Z3641,Z7659,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z742 79),(R Z5033 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2036,Z5960,Z2036,Z2036⟩,⟨Z2961,(R Z6849 u104 104),Z2961,Z2961⟩,Z3880⟩,⟨⟨(R u82 Z1012 82),Z5188,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2181,Z6122,Z2181,Z2181⟩,⟨(R u127 Z3166 127),(R (R Z7075 u85 85) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4432 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4456,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1048 u22 22),(R Z5212 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2214 u44 44),(R Z6128 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3199 u54 54),(R (R Z7088 u88 88) u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z268 u22 22),Z4753,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5489,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2390,Z6428,Z2390,Z2390⟩,⟨Z3353,(R Z7450 u85 85),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z513 15),Z4892,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1808,(R Z5783 u100 100),Z1808,Z1808⟩,⟨Z2671,(R Z6644 u104 104),Z2671,Z2671⟩,⟨Z3677,(R Z7669 u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u79 Z747 79),(R Z5039 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z2041 38),(R Z5974 u88 88),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u26 Z2981 26),(R Z6856 u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4572 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1205 u22 22),(R Z5272 u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6244,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u63 Z3238 63),(R Z7127 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z349,Z4780,Z349,Z349⟩,⟨(R Z1470 u31 31),Z5595,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6483,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,(R (R Z7521 u88 88) u94 94),Z3451,Z3451⟩⟩,⟨⟨(R Z590 u44 44),(R Z4919 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1834,Z5830,Z1834,Z1834⟩,⟨(R u113 Z2738 113),Z6739,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3722,(R (R Z7717 u94 94) u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5066,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2105,Z6019,Z2105,Z2105⟩,⟨(R u127 Z3045 127),(R Z6922 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1295 26),Z5303,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2343,(R (R Z6306 u85 85) u94 94),Z2343,Z2343⟩,⟨(R u127 Z3259 127),Z7159,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z4835,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u32 Z1516 32),(R Z5664 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2530 113),Z6534,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,(R (R Z7549 u88 88) u104 104),Z3519,Z3519⟩⟩,⟨⟨Z669,(R Z4959 u76 76),Z669,Z669⟩,⟨(R u38 Z1929 38),Z5853,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2847 127),(R Z6794 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3773,Z7758,Z3773,Z3773⟩⟩,⟨⟨Z950,Z5124,Z950,Z950⟩,⟨Z2141,(R (R Z6060 u70 70) u94 94),Z2141,Z2141⟩,⟨(R Z3097 u44 44),(R (R Z6975 u70 70) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4160⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4732,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1382,Z5451,Z1382,Z1382⟩,⟨Z2361,(R (R Z6374 u88 88) u104 104),Z2361,Z2361⟩,⟨(R u127 Z3291 127),Z7340,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z459,(R Z4867 u100 100),Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5765 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6580,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,(R Z7642 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5014 u76 76) u100 100),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z2022,(R Z5895 u85 85),Z2022,Z2022⟩,⟨(R u49 Z2921 49),Z6828,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3861,(R Z7819 u104 104),Z3861,Z3861⟩⟩,⟨⟨Z980,Z5170,Z980,Z980⟩,⟨Z2169,(R Z6090 u70 70),Z2169,Z2169⟩,⟨(R u63 Z3127 63),(R (R Z7016 u70 70) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4476 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1174,Z5220,Z1174,Z1174⟩,⟨(R u108 Z2223 108),Z6135,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u118 Z3208 118),(R Z7094 u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z315 15),Z4761,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u32 Z1411 32),Z5493,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2397,(R Z6452 u94 94),Z2397,Z2397⟩,⟨Z3373,(R (R Z7494 u88 88) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z550 79),Z4896,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1813 u100 100),(R Z5787 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2682,Z6691,Z2682,Z2682⟩,⟨Z3684,Z7682,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z751 79),(R Z5044 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z2045 38),Z5982,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2994,(R Z6866 u104 104),Z2994,Z2994⟩,Z3997⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4588 u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1274,(R Z5276 u100 100),Z1274,Z1274⟩,⟨Z2312,Z6254,Z2312,Z2312⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7131,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z365,Z4800,Z365,Z365⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5613 u100 100),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2477 u44 44),(R Z6495 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3458,(R Z7525 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4927 u76 76) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1875 38),Z5835,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6747,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3737,Z7738,Z3737,Z3737⟩⟩,⟨⟨(R u79 Z788 79),Z5070,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2112,(R Z6032 u70 70),Z2112,Z2112⟩,⟨(R u127 Z3056 127),(R (R Z6947 u70 70) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1304 26),Z5307,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2348,(R Z6316 u85 85),Z2348,Z2348⟩,⟨(R u127 Z3263 127),Z7171,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4842,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5671 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6540,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3551,(R Z7563 u88 88),Z3551,Z3551⟩⟩,⟨⟨Z692,(R Z4964 u76 76),Z692,Z692⟩,⟨(R u38 Z1937 38),Z5857,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2855,(R (R Z6799 u88 88) u104 104),Z2855,Z2855⟩,⟨Z3799,(R Z7769 u104 104),Z3799,Z3799⟩⟩,⟨⟨Z961,Z5137,Z961,Z961⟩,⟨Z2145,(R Z6067 u70 70),Z2145,Z2145⟩,⟨(R u108 Z3105 108),(R (R Z6982 u70 70) u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4176⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4738 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1392,(R Z5466 u100 100),Z1392,Z1392⟩,⟨(R u38 Z2365 38),(R Z6400 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3296 127),Z7356,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4880,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1712,(R Z5770 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6600,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,Z7646,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5018 u76 76) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2028 u104 104),Z5915,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),Z6839,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3868,(R Z7831 u104 104),Z3868,Z3868⟩⟩,⟨⟨(R u82 Z998 82),Z5177,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u108 Z2174 108),(R Z6099 u70 70),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3152 127),(R Z7026 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1180 u88 88),Z5245,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2271 108),Z6147,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3215,Z7110,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z331 79),Z4766,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1429,Z5501,Z1429,Z1429⟩,⟨Z2401,Z6458,Z2401,Z2401⟩,⟨Z3397,(R Z7504 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z557 79),Z4900,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1819,Z5819,Z1819,Z1819⟩,⟨(R (R Z2696 u100 100) u114 114),(R Z6719 u70 70),(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3697,(R Z7694 u94 94),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z757 79),(R Z5051 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2049,Z5990,Z2049,Z2049⟩,⟨(R (R Z3013 u90 90) u114 114),(R (R Z6887 u70 70) u88 88),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4636,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5294,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2319,Z6264,Z2319,Z2319⟩,⟨(R u127 Z3251 127),(R Z7138 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z375,Z4807,Z375,Z375⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5628,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u108 Z2493 108),(R Z6504 u94 94),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3465,(R (R Z7532 u88 88) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z646 79),(R Z4933 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1918 u102 102),Z5840,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6770,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3758,Z7745,Z3758,Z3758⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5092 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2125,(R (R Z6046 u70 70) u88 88),Z2125,Z2125⟩,⟨(R u127 Z3063 127),(R (R (R Z6952 u70 70) u88 88) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨Z158,Z4700,Z158,Z158⟩,⟨Z1341,Z5311,Z1341,Z1341⟩,⟨(R u38 Z2353 38),(R Z6352 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3267 63),(R Z7310 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4848,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5702,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2544 49),Z6556,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3578,(R Z7578 u94 94),Z3578,Z3578⟩⟩,⟨⟨Z697,(R Z4984 u76 76),Z697,Z697⟩,⟨Z1977,Z5863,Z1977,Z1977⟩,⟨(R Z2881 u54 54),Z6815,(R Z2881 u54 54),(R Z2881 u54 54)⟩,⟨Z3829,Z7795,Z3829,Z3829⟩⟩,⟨⟨(R Z967 u81 81),(R Z5153 u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2155,(R Z6072 u70 70),Z2155,Z2155⟩,⟨(R u108 Z3111 108),(R Z6995 u70 70),(R u108 Z3111 108),(R u108 Z3111 108)⟩,(R Z4216 u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4744 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1396 26),(R Z5470 u100 100),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2375,(R Z6408 u94 94),Z2375,Z2375⟩,⟨Z3318,Z7387,Z3318,Z3318⟩⟩,⟨⟨Z503,Z4884,Z503,Z503⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5774 u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2645,Z6616,Z2645,Z2645⟩,⟨Z3633,(R Z7653 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z735 15),(R Z5030 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z2033 38),(R Z5955 u70 70),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2955 113),Z6845,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3876⟩,⟨⟨Z1006,Z5183,Z1006,Z1006⟩,⟨(R u108 Z2178 108),(R Z6114 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3163 127),Z7062,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4512,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1192,Z5256,Z1192,Z1192⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6159,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u63 Z3232 63),(R Z7118 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4772,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5505,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6466 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3432,(R (R Z7512 u88 88) u94 94),Z3432,Z3432⟩⟩,⟨⟨Z579,(R Z4904 u76 76),Z579,Z579⟩,⟨Z1825,Z5826,Z1825,Z1825⟩,⟨(R u49 Z2719 49),(R Z6727 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3716,(R (R Z7705 u94 94) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z762 15),(R Z5055 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2084,Z5995,Z2084,Z2084⟩,⟨Z3018,(R Z6895 u70 70),Z3018,Z3018⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4652,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1289 26),Z5299,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2330,Z6280,Z2330,Z2330⟩,⟨(R u127 Z3255 127),Z7151,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z379,Z4811,Z379,Z379⟩,⟨(R u26 Z1507 26),Z5647,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2516 49),(R Z6519 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3501,(R Z7540 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z657 79),(R Z4953 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1923,Z5847,Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z6781 u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3762,(R Z7751 u104 104),Z3762,Z3762⟩⟩,⟨⟨Z917,Z5100,Z917,Z917⟩,⟨Z2133,(R Z6052 u70 70),Z2133,Z2133⟩,⟨Z3093,(R (R Z6958 u70 70) u88 88),Z3093,Z3093⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨Z165,Z4716,Z165,Z165⟩,⟨(R Z1364 u31 31),Z5440,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u38 Z2357 38),(R Z6362 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7319 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4863 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5761 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6567,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3593,(R Z7634 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R Z719 u70 70),(R Z4989 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2002,Z5869,Z2002,Z2002⟩,⟨(R u118 Z2896 118),(R Z6822 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3854,(R Z7802 u104 104),Z3854,Z3854⟩⟩,⟨⟨Z976,Z5166,Z976,Z976⟩,⟨(R u108 Z2164 108),(R Z6079 u70 70),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3116 108),(R (R Z7009 u70 70) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4748 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1400 32),Z5484,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2381,Z6416,Z2381,Z2381⟩,⟨Z3328,(R Z7424 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4888,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1783,(R Z5778 u100 100),Z1783,Z1783⟩,⟨Z2665,(R Z6631 u104 104),Z2665,Z2665⟩,⟨Z3642,(R Z7660 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z743 79),(R Z5034 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2037,Z5967,Z2037,Z2037⟩,⟨Z2965,Z6850,Z2965,Z2965⟩,Z3881⟩,⟨⟨Z1016,Z5189,Z1016,Z1016⟩,⟨Z2182,Z6123,Z2182,Z2182⟩,⟨Z3175,(R Z7081 u85 85),Z3175,Z3175⟩,Z4440⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4460,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,Z5215,Z1129,Z1129⟩,⟨(R u108 Z2217 108),Z6130,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3200,(R Z7089 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z300,Z4756,Z300,Z300⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5490,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2393,Z6438,Z2393,Z2393⟩,⟨Z3357,(R (R Z7468 u85 85) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z518 15),Z4893,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1809,(R Z5784 u100 100),Z1809,Z1809⟩,⟨Z2673,(R Z6651 u104 104),Z2673,Z2673⟩,⟨Z3680,(R Z7670 u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z748 79),(R Z5040 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z2042 38),(R Z5975 u88 88),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u26 Z2984 26),Z6860,(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4576 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1235,(R Z5273 u100 100),Z1235,Z1235⟩,⟨Z2295,Z6248,Z2295,Z2295⟩,⟨(R u63 Z3239 63),Z7128,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z353,Z4781,Z353,Z353⟩,⟨(R Z1471 u31 31),(R Z5610 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2454,Z6490,Z2454,Z2454⟩,⟨Z3452,(R Z7522 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z591 u44 44),(R Z4922 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1837,Z5832,Z1837,Z1837⟩,⟨(R u113 Z2743 113),(R Z6741 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3724,(R Z7722 u94 94),Z3724,Z3724⟩⟩,⟨⟨(R u15 Z767 15),Z5067,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2107,Z6028,Z2107,Z2107⟩,⟨(R u127 Z3049 127),(R (R Z6925 u70 70) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4672,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1298 26),Z5304,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2344,(R (R Z6308 u85 85) u94 94),Z2344,Z2344⟩,⟨(R u127 Z3260 127),Z7160,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4836,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1519 26),(R Z5666 u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2531 113),Z6535,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R (R Z7551 u88 88) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z671,(R Z4961 u76 76),Z671,Z671⟩,⟨(R u38 Z1931 38),Z5854,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2849 127),(R (R Z6795 u88 88) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3774,Z7763,Z3774,Z3774⟩⟩,⟨⟨Z951,(R Z5128 u100 100),Z951,Z951⟩,⟨Z2142,(R Z6062 u70 70),Z2142,Z2142⟩,⟨Z3099,(R Z6978 u70 70),Z3099,Z3099⟩,Z4164⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4733 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1388,Z5452,Z1388,Z1388⟩,⟨(R u38 Z2362 38),(R (R Z6375 u88 88) u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3292 127),(R Z7350 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4876,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5766 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6588,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,Z7643,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5015 u76 76) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2024 u104 104),Z5903,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6829 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3863,(R Z7820 u104 104),Z3863,Z3863⟩⟩,⟨⟨Z987,Z5171,Z987,Z987⟩,⟨Z2170,(R Z6091 u70 70),Z2170,Z2170⟩,⟨(R u63 Z3128 63),(R (R Z7018 u70 70) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4484,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1176 u85 85) u88 88),Z5221,(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨(R u108 Z2224 108),Z6136,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3209,(R Z7096 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z318 15),Z4762,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u32 Z1412 32),Z5495,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2398 u102 102),Z6454,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3375,(R (R Z7501 u88 88) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z551 79),Z4897,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1814 u100 100),(R Z5788 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2691,Z6699,Z2691,Z2691⟩,⟨Z3686,(R Z7688 u94 94),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z753 79),(R Z5045 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z2046 38),Z5984,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2997,(R Z6868 u104 104),Z2997,Z2997⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4624,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1277,Z5290,Z1277,Z1277⟩,⟨Z2313,Z6255,Z2313,Z2313⟩,⟨(R u127 Z3248 127),Z7133,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z366,Z4801,Z366,Z366⟩,⟨(R Z1496 u94 94),(R Z5614 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2478,(R Z6496 u94 94),Z2478,Z2478⟩,⟨Z3460,(R Z7527 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z633 15),(R Z4930 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1886,Z5837,Z1886,Z1886⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6767,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3739,Z7740,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z793 79),Z5071,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2115,(R Z6038 u70 70),Z2115,Z2115⟩,⟨(R u127 Z3057 127),(R (R (R Z6948 u70 70) u88 88) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨Z139,Z4688,Z139,Z139⟩,⟨(R u26 Z1307 26),Z5308,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u38 Z2350 38),(R Z6338 u85 85),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3264,(R Z7307 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z415 1),Z4843,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1617 32),Z5689,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2537 113),(R Z6543 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3566,(R Z7565 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z694,(R Z4965 u76 76),Z694,Z694⟩,⟨(R u38 Z1939 38),Z5858,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2859,(R Z6802 u88 88),Z2859,Z2859⟩,⟨Z3823,Z7770,Z3823,Z3823⟩⟩,⟨⟨(R Z964 u81 81),(R Z5149 u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2146,(R Z6068 u70 70),Z2146,Z2146⟩,⟨(R u108 Z3107 108),(R (R (R Z6985 u70 70) u94 94) u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4180⟩⟩,⟨⟨⟨Z194,(R Z4739 u76 76),Z194,Z194⟩,⟨Z1393,(R Z5467 u100 100),Z1393,Z1393⟩,⟨(R u38 Z2366 38),Z6402,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3298 127),Z7359,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4881,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u38 Z1723 38),(R Z5771 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2634 113),(R Z6602 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,Z7648,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5019 u76 76) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2029,Z5931,Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R Z6841 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3873,Z7839,Z3873,Z3873⟩⟩,⟨⟨(R u82 Z999 82),Z5178,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u108 Z2175 108),(R Z6100 u70 70),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3153 127),(R Z7054 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4500,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u32 Z1187 32),(R Z5248 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2274 108),Z6155,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u118 Z3217 118),(R Z7111 u104 104),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z334 79),Z4767,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5502,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6459,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3399,(R (R Z7505 u88 88) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R Z562 u76 76),Z4901,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1821,Z5823,Z1821,Z1821⟩,⟨(R (R Z2697 u100 100) u114 114),(R (R Z6720 u70 70) u94 94),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3699,(R Z7696 u94 94),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z759 15),(R Z5052 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2050,Z5991,Z2050,Z2050⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z6889 u70 70),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4640,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5295,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2326,(R Z6266 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3252 127),Z7144,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z376,Z4808,Z376,Z376⟩,⟨(R u32 Z1503 32),Z5630,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2504 u104 104),(R (R Z6506 u94 94) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3467,(R Z7536 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z647 79),(R Z4934 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1919 u102 102),Z5841,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6772 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3759,Z7747,Z3759,Z3759⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5095,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2128,(R (R Z6047 u70 70) u88 88),Z2128,Z2128⟩,⟨Z3071,(R (R Z6953 u70 70) u88 88),Z3071,Z3071⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨Z159,Z4704,Z159,Z159⟩,⟨Z1343,Z5312,Z1343,Z1343⟩,⟨Z2354,(R Z6354 u88 88),Z2354,Z2354⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7313 u88 88) u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4860 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5704,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2549 49),Z6558,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3579,(R (R Z7581 u94 94) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z704,(R Z4986 u76 76),Z704,Z704⟩,⟨Z1978,Z5864,Z1978,Z1978⟩,⟨(R Z2883 u54 54),(R Z6818 u94 94),(R Z2883 u54 54),(R Z2883 u54 54)⟩,⟨Z3830,(R Z7797 u104 104),Z3830,Z3830⟩⟩,⟨⟨(R Z969 u81 81),(R Z5154 u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2156,(R (R Z6075 u70 70) u104 104),Z2156,Z2156⟩,⟨Z3112,(R Z6997 u70 70),Z3112,Z3112⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4745 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1397 26),(R Z5471 u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2377,Z6410,Z2377,Z2377⟩,⟨Z3320,Z7396,Z3320,Z3320⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4885,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5775 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2647,Z6619,Z2647,Z2647⟩,⟨Z3637,Z7654,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z737 15),(R Z5031 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z2034 38),(R Z5956 u70 70),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2956 113),Z6847,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3878⟩,⟨⟨(R u82 Z1010 82),Z5186,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2179,(R Z6116 u88 88),Z2179,Z2179⟩,⟨(R u127 Z3164 127),Z7065,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4560 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1199 32),Z5257,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6168,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u63 Z3233 63),(R Z7120 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4774 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5506,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6467 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3434,(R (R Z7514 u88 88) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z586,(R Z4906 u76 76),Z586,Z586⟩,⟨Z1828,Z5827,Z1828,Z1828⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6728 u70 70),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3718,(R (R Z7712 u94 94) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z763 15),Z5058,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2095,Z5996,Z2095,Z2095⟩,⟨(R u63 Z3024 63),(R Z6900 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4656,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1291 26),Z5300,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2331,Z6290,Z2331,Z2331⟩,⟨(R u127 Z3256 127),(R Z7152 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4812,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1510,Z5648,Z1510,Z1510⟩,⟨(R u49 Z2517 49),(R Z6522 u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3505,(R Z7545 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z658 79),(R Z4954 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1925 38),Z5849,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2840 127),(R Z6783 u85 85),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,(R Z7753 u104 104),Z3763,Z3763⟩⟩,⟨⟨Z940,Z5101,Z940,Z940⟩,⟨Z2134,(R Z6054 u70 70),Z2134,Z2134⟩,⟨(R Z3094 u44 44),(R (R Z6971 u70 70) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4132⟩⟩,⟨⟨⟨Z167,Z4720,Z167,Z167⟩,⟨(R Z1366 u31 31),(R Z5444 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2358,(R Z6363 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3272 63),(R Z7332 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4864 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5762 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6568,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,(R Z7635 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4992 u76 76) u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2015,Z5875,Z2015,Z2015⟩,⟨(R (R Z2910 u88 88) u104 104),Z6823,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3858,Z7804,Z3858,Z3858⟩⟩,⟨⟨Z977,Z5167,Z977,Z977⟩,⟨(R u108 Z2165 108),(R Z6080 u70 70),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3117 108),(R Z7010 u70 70),(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4248⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4749 u76 76),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u32 Z1401 32),Z5486,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2384,Z6420,Z2384,Z2384⟩,⟨Z3335,(R (R Z7427 u85 85) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z510 u90 90),Z4889,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1786,(R Z5779 u100 100),Z1786,Z1786⟩,⟨Z2666,(R Z6639 u104 104),Z2666,Z2666⟩,⟨Z3644,Z7663,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z744 79),(R Z5035 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2038,Z5968,Z2038,Z2038⟩,⟨(R u26 Z2969 26),Z6852,(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3882⟩,⟨⟨(R Z1021 u88 88),Z5190,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2187,Z6124,Z2187,Z2187⟩,⟨Z3177,(R Z7083 u88 88),Z3177,Z3177⟩,Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1130,Z5218,Z1130,Z1130⟩,⟨(R u108 Z2218 108),Z6131,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3201 u54 54),(R Z7091 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4758 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1408 26),Z5491,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2395 u102 102),Z6448,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3359,(R (R Z7471 u85 85) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z519 15),Z4894,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1811,(R Z5785 u100 100),Z1811,Z1811⟩,⟨Z2678,Z6663,Z2678,Z2678⟩,⟨Z3682,(R Z7672 u104 104),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z749 79),(R Z5042 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z2043 38),Z5978,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2986,(R Z6863 u104 104),Z2986,Z2986⟩,Z3984⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4580 u100 100),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u26 Z1236 26),(R Z5274 u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2300,(R Z6250 u94 94),Z2300,Z2300⟩,⟨(R u63 Z3241 63),Z7129,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z356,Z4782,Z356,Z356⟩,⟨Z1492,(R Z5611 u100 100),Z1492,Z1492⟩,⟨(R Z2475 u44 44),Z6492,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3454,(R Z7523 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z618,(R Z4924 u76 76),Z618,Z618⟩,⟨Z1871,Z5833,Z1871,Z1871⟩,⟨(R u118 Z2781 118),Z6742,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3733,(R Z7734 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5068,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2108,(R Z6030 u70 70),Z2108,Z2108⟩,⟨(R u127 Z3050 127),(R Z6929 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4676,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1300 26),Z5305,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2345,(R Z6310 u85 85),Z2345,Z2345⟩,⟨(R u127 Z3261 127),Z7162,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R Z4839 u100 100),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5668 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6536,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3525,(R Z7553 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z688,(R Z4962 u76 76),Z688,Z688⟩,⟨(R u38 Z1933 38),Z5855,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2850 127),(R Z6796 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3793,Z7765,Z3793,Z3793⟩⟩,⟨⟨Z952,Z5134,Z952,Z952⟩,⟨Z2143,(R Z6063 u70 70),Z2143,Z2143⟩,⟨(R u108 Z3100 108),(R Z6979 u70 70),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4168⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4734 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1389,Z5453,Z1389,Z1389⟩,⟨(R u38 Z2363 38),(R Z6390 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3293 127),Z7354,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4877,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5768 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6590,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,Z7644,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5016 u76 76) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2025 u104 104),Z5907,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),(R (R Z6832 u94 94) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3864,(R Z7822 u104 104),Z3864,Z3864⟩⟩,⟨⟨Z989,Z5174,Z989,Z989⟩,⟨Z2172,(R Z6092 u70 70),Z2172,Z2172⟩,⟨(R u63 Z3140 63),(R (R Z7019 u70 70) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1177 u85 85) u88 88),(R Z5237 u100 100),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2241,Z6140,Z2241,Z2241⟩,⟨(R u118 Z3211 118),(R Z7100 u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z320 15),Z4764,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1413 32),Z5496,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2399 u102 102),Z6455,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3378,(R Z7502 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z555 79),Z4898,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1815 u100 100),Z5817,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z6715 u70 70),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3690,(R (R Z7690 u94 94) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z754 79),(R Z5047 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2047,(R Z5986 u94 94),Z2047,Z2047⟩,⟨Z3003,Z6873,Z3003,Z3003⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4628,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1280,Z5292,Z1280,Z1280⟩,⟨Z2315,Z6256,Z2315,Z2315⟩,⟨(R u127 Z3249 127),Z7134,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z369,(R Z4803 u100 100),Z369,Z369⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5615 u100 100),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R Z2479 u44 44),(R Z6498 u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3462,(R Z7528 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z634 15),(R Z4931 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1911,Z5838,Z1911,Z1911⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),(R Z6768 u94 94),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,⟨Z3741,(R Z7741 u104 104),Z3741,Z3741⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5072,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2116,(R Z6040 u70 70),Z2116,Z2116⟩,⟨(R u127 Z3061 127),(R (R Z6949 u70 70) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨Z141,Z4692,Z141,Z141⟩,⟨(R u26 Z1311 26),Z5309,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2351,(R Z6348 u85 85),Z2351,Z2351⟩,⟨(R u63 Z3265 63),(R Z7308 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4845,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1623 32),Z5693,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6547,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3572,Z7569,Z3572,Z3572⟩⟩,⟨⟨Z695,(R (R Z4981 u76 76) u100 100),Z695,Z695⟩,⟨(R u38 Z1942 38),Z5859,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2878,(R Z6803 u88 88),Z2878,Z2878⟩,⟨Z3826,(R Z7779 u104 104),Z3826,Z3826⟩⟩,⟨⟨(R Z965 u81 81),(R Z5150 u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2153,(R Z6070 u70 70),Z2153,Z2153⟩,⟨Z3108,(R Z6993 u70 70),Z3108,Z3108⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4741 u76 76) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1394,(R Z5468 u100 100),Z1394,Z1394⟩,⟨Z2367,Z6404,Z2367,Z2367⟩,⟨(R Z3316 u96 96),Z7361,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z481,Z4882,Z481,Z481⟩,⟨Z1736,(R Z5772 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2635 113),(R Z6603 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,Z7649,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5020 u76 76) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z2031 38),Z5943,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2952 113),Z6842,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3874,Z7841,Z3874,Z3874⟩⟩,⟨⟨(R u82 Z1000 82),Z5179,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u108 Z2176 108),Z6106,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3154 127),Z7058,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨Z35,Z4504,Z35,Z35⟩,⟨(R u32 Z1190 32),Z5251,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2280 108),Z6156,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u118 Z3220 118),Z7112,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z335 79),Z4769,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5503,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6460,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3412,(R Z7509 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z567,Z4902,Z567,Z567⟩,⟨Z1822,Z5824,Z1822,Z1822⟩,⟨(R (R Z2699 u100 100) u114 114),(R Z6721 u70 70),(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,⟨Z3703,(R (R Z7698 u94 94) u104 104),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z760 15),(R Z5053 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2055,Z5992,Z2055,Z2055⟩,⟨(R (R Z3016 u90 90) u114 114),(R (R Z6890 u70 70) u94 94),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4644,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5296,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2327,(R Z6268 u104 104),Z2327,Z2327⟩,⟨(R u127 Z3253 127),(R Z7145 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z377,Z4809,Z377,Z377⟩,⟨(R u32 Z1504 32),Z5639,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2509 49),(R (R Z6507 u94 94) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3498,(R Z7538 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z648 79),(R Z4935 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1920 u102 102),Z5843,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),Z6776,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,(R Z7748 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z5098,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2130,(R (R Z6048 u70 70) u88 88),Z2130,Z2130⟩,⟨Z3086,(R (R Z6955 u70 70) u88 88),Z3086,Z3086⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨Z161,Z4708,Z161,Z161⟩,⟨(R Z1362 u31 31),Z5431,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2355,(R Z6356 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3269 63),(R Z7316 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4861 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5705,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2594,Z6559,Z2594,Z2594⟩,⟨Z3589,(R Z7617 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z710,(R Z4987 u76 76),Z710,Z710⟩,⟨Z1983,Z5865,Z1983,Z1983⟩,⟨Z2884,Z6819,Z2884,Z2884⟩,⟨Z3832,(R Z7799 u104 104),Z3832,Z3832⟩⟩,⟨⟨Z970,(R Z5155 u100 100),Z970,Z970⟩,⟨(R Z2157 u44 44),(R (R Z6076 u70 70) u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u108 Z3113 108),(R Z7000 u70 70),(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4746 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1398 26),(R Z5472 u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2378,Z6412,Z2378,Z2378⟩,⟨Z3324,(R (R (R Z7404 u85 85) u88 88) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R Z507 u76 76),Z4886,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1765,(R Z5776 u100 100),Z1765,Z1765⟩,⟨Z2656,Z6620,Z2656,Z2656⟩,⟨Z3639,Z7657,Z3639,Z3639⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5032 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2035,Z5959,Z2035,Z2035⟩,⟨(R u113 Z2958 113),Z6848,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3879⟩,⟨⟨(R u82 Z1011 82),Z5187,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2180,Z6120,Z2180,Z2180⟩,⟨(R u127 Z3165 127),Z7067,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4564 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1200 32),(R Z5269 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6236 u85 85),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 Z3235 63),(R (R Z7121 u94 94) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4777,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1447,Z5507,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6470,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3437,(R (R (R Z7515 u88 88) u94 94) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4911 u76 76) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1830,Z5828,Z1830,Z1830⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6734 u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3719,(R (R Z7714 u94 94) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5063 u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2096,(R Z6003 u104 104),Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R (R Z6918 u70 70) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4660,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1292 26),Z5301,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2338,Z6292,Z2338,Z2338⟩,⟨(R u127 Z3257 127),(R Z7155 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4828 u100 100),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5649,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u49 Z2518 49),(R Z6530 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3506,(R (R Z7546 u88 88) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4956 u76 76) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1926 38),Z5850,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2841 127),(R (R Z6786 u85 85) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3764,Z7755,Z3764,Z3764⟩⟩,⟨⟨Z941,(R Z5117 u100 100),Z941,Z941⟩,⟨Z2135,(R Z6056 u70 70),Z2135,Z2135⟩,⟨(R Z3095 u44 44),(R Z6972 u70 70),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4140⟩⟩,⟨⟨⟨Z173,Z4724,Z173,Z173⟩,⟨Z1369,Z5447,Z1369,Z1369⟩,⟨(R u38 Z2359 38),(R Z6364 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7333,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4865 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5763 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6572,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3596,(R (R Z7636 u94 94) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4994 u76 76),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z2016,(R Z5879 u70 70),Z2016,Z2016⟩,⟨Z2912,Z6825,Z2912,Z2912⟩,⟨Z3859,Z7807,Z3859,Z3859⟩⟩,⟨⟨Z978,Z5168,Z978,Z978⟩,⟨(R u108 Z2166 108),(R Z6087 u70 70),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3119,(R Z7012 u70 70),Z3119,Z3119⟩,Z4252⟩⟩,⟨⟨⟨(R u38 Z251 38),(R Z4750 u76 76),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1404,Z5487,Z1404,Z1404⟩,⟨Z2386,(R Z6422 u104 104),Z2386,Z2386⟩,⟨Z3351,(R Z7431 u85 85),Z3351,Z3351⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4890,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1788,(R Z5780 u100 100),Z1788,Z1788⟩,⟨Z2667,(R Z6640 u104 104),Z2667,Z2667⟩,⟨Z3649,Z7666,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z745 79),(R Z5037 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2039,(R Z5970 u85 85),Z2039,Z2039⟩,⟨Z2977,Z6853,Z2977,Z2977⟩,Z3885⟩,⟨⟨(R Z1044 u22 22),Z5191,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2189,(R Z6126 u94 94),Z2189,Z2189⟩,⟨Z3184,(R (R Z7084 u88 88) u94 94),Z3184,Z3184⟩,Z4448⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26347 ok26347)
