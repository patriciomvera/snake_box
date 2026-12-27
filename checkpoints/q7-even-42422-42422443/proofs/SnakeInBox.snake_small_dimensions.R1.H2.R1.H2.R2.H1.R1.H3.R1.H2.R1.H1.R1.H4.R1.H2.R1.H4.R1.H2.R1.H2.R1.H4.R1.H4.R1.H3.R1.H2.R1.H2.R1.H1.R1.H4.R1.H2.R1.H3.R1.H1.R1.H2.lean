import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s30687 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 6936804524210208047140) (lf 57349)) (node (lf 15101075617) (lf 774698305577123856) (lf 15101075617) (lf 15101075617)) (node (lf 1630403) (lf 1135009369000837178) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 990907373118521426) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957921293) (lf 3211609) (lf 990883184735125542) (lf 24740957921293)) (node (lf 7315234829) (lf 774704901304713244) (lf 7315234829) (lf 7315234829)) (node (lf 131405666967751) (lf 105015708942344) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323242064) (lf 97863783038984) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12013723795) (lf 1080971122617221136) (lf 7969903268128231079992) (lf 12013723795)) (node (lf 33538661834773) (lf 7600878308063751618604) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426915254355) (lf 122605479493652) (lf 65426915254355) (lf 65426915254355)) (node (lf 17249018073) (lf 765688909715030028) (lf 17249018073) (lf 17249018073))) (node (node (lf 51131384569877) (lf 138549404860468) (lf 51131384569877) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 1080959575597318190) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353243) (lf 1004406083345154104) (lf 16980353243) (lf 16980353243)) (node (lf 1958079) (lf 6936804515414115024916) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3440955) (lf 891802890871013412) (lf 1597579)) (node (lf 3691372583) (lf 8264925050528321617936) (lf 3691372583) (lf 3691372583)) (node (lf 118211393151111) (lf 9298239982621621616704) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 828739301008310280) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611021453) (lf 3514795) (lf 9002956957358282653738) (lf 11611021453)) (node (lf 91277957943849737030778894) (lf 85766739230748) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750363153) (lf 120952655151112) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 972880879511109640) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220741) (lf 837764099630121004) (lf 7969885255928744820796) (lf 1220741)) (node (lf 93091568025198314593337380) (lf 963864884029227052) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 945846088077295652) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 846753703007846412) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 1135014320964337722) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 1008906378532012084) (lf 68723839311925) (lf 68723839311925)) (node (lf 778327) (lf 1004418178241675324) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 891794094777991188) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 7969930278730879074340) (lf 11074117765)) (node (lf 303113) (lf 8855274904083629555728) (lf 303113) (lf 303113)) (node (lf 12101460473106039095304) (lf 1135043453861691464) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7181262891) (lf 747687700647411720) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 3375481) (lf 891810587452407858) (lf 13892722831)) (node (lf 7583834159) (lf 9150449837458353291292) (lf 7583834159) (lf 7583834159)) (node (lf 1080987069898670224) (lf 1004411577950584844) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1135043461982863588) (lf 114356457701384) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14564139159) (lf 95668450951214) (lf 945864778902454340) (lf 14564139159)) (node (lf 9076653869361651925158) (lf 9150593961442522431532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 122606687125542) (lf 16711950553) (lf 16711950553)) (node (lf 141304224719069) (lf 6567779561946705330196) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 188431) (lf 963883583041880142) (lf 188431) (lf 188431)) (node (lf 139101174472877) (lf 1135012667535654964) (lf 139101174472877) (lf 139101174472877)) (node (lf 8302034753247350751392) (lf 122610042732612) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326217) (lf 1098959680724369428) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205138888510980100) (lf 3539279) (lf 8117369124431514189862) (lf 9740205138888510980100)) (node (lf 8633913990596238000266) (lf 7896134284241535614992) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832771213) (lf 9298167939321234718810) (lf 14832771213) (lf 14832771213)) (node (lf 7584210991) (lf 891803990382395400) (lf 7584210991) (lf 7584210991))) (node (node (lf 936836693155233932) (lf 3383707) (lf 7305757431078695960632) (lf 936836693155233932)) (node (lf 92487031301390908245950482) (lf 7895990184446622285868) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443449555) (lf 1004403881905946644) (lf 16443449555) (lf 16443449555)) (node (lf 9150697582724241866934) (lf 6567779557548658819084) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107389979) (lf 105557613084724) (lf 936857581392625734) (lf 6107389979)) (node (lf 136902151184567) (lf 8855256906177794457646) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 1004421475568648234) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 6567806583544469602324) (lf 974943) (lf 974943))) (node (node (lf 8191210140627507527822) (lf 1117024662070427760) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564847) (lf 1080987063388209204) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 1098987168514957382) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 7674611236765148987428) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155655) (lf 3326259) (lf 8117396144929766834212) (lf 155655)) (node (lf 1351843) (lf 8264916043329066860560) (lf 1351843) (lf 1351843)) (node (lf 1459205866317692932) (lf 1008911876090298432) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16443547813) (lf 990910671653404760) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652997286160605194) (lf 3490139) (lf 9002812842170206535722) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 7600833263271384809500) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 6375899144) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 891813885987192840) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 878301993364799516) (lf 972878681830260792) (lf 14161436819)) (node (lf 64324987412501) (lf 7084387488397454164012) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 1004400584444756004) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 7969795157547918180364) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 963877534855512118) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 9150512897748741242926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980386013) (lf 1004418177973239864) (lf 16980386013) (lf 16980386013)) (node (lf 8658067569) (lf 7674674278363839266836) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3350935) (lf 90167201792036) (lf 1089541)) (node (lf 819750800901554310) (lf 819734300642934800) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575395639430) (lf 1008919572671742024) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549855972) (lf 936825693675814920) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 11611119757) (lf 3195245) (lf 828760192534904882) (lf 11611119757)) (node (lf 855780147877691534) (lf 1080949679992504348) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396644407632502259728) (lf 14966161416) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 68727329300533) (lf 108856349327368) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3691175943) (lf 107213927022636) (lf 7748542341442337062972) (lf 3691175943)) (node (lf 93694038668630720082395158) (lf 1135001672419442732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769417) (lf 1004423674189283364) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727732084797) (lf 76973062258700) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121508719730829) (lf 981891934036115520) (lf 121508719730829) (lf 121508719730829)) (node (lf 33538661785629) (lf 102259413696564) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827031) (lf 103361341546556) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 1098959680724041748) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 945846088949710884) (lf 2617319431)) (node (lf 32438747504683) (lf 7896071233846752313360) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175256455500754599946) (lf 9298122896727891165262) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 846766893925957640) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 3473785) (lf 1098976173398458418) (lf 13892706439)) (node (lf 925741) (lf 1008892084880998428) (lf 925741) (lf 925741)) (node (lf 12470512451469747699730) (lf 972854491702034444) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896951) (lf 1098997064119549960) (lf 7986896951) (lf 7986896951))) (node (node (lf 14564139169) (lf 963877534318641198) (lf 945866977925742660) (lf 14564139169)) (node (lf 1515577) (lf 819750793317351470) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 1004421475300212774) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975708) (lf 7305649324896429572116) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319055) (lf 1008923975214694486) (lf 1319055) (lf 1319055)) (node (lf 1135012671898730668) (lf 123151745351732) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 843877) (lf 14966161476) (lf 843877) (lf 843877)) (node (lf 3260685) (lf 6936723459416915230756) (lf 3260685) (lf 3260685)))) (node (node (node (lf 5033271307) (lf 3293521) (lf 7453313359374526644262) (lf 5033271307)) (node (lf 4094009387) (lf 9150512881256066826256) (lf 4094009387) (lf 4094009387)) (node (lf 14765654156) (lf 76972189384712) (lf 14765654156) (lf 14765654156)) (node (lf 16175194347) (lf 91266713174024) (lf 16175194347) (lf 16175194347))) (node (node (lf 114359947894924) (lf 3539327) (lf 9002857885863061717048) (lf 114359947894924)) (node (lf 133603213631667) (lf 9297942734051098345516) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443400341) (lf 891794096455729172) (lf 16443400341) (lf 16443400341)) (node (lf 13872528070710259515448) (lf 7305649320498383061004) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698127515) (lf 13086818356) (lf 972886378411655238) (lf 14698127515)) (node (lf 1531963) (lf 8855274920576303972398) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 1099000916034355242) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 7748398204264028389396) (lf 2105591) (lf 2105591))) (node (node (lf 4362346513) (lf 702640710196887568) (lf 4362346513) (lf 4362346513)) (node (lf 106115557171361) (lf 1135039055815114804) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892515) (lf 972888576562495562) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 9002776810074652622884) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 7305757420083579682852) (lf 1138821)) (node (lf 1351717) (lf 783705503489703952) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7896134310629814681664) (lf 1630279) (lf 1630279)) (node (lf 1958119) (lf 120953527591004) (lf 1958119) (lf 1958119))) (node (node (lf 9731940491) (lf 3277149) (lf 9002839863767970807850) (lf 9731940491)) (node (lf 103915460010125) (lf 9297933718055750565916) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 111057050353672) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 990893079265738760) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243022085866012676) (lf 981891931620196380) (lf 945859281344299068) (lf 1243022085866012676)) (node (lf 31339638464533) (lf 7600923344060025405484) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 1004406082002976804) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 7674674273965792755724) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 1116999922186387510) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311931) (lf 8855446057362144362542) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 122607895412792) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 828743702544842772) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 7748524313849688014884) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 963849490866274320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 981902372551442504) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644964580) (lf 747678904554258440) (lf 16644964580) (lf 16644964580))) (node (node (lf 5301739535) (lf 3342701) (lf 7969822200036403380274) (lf 5301739535)) (node (lf 385069) (lf 7084387479601361141788) (lf 385069) (lf 385069)) (node (lf 14027448465) (lf 738667311078342668) (lf 14027448465) (lf 14027448465)) (node (lf 13724936103172250566708) (lf 134148203773960) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1499287) (lf 1080958479508570156) (lf 9002947960054632546364) (lf 1499287)) (node (lf 101717107957927) (lf 9298086849239174463532) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 1098968476817285156) (lf 16711885015) (lf 16711885015)) (node (lf 68727329235005) (lf 9002947933666353479692) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939724) (lf 1135014321366990912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714830349899516968988) (lf 1135009369000722484) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 106389051217826615441096736) (lf 122608834625604) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3219847) (lf 7748542319452104507412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 990882085223497764) (lf 13355835527)) (node (lf 102816082665643) (lf 9150449830861283524624) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698537163) (lf 9150593980134220103758) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314408036) (lf 972867685371379720) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1140957193) (lf 3219847) (lf 7969930286427460468786) (lf 1140957193)) (node (lf 532497) (lf 8265123215508996046876) (lf 532497) (lf 532497)) (node (lf 16309215443) (lf 1098955282677751820) (lf 16309215443) (lf 16309215443)) (node (lf 16712130791) (lf 6789068428839538032652) (lf 16712130791) (lf 16712130791))) (node (node (lf 118759605059732) (lf 1080959579020197934) (lf 1098993765584617540) (lf 118759605059732)) (node (lf 4362543159) (lf 927837185984856110) (lf 4362543159) (lf 4362543159)) (node (lf 138003542139083) (lf 1098983323579875366) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609204125884) (lf 7969732111551181389844) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1269903) (lf 1135024766928781398) (lf 1269903) (lf 1269903)) (node (lf 1135012671898615964) (lf 1008919572671742004) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 942183) (lf 945864779774967878) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 8117315080136474017828) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11476770955) (lf 3227987) (lf 846767996659007526) (lf 11476770955)) (node (lf 24741897609229) (lf 8855401004873196158992) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523139599) (lf 105014366601224) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943823) (lf 936842186350477320) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570224147) (lf 878297594512916496) (lf 972878680487919672) (lf 5570224147)) (node (lf 1089971177395601554) (lf 927836086473228332) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16443482261) (lf 936830092729516052) (lf 16443482261) (lf 16443482261)) (node (lf 13872528070710125068344) (lf 738667311950757900) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14698111115) (lf 117660831105076) (lf 9002956974950468698186) (lf 14698111115)) (node (lf 103916399648923) (lf 7896071250339426730030) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567305453124927516) (lf 122607492431922) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2056439) (lf 6936777493816350752788) (lf 2056439) (lf 2056439))) (node (node (lf 10805813393) (lf 8264843985735028801552) (lf 10805813393) (lf 10805813393)) (node (lf 9445602264933595545760) (lf 1008906378532159542) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990819) (lf 1098989367538212938) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 7305712384087305895972) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 7969840206738331500580) (lf 1138823)) (node (lf 125355869642914) (lf 783705504831881232) (lf 125355869642914) (lf 125355869642914)) (node (lf 98530627489893313900199942) (lf 9150548936441364922432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 134155384815724) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 3408225) (lf 7674737340853250474026) (lf 86321394720901)) (node (lf 103365704237196) (lf 9297942725255005323292) (lf 103365704237196) (lf 103365704237196)) (node (lf 62128917192783) (lf 115455096930312) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 891816085010481160) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220755) (lf 783720904101576748) (lf 1098981670956597308) (lf 1220755)) (node (lf 64325524299813) (lf 8855301941074556616748) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191327264458147414166) (lf 1004411579561197604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 9002839847275296391180) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638229) (lf 963877535123947578) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860077) (lf 9298239972726016966702) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353181) (lf 891816085010505788) (lf 16980353181) (lf 16980353181)) (node (lf 17249050873) (lf 7674692292762348781588) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 7674755351953225105444) (lf 2483200005)) (node (lf 466983) (lf 1134986279256490000) (lf 466983) (lf 466983)) (node (lf 48933703852101) (lf 1135026961187029064) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742795) (lf 846758097832804360) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301985295) (lf 3178869) (lf 7674692309255023198258) (lf 5301985295)) (node (lf 532527) (lf 9297996768450533867548) (lf 532527) (lf 532527)) (node (lf 16175079633) (lf 1004403881369075724) (lf 16175079633) (lf 16175079633)) (node (lf 139104933028069) (lf 1098987168514752520) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 819750800632234030) (lf 990895279363031100) (lf 12282159239)) (node (lf 135802102669479) (lf 8265123224305089069100) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 860288695038050342) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 990868891083964428) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270351) (lf 123158389325896) (lf 270351) (lf 270351)) (node (lf 103916399599773) (lf 981890277923356724) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890961617) (lf 122609505796164) (lf 123709890961617) (lf 123709890961617)) (node (lf 3318163) (lf 945837292856688660) (lf 3318163) (lf 3318163)))) (node (node (node (lf 891803995751956615) (lf 3342667) (lf 7674611237864660615206) (lf 891803995751956615)) (node (lf 129205167055019) (lf 1008885487811231760) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 9150566962934502342742) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590572) (lf 801731996492808200) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 82209907356971112272592904) (lf 3441021) (lf 9002983983354093436978) (lf 82209907356971112272592904)) (node (lf 11216124835161132335120) (lf 6715398563727063498796) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 133605361377491) (lf 747678908379611156) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 7748299120674179547148) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378259) (lf 1135002774548742190) (lf 134148204101700) (lf 1946378259)) (node (lf 66524816023605) (lf 1116988373152989230) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407855771) (lf 1004406082405629994) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056863) (lf 6789149498030877360148) (lf 1056863) (lf 1056863))) (node (node (lf 1564823) (lf 1135026965952036954) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 1117010363385823284) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 990900776048754758) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 6936741473815424745508) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13624369291) (lf 3424599) (lf 1098969576328691750) (lf 13624369291)) (node (lf 3020201997) (lf 9298167898639304491024) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929432590) (lf 91265840758792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 97861098684424) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 878307490117713936) (lf 7969885253729721565240) (lf 10134659219)) (node (lf 31339638579237) (lf 1116987273641361452) (lf 31339638579237) (lf 31339638579237)) (node (lf 134155184259220) (lf 1004421474092253204) (lf 134155184259220) (lf 134155184259220)) (node (lf 17249018101) (lf 7674593209172499939340) (lf 17249018101) (lf 17249018101))) (node (node (lf 33537051025421) (lf 136347495333923) (lf 1098997064119713880) (lf 33537051025421)) (node (lf 102816351084699) (lf 9150449847353957941294) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 1004421476105519154) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 7748434233061047418900) (lf 2023663) (lf 2023663))) (node (node (lf 1581217) (lf 774698304234946576) (lf 1581217) (lf 1581217)) (node (lf 565315) (lf 8855301948771138011194) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 990906273606893648) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 7969795170742057713700) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 7674674287159932289060) (lf 90117)) (node (lf 303139) (lf 7600833256674315042832) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 8265123232001670463546) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 115455969452114) (lf 6778560549) (lf 6778560549))) (node (node (lf 80999653353768227677749252) (lf 3277145) (lf 1098969576329019430) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 6715389547731715719196) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532717255) (lf 122607894986760) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194321) (lf 1098976173398310920) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161207443) (lf 1116999919636250640) (lf 7969930289725995352120) (lf 14161207443)) (node (lf 64325524299827) (lf 8264961094718503436332) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106587159) (lf 1099000914557960212) (lf 48934106587159) (lf 48934106587159)) (node (lf 17249018041) (lf 6789203536828359393292) (lf 17249018041) (lf 17249018041))) (node (node (lf 51131384569869) (lf 138551552344116) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 1116988373153153070) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 101161445654584) (lf 14832853149) (lf 14832853149)) (node (lf 9445859000902036996286) (lf 828743699860488212) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3506491) (lf 936838887815807012) (lf 1335443)) (node (lf 100617059360903) (lf 8855220860888101011472) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575865442498) (lf 9298276011418640646208) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16712081639) (lf 846753699786227720) (lf 16712081639) (lf 16712081639))) (node (node (lf 95118293049477) (lf 3539297) (lf 972870985248866346) (lf 95118293049477)) (node (lf 96218744414351) (lf 963856087936040988) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843385361) (lf 122610311200776) (lf 62127843385361) (lf 62127843385361)) (node (lf 9224480056519836713138) (lf 990895278289027080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312389) (lf 864785697394393132) (lf 8117459208518689669180) (lf 10537312389)) (node (lf 93091568025198314593337364) (lf 1008900880974020652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348809) (lf 1004418176631062564) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846119099) (lf 891789696731480076) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386137229) (lf 107215269199936) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221912093) (lf 1116992771199516724) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 1004421476776607804) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 936830091722784788) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 8117504231320823922724) (lf 11074183301)) (node (lf 3825508361) (lf 9297996761853464100880) (lf 3825508361) (lf 3825508361)) (node (lf 12101460473106039078920) (lf 8043744299713359953998) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040943819) (lf 765702099425329160) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3408249) (lf 936846584397201458) (lf 11745222795)) (node (lf 7583686673) (lf 9298023790048298139676) (lf 7583686673) (lf 7583686673)) (node (lf 1728595) (lf 909804096918732812) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1098992666072973320) (lf 2023543) (lf 2023543))) (node (node (lf 12416458901) (lf 107214061240366) (lf 972886377069330500) (lf 12416458901)) (node (lf 9076653869361651925142) (lf 9298167914032467279916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 1004413778718703654) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 6789140490831622602772) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86441664369572614215221262) (lf 1008919577168183374) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139101174472861) (lf 113254932742196) (lf 139101174472861) (lf 139101174472861)) (node (lf 9445746397716005191840) (lf 120952655151172) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178765) (lf 6272640672762163413028) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006739467) (lf 3178833) (lf 9002812839971183280166) (lf 1006739467)) (node (lf 8633913991695749628042) (lf 8043708236831480463376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14765654218) (lf 122606552866852) (lf 14765654218) (lf 14765654218)) (node (lf 7449960527) (lf 936839987327189000) (lf 7449960527) (lf 7449960527))) (node (node (lf 114358941237388) (lf 3408255) (lf 7674692312553558081592) (lf 114358941237388)) (node (lf 92487031319405306755432466) (lf 8264925065921484406828) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14564352149) (lf 1004406080929234964) (lf 14564352149) (lf 14564352149)) (node (lf 2039929) (lf 6789140486433576091660) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 107215269134388) (lf 9002947965552190685254) (lf 10537361555)) (node (lf 16711622839) (lf 9297978763947629002798) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 990885382885965866) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 6789167512429386874900) (lf 909407) (lf 909407))) (node (node (lf 2214830097) (lf 1135043458626453624) (lf 2214830097) (lf 2214830097)) (node (lf 1581121) (lf 1117015860944044084) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1099000917913403462) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 7748398213060121411620) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 828752498637864996) (lf 155659)) (node (lf 1368227) (lf 8855211853688846254096) (lf 1368227) (lf 1368227)) (node (lf 11953940559313576148996) (lf 1080969471201968192) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 118754504335448) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887652997285959254020) (lf 3539291) (lf 7305739408983605051434) (lf 9887652997285959254020)) (node (lf 103915460059301) (lf 8264916049926136627228) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297806) (lf 14965833736) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679251) (lf 909828284765110280) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 878307490923020316) (lf 9002983986652628320312) (lf 1220629)) (node (lf 33538930286629) (lf 8855274919476792344620) (lf 33538930286629) (lf 33538930286629)) (node (lf 47834326425623) (lf 860288694903832612) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 801717706734059532) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736230924) (lf 981891933365026870) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 9298086850338686091310) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 972882535221231672) (lf 15101304989) (lf 15101304989)) (node (lf 8658067553) (lf 7748461254658811691028) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1098968476817063972) (lf 872488965)) (node (lf 1035927981531652258) (lf 864770297587728400) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486466157489704943750) (lf 1080977167783411784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16108011748) (lf 76973061799944) (lf 16108011748) (lf 16108011748))) (node (node (lf 6346382602072256233604) (lf 3244397) (lf 7305739413381651562546) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 1116978477548339228) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716465226540187664) (lf 134148203995144) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13724936103172250681444) (lf 114354578554888) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838921751) (lf 963877534184423468) (lf 8117477222917199183932) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 8265069181109560524844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054346977352) (lf 105014367191076) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 70926889558125) (lf 891789699281633292) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6936696433977169445004) (lf 1008913531800387648) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570810925) (lf 963872580610506804) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827023) (lf 1098981670956818492) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 7453376399873705295892) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3424585) (lf 9002956954059747770404) (lf 4764803079)) (node (lf 90068884532267570048622626) (lf 8043645186436697161744) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12175328513094792527882) (lf 8265123242996786741326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 90164517175304) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892968591) (lf 3506553) (lf 7748524321546269409330) (lf 13892968591)) (node (lf 4362444817) (lf 1116978477548503068) (lf 4362444817) (lf 4362444817)) (node (lf 12470512453668770955282) (lf 990868890211549196) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986798647) (lf 120953527566344) (lf 7986798647) (lf 7986798647))) (node (node (lf 101165808402580) (lf 981880387217866798) (lf 972891874627551300) (lf 101165808402580)) (node (lf 35737953558581) (lf 837765192095268910) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357895706) (lf 105014501408806) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975676) (lf 7453223277486374420500) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1564833) (lf 1008923977362178134) (lf 1564833) (lf 1564833)) (node (lf 1135012671898730652) (lf 131948912115764) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876645) (lf 134148203995204) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 747687702660694052) (lf 3293453) (lf 3293453)))) (node (node (node (lf 5033517067) (lf 3342673) (lf 7969822193439333613606) (lf 5033517067)) (node (lf 3020251149) (lf 9298086833846011674640) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 122604941836296) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 828755793682972680) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 123158389325859) (lf 891813885987291192) (lf 1204243)) (node (lf 133603213598867) (lf 819749693805723692) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443482329) (lf 1004411578487455764) (lf 16443482329) (lf 16443482329)) (node (lf 113643749955258445950812216) (lf 7674584201973245181964) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550627475) (lf 113262784528436) (lf 9002983994349209714758) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 9297996778346138517550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 1004403883919212594) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 765693307761541140) (lf 2105583) (lf 2105583))) (node (node (lf 6509830161) (lf 6862891436130552741904) (lf 6509830161) (lf 6509830161)) (node (lf 141300197728441) (lf 1135043453861691444) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 1004421477716131914) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 6789203550022498926628) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 7453331372673524531236) (lf 1204357)) (node (lf 3557138469) (lf 6715398548333900709904) (lf 3557138469) (lf 3557138469)) (node (lf 47834058006599) (lf 8043708263219759530048) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023655) (lf 122610311331932) (lf 2023655) (lf 2023655))) (node (node (lf 95118293049483) (lf 3342685) (lf 846770195682263082) (lf 95118293049483)) (node (lf 846771849111306380) (lf 783712100559470620) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 122609103093768) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 101162317971464) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182836931262867980292) (lf 1008913529384468508) (lf 972880879511175228) (lf 10182836931262867980292)) (node (lf 64325255864357) (lf 7896071249239915102252) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 90166329376804) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599027) (lf 7748461250260765179916) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186381) (lf 1135014320695902262) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504365) (lf 9150593962542034059310) (lf 33539064504365) (lf 33539064504365)) (node (lf 2072797) (lf 1099000916973879352) (lf 2072797) (lf 2072797)) (node (lf 8658034753) (lf 9002839851673342902292) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 7969885242734605287460) (lf 1409392645)) (node (lf 319525) (lf 1008885487811067920) (lf 319525) (lf 319525)) (node (lf 48933703852103) (lf 1008923970718318664) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 765693303332175880) (lf 1925227) (lf 1925227))) (node (node (lf 3154239499) (lf 3285391) (lf 828760195219259442) (lf 3154239499)) (node (lf 4362461229) (lf 837755297430192156) (lf 4362461229) (lf 4362461229)) (node (lf 132506252353743) (lf 1004392886252634124) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104933028083) (lf 936857579513495560) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1761431) (lf 1116987276527599660) (lf 945859283089244220) (lf 1761431)) (node (lf 101717107957911) (lf 8043744281021662281772) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777879) (lf 1099000915631702052) (lf 1777879) (lf 1777879)) (node (lf 68726792364093) (lf 9002956940865608237068) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414155484147122316) (lf 113262784528456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187757) (lf 105557948629044) (lf 106115557187757) (lf 106115557187757)) (node (lf 106390194929471084095537184) (lf 111057050353732) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3252619) (lf 909808495837659156) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 9003001990056021557284) (lf 11208417415)) (node (lf 96218878664843) (lf 9298023783451228373008) (lf 96218878664843) (lf 96218878664843)) (node (lf 15772278987) (lf 9298167932724164952142) (lf 15772278987) (lf 15772278987)) (node (lf 110016824881924623630630956) (lf 990882084149297160) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 44531361882121) (lf 3375485) (lf 9002947954557074407474) (lf 44531361882121)) (node (lf 925761) (lf 9298167905236374257692) (lf 925761) (lf 925761)) (node (lf 14430134419) (lf 1099000914021089292) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 6936642381429482881036) (lf 16712130775) (lf 16712130775))) (node (node (lf 118759605141654) (lf 1080971124630487086) (lf 118754504278084) (lf 118759605141654)) (node (lf 66524816023607) (lf 963865983540690990) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 1098969576328912934) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056891) (lf 738671709997269012) (lf 1056891) (lf 1056891))) (node (node (lf 1564827) (lf 1008926174237950042) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 1080977167783411764) (lf 532543) (lf 532543)) (node (lf 942187) (lf 1004418178912763974) (lf 942187) (lf 942187)) (node (lf 3391763) (lf 747687705345048612) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13624254603) (lf 3277139) (lf 9002857875967457067046) (lf 13624254603)) (node (lf 59926403964965) (lf 8265123208911926280208) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556295) (lf 90166329114632) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 93465736462344) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570256915) (lf 79168327147536) (lf 101162318069816) (lf 5570256915)) (node (lf 1089973376418857106) (lf 963864884029063212) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134155184308434) (lf 945837291984273428) (lf 134155184308434) (lf 134155184308434)) (node (lf 16712130805) (lf 9002749775282748817420) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698373275) (lf 123151745187875) (lf 972891875969794128) (lf 14698373275)) (node (lf 138001394393267) (lf 8043645202929371578414) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492374438441861148) (lf 1004411580500721714) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056431) (lf 801722102096216084) (lf 2056431) (lf 2056431))) (node (node (lf 12953329821) (lf 8855139796094808195088) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151776) (lf 1116992771199664182) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1597603) (lf 1099000918181838922) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 7453286336677250744356) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 8117414159328276348964) (lf 1204359)) (node (lf 125355399856260) (lf 7600842263873569800208) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217821732469624815622) (lf 9150566950839874437184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 666609712007053320) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940485) (lf 3440993) (lf 9002902914162754109482) (lf 9731940485)) (node (lf 103365704188044) (lf 819740897712701468) (lf 103365704188044) (lf 103365704188044)) (node (lf 53331750412305) (lf 122609640030216) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 909830483788398600) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 878297596391964716) (lf 7453376421863937851452) (lf 10537312403)) (node (lf 64325524299797) (lf 9150449846254446313516) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061571222) (lf 1004413778584485924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 7305757406889440149516) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682645) (lf 1008913531397734458) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860061) (lf 837769590141796404) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 891816086688284732) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 7969840197942238478356) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 7748542328248197529636) (lf 4630683653)) (node (lf 319497) (lf 7084369458605781860368) (lf 319497) (lf 319497)) (node (lf 44535120437257) (lf 1080987063388209224) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 936830091722391560) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 3277173) (lf 7969840214434912895026) (lf 9731956875)) (node (lf 385041) (lf 864776895194464284) (lf 385041) (lf 385041)) (node (lf 15101206673) (lf 1004406080392364044) (lf 15101206673) (lf 15101206673)) (node (lf 16980582645) (lf 972888576092618760) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642887) (lf 837765199141748782) (lf 1098981670956924988) (lf 14429642887)) (node (lf 100617327796375) (lf 8855419034664868462636) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 1004403883113906214) (lf 16711950553) (lf 16711950553)) (node (lf 139105067245789) (lf 1098955282677858316) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221207) (lf 131954482479176) (lf 221207) (lf 221207)) (node (lf 139100906021037) (lf 1008911876090232884) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345474265) (lf 115454224400447) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211529) (lf 972858890620960788) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4899020807) (lf 3359055) (lf 765703203366191142) (lf 4899020807)) (node (lf 6862972516324592599178) (lf 1080943082922901520) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832771275) (lf 8855446079352376918102) (lf 14832771275) (lf 14832771275)) (node (lf 13429788193594314358828) (lf 828753594659684360) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 114908697059469) (lf 3506557) (lf 990889781804892210) (lf 114908697059469)) (node (lf 1466419) (lf 7084333445201925619756) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 1004393986301149204) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 666609717912698892) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378251) (lf 100059182432291) (lf 7969903275824812474438) (lf 1946378251)) (node (lf 8120639541) (lf 1135002771930906670) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675210) (lf 93464864260138) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 6936723450620822208532) (lf 1007735) (lf 1007735))) (node (node (lf 1826967) (lf 1080987068958376032) (lf 1826967) (lf 1826967)) (node (lf 1581247) (lf 1135024762163740724) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1004423676470984774) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 765702101170208804) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13624500363) (lf 3473751) (lf 7969930279830390702118) (lf 13624500363)) (node (lf 7315234853) (lf 9150666003643397701648) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300615) (lf 122606686879752) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855513644349823500462) (lf 891810587452260360) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 107212047974416) (lf 891813888537444408) (lf 10403094675)) (node (lf 31339638579221) (lf 1135001672419278892) (lf 31339638579221) (lf 31339638579221)) (node (lf 134155184308372) (lf 990873288258060308) (lf 134155184308372) (lf 134155184308372)) (node (lf 16712114393) (lf 747674511205515276) (lf 16712114393) (lf 16712114393))) (node (node (lf 18143888187405) (lf 136350381572148) (lf 18143888187405) (lf 18143888187405)) (node (lf 138001260109995) (lf 9298023799943902789678) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810651) (lf 990889780932476978) (lf 1810651) (lf 1810651)) (node (lf 2023647) (lf 7969795161945964691476) (lf 2023647) (lf 2023647))) (node (node (lf 1843361) (lf 6715389541134645952528) (lf 1843361) (lf 1843361)) (node (lf 581699) (lf 9298023806540972556346) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1004423677142073424) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 8117369123332002562084) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 7748461263454904713252) (lf 155653)) (node (lf 352291) (lf 7895981161854204739600) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 9298239979323086733370) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 1098993765584617535) (lf 2007269) (lf 2007269))) (node (node (lf 9887580933094851559428) (lf 3359067) (lf 6789203553321033809962) (lf 9887580933094851559428)) (node (lf 59927477723173) (lf 7084324429206577840156) (lf 59927477723173) (lf 59927477723173)) (node (lf 113813078204559) (lf 103358321360904) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952529) (lf 846777889042399240) (lf 17248952529) (lf 17248952529))) (node (node (lf 12013756563) (lf 783715955829489692) (lf 9002947957855609290808) (lf 12013756563)) (node (lf 29140480991253) (lf 9150404810258172526636) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 860278799299035172) (lf 65426915254343) (lf 65426915254343)) (node (lf 16711884985) (lf 7305712370893166362636) (lf 16711884985) (lf 16711884985))) (node (node (lf 85835946946058649289785356) (lf 878307492667850806) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 1135002771931070510) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 122607895085112) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 7305739396888977145876) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3522875) (lf 945846087204765732) (lf 1597587)) (node (lf 127005875364007) (lf 9150368766067990708240) (lf 127005875364007) (lf 127005875364007)) (node (lf 963883583311200390) (lf 963883575726948424) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712081637) (lf 76970377445384) (lf 16712081637) (lf 16712081637))) (node (node (lf 10537246853) (lf 3162467) (lf 1098971775352274986) (lf 10537246853)) (node (lf 131403384971431) (lf 981870486713958428) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192721) (lf 12818677768) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 103361341259784) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 878307491996762156) (lf 891816087560699964) (lf 1237015)) (node (lf 1499191) (lf 1080958476085690412) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1004421475165995044) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298289549712696230074) (lf 936825693676273676) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572181645) (lf 927848738507571264) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311917) (lf 1135007169977434164) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843423) (lf 990895278490615868) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 945837291111743508) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 90169886736517) (lf 3211591) (lf 936838889694953508) (lf 90169886736517)) (node (lf 466953) (lf 864770298124697616) (lf 466953) (lf 466953)) (node (lf 1663051) (lf 8265105228598277226574) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 801730896981164040) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 3424633) (lf 945853783786160178) (lf 13892706443)) (node (lf 532525) (lf 927827290380369948) (lf 532525) (lf 532525)) (node (lf 12470512453668972421186) (lf 936825694683004940) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147479) (lf 115455969345544) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942549) (lf 927837191689322542) (lf 108858899480644) (lf 14563942549)) (node (lf 9076653869361651826838) (lf 9298239971626505338924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626072694859) (lf 945860936248999974) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224522429) (lf 6936714443421567451156) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319067) (lf 1008919579315667022) (lf 1319067) (lf 1319067)) (node (lf 139100905906333) (lf 117653516124212) (lf 139100905906333) (lf 139100905906333)) (node (lf 9445746397716005126304) (lf 122610311200836) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195149) (lf 6567788577942053109796) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1812045835) (lf 3211601) (lf 6936804525309719674918) (lf 1812045835)) (node (lf 1417261) (lf 8265069165716397735952) (lf 1417261) (lf 1417261)) (node (lf 13960298636) (lf 122607492390962) (lf 13960298636) (lf 13960298636)) (node (lf 7449927727) (lf 972868784883023880) (lf 7449927727) (lf 7449927727))) (node (node (lf 936836693155233932) (lf 3441023) (lf 7969840217733447778360) (lf 936836693155233932)) (node (lf 92487031319406406267060242) (lf 8855220876281263800364) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16443482323) (lf 81370236354580) (lf 16443482323) (lf 16443482323)) (node (lf 70926621122649) (lf 6936714439023520940044) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10537361547) (lf 4832264227) (lf 9002956972751445442630) (lf 10537361547)) (node (lf 16711688377) (lf 7084387489496965791790) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1004423674591936554) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 6936741465019331723284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346525) (lf 6346382602065745772560) (lf 4362346525) (lf 4362346525)) (node (lf 4362575929) (lf 1135030259721961524) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 936859779543466058) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 7969759141945038684196) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 9002839860469435924516) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 9150359758868735950864) (lf 1400995) (lf 1400995)) (node (lf 11953940559313576148996) (lf 1116998268757803072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798663) (lf 1098997064119607384) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887652997286160605188) (lf 3178845) (lf 7748461266753439596586) (lf 9887652997286160605188)) (node (lf 95119232770189) (lf 8855211860285916020764) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125265038) (lf 108858027065352) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 936849882931986440) (lf 7852679219) (lf 7852679219))) (node (node (lf 1243008891726479364) (lf 107212853280796) (lf 891816085010546748) (lf 1243008891726479364)) (node (lf 33538930286613) (lf 9297996777246626889772) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426781003799) (lf 1004403882979688484) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389615675) (lf 9002812825677532119052) (lf 8389615675) (lf 8389615675))) (node (node (lf 86322065875085) (lf 1008913531129298998) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026805) (lf 8855401021365870575662) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980386013) (lf 1004421476508172344) (lf 16980386013) (lf 16980386013)) (node (lf 8658067521) (lf 7969822183543728963604) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 7453376408669798318116) (lf 1409359877)) (node (lf 1035923583015338118) (lf 79169669464080) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 1117005965339246664) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644882660) (lf 1098955282677071880) (lf 16644882660) (lf 16644882660))) (node (node (lf 1171471) (lf 3260781) (lf 7674674294856513683506) (lf 1171471)) (node (lf 1071961176664260750) (lf 1134992876326256668) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206735) (lf 134155384815624) (lf 15101206735) (lf 15101206735)) (node (lf 13724918087124272316468) (lf 118753161936904) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1237139) (lf 1008900885470511148) (lf 909830486070214716) (lf 1237139)) (node (lf 93696104730989123407855638) (lf 8855364991469339918380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248486510664) (lf 90167202013220) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 68727329366109) (lf 9002902897670079692812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117288054694580748428) (lf 1080971125838446656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570810909) (lf 1008908577555300404) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 1099000917242314812) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 891794097328144404) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 972867686713983012) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 8265006115321614434320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328519691862294538) (lf 8855419053356566134862) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1126030764498567338) (lf 891802890870751240) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 7600842263877932630150) (lf 3539321) (lf 891810590002561074) (lf 7600842263877932630150)) (node (lf 7583834157) (lf 1134992876326420508) (lf 7583834157) (lf 7583834157)) (node (lf 102158438020456222074355730) (lf 1004423672578670604) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 134148204101640) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757994446996) (lf 1008901984982138926) (lf 114356457701444) (lf 118757994446996)) (node (lf 3825655861) (lf 864786790262145070) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439179) (lf 91266713640998) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 7674584206371291693076) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1826977) (lf 1080981571400237142) (lf 1826977) (lf 1826977)) (node (lf 9298023808194401632412) (lf 136347495497780) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 942181) (lf 134155384815684) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 7674593222366639472676) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597722763) (lf 3162451) (lf 828753598149492774) (lf 9597722763)) (node (lf 7315234859) (lf 8043744265628499492880) (lf 7315234859) (lf 7315234859)) (node (lf 44535523139655) (lf 81370235961352) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 846770192460890120) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 774708755769425936) (lf 936849882932084792) (lf 3422724115)) (node (lf 837769598262853778) (lf 864785690750517292) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832836757) (lf 909808494965243924) (lf 14832836757) (lf 14832836757)) (node (lf 13872496543863466033208) (lf 7748371178268217606156) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698111123) (lf 117653515960355) (lf 990900776921169990) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 864786790799114286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 1004406082942500914) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 9002776801278559600660) (lf 2105567) (lf 2105567))) (node (node (lf 6510092321) (lf 7084252365015470014480) (lf 6510092321) (lf 6510092321)) (node (lf 869299194305118368) (lf 864791188845625398) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925315) (lf 990902975072010314) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 6936777502612443775012) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 7674692301558441803812) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 6862972500923845558288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 47834057990151) (lf 8265069192104676802624) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892551) (lf 1098999263142862940) (lf 1892551) (lf 1892551))) (node (node (lf 10537246859) (lf 3318163) (lf 936842186350690346) (lf 10537246859)) (node (lf 103365704237220) (lf 7084333436405832597532) (lf 103365704237220) (lf 103365704237220)) (node (lf 62127843434569) (lf 114355585286152) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662547) (lf 1098979471933243400) (lf 16443662547) (lf 16443662547))) (node (node (lf 1243022086335799300) (lf 1116999920441557020) (lf 990895278289092668) (lf 1243022086335799300)) (node (lf 64325255864341) (lf 8043645201829859950636) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 122606552907812) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599019) (lf 7969822179145682452492) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730843) (lf 878307492936286266) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504349) (lf 9298167915131978907694) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810589) (lf 103360468910140) (lf 1810589) (lf 1810589)) (node (lf 8657969249) (lf 846758098370002964) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 891802893421166628) (lf 2483134469)) (node (lf 3825524773) (lf 1080943082922737680) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453641) (lf 1135024762163740744) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 801722100888010760) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301723147) (lf 3457393) (lf 9002839868166017318962) (lf 5301723147)) (node (lf 3154485265) (lf 8264979100320919928860) (lf 3154485265) (lf 3154485265)) (node (lf 123709085573265) (lf 860278797688422412) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712114419) (lf 972886377069330440) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282159251) (lf 1135001675037114412) (lf 972880880853516348) (lf 12282159251)) (node (lf 135802102669491) (lf 8265105209906579554348) (lf 135802102669491) (lf 135802102669491)) (node (lf 136904298930391) (lf 860280998456541222) (lf 136904298930391) (lf 136904298930391)) (node (lf 114852675792889672658288700) (lf 972854492574449676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615890572) (lf 117660831105096) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557187741) (lf 927847081589604404) (lf 106115557187741) (lf 106115557187741)) (node (lf 106390194929471084095471648) (lf 122609103093828) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 9002920916466635718676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 1098968476817391652) (lf 13355901063)) (node (lf 129204361732267) (lf 927820693310603280) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893197963) (lf 8265123247394833252438) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144620) (lf 90167201529864) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5435957261) (lf 3391869) (lf 9002956961756329164850) (lf 5435957261)) (node (lf 925713) (lf 9298239962830412316700) (lf 925713) (lf 925713)) (node (lf 16309248211) (lf 1004392886789505044) (lf 16309248211) (lf 16309248211)) (node (lf 16712130743) (lf 7305577262904345001996) (lf 16712130743) (lf 16712130743))) (node (node (lf 118759605141652) (lf 1116988376039227438) (lf 1098997064119550020) (lf 118759605141652)) (node (lf 8120639543) (lf 1008901980485484590) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855819) (lf 1004400584847409194) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 9002749779680795328532) (lf 1056887) (lf 1056887))) (node (node (lf 1826971) (lf 1008926176385433690) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 1117005965339246644) (lf 516155) (lf 516155)) (node (lf 876579) (lf 972886377539240006) (lf 876579) (lf 876579)) (node (lf 3178773) (lf 9002758795676143108132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11476787339) (lf 3342675) (lf 936839987327434790) (lf 11476787339)) (node (lf 59926403964941) (lf 8855446040869469945872) (lf 59926403964941) (lf 59926403964941)) (node (lf 43435743043599) (lf 122606552645640) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 828760191729549320) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570453523) (lf 107212047810576) (lf 1098979471933341752) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 1008900880973856812) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120960776290452) (lf 1004418175557320724) (lf 120960776290452) (lf 120960776290452)) (node (lf 16712130777) (lf 6567788564747913576460) (lf 16712130777) (lf 16712130777))) (node (node (lf 8043618171440365453450) (lf 123151745310772) (lf 9002983999846767853648) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 8265006131814288850990) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 1004413779524010034) (lf 15101305051) (lf 15101305051)) (node (lf 2056415) (lf 7305712375291212873748) (lf 2056415) (lf 2056415))) (node (node (lf 15100813469) (lf 9297861653864642740240) (lf 15100813469) (lf 15100813469)) (node (lf 1153027620231119008) (lf 864793387868880954) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8929278100447367282850) (lf 945870277333106768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 7674647265562168016932) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 846766897147379748) (lf 1597575)) (node (lf 1026915284114751620) (lf 7895990169053459496976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 9150593972437638709312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 738667307118723080) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 3473761) (lf 936842188229836842) (lf 95118293082253)) (node (lf 1433647) (lf 837755296490618908) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 118753631862792) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 936852081955274760) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 94568939159596) (lf 7674737350748855124028) (lf 10537312389)) (node (lf 64324987297813) (lf 9298023798844391161900) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 936838888822538276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 7674692288364302270476) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638221) (lf 1116999922454822970) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 864791188308672564) (lf 35738221977645) (lf 35738221977645)) (node (lf 794719) (lf 1004411581171810364) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 846758101054357524) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 909817291930681380) (lf 4630814725)) (node (lf 3825524745) (lf 8855256889685120040976) (lf 3825524745) (lf 3825524745)) (node (lf 48933166948361) (lf 1117015860944044104) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960523) (lf 81371108376584) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731956871) (lf 3309941) (lf 846774593728774194) (lf 9731956871)) (node (lf 925743) (lf 8265006121918684200988) (lf 925743) (lf 925743)) (node (lf 16174948497) (lf 76972189843468) (lf 16174948497) (lf 16174948497)) (node (lf 16712114405) (lf 111057922768904) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429905047) (lf 864786796906020910) (lf 909835981346619460) (lf 14429905047)) (node (lf 135801968418983) (lf 9150566939844758159404) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843417) (lf 105014501081126) (lf 1843417) (lf 1843417)) (node (lf 139105067245757) (lf 6125057704176870785044) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221199) (lf 136352529055816) (lf 221199) (lf 221199)) (node (lf 139100906021021) (lf 1080969471201902644) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709622460577) (lf 115455096930372) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227913) (lf 9002983966861419020308) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4899020805) (lf 3457359) (lf 9002776811174164250662) (lf 4899020805)) (node (lf 8633913991695816810658) (lf 1116971880478736400) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14027415693) (lf 8855446081551400173658) (lf 14027415693) (lf 14027415693)) (node (lf 1957999) (lf 846767993437601800) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817677) (lf 3539325) (lf 1098976173398786098) (lf 114909770817677)) (node (lf 32439284441139) (lf 783720897994670124) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 1004396185324437524) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 9002677717688710758412) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 102265520603188) (lf 9002920943954426413126) (lf 3959660571)) (node (lf 8120705081) (lf 7084369475098456277038) (lf 8120705081) (lf 8120705081)) (node (lf 8191345281055680184474) (lf 122606955561002) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 747678909252026388) (lf 1007711) (lf 1007711))) (node (node (lf 1564815) (lf 1117015865977405536) (lf 1564815) (lf 1564815)) (node (lf 1564859) (lf 1008926169741606964) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 108858899685446) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 7305676355290286866468) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155085) (lf 3490135) (lf 9002947947960004640806) (lf 1155085)) (node (lf 4094009357) (lf 9298239956233342550032) (lf 4094009357) (lf 4094009357)) (node (lf 131405666967755) (lf 122606955347976) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 936846584397053960) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 963877532305375248) (lf 9002902921859335503928) (lf 12013707411)) (node (lf 64325255864371) (lf 7084369473998944649260) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 105013293449236) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 7305676342096147333132) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537050976269) (lf 136347495456820) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109979) (lf 963865983540854830) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353243) (lf 122607492759602) (lf 16980353243) (lf 16980353243)) (node (lf 2023615) (lf 801722104780570644) (lf 2023615) (lf 2023615))) (node (node (lf 12953329809) (lf 6862963493724590800912) (lf 12953329809) (lf 12953329809)) (node (lf 614467) (lf 1008908577555415098) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 114356457824336) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 801730900873592868) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90119) (lf 3309875) (lf 7969822192339821985828) (lf 90119)) (node (lf 417827) (lf 8043555114444149587984) (lf 417827) (lf 417827)) (node (lf 1459221259681833026) (lf 927847081589669952) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1876133) (lf 1099000918718709842) (lf 1876133) (lf 1876133))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 801734199408476202) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 774704902646890524) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297862) (lf 122608163454984) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541456) (lf 101159633616904) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161240211) (lf 107212853116956) (lf 8117540271112959230008) (lf 14161240211)) (node (lf 64324987412517) (lf 9297978762848117375020) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 1004393987374891044) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854497302812229816) (lf 7674647252368028483596) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280084) (lf 107214598111286) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 8265069182209072152622) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843421) (lf 1004411580903374904) (lf 1843421) (lf 1843421)) (node (lf 8658067577) (lf 7453313349478921994260) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3244349) (lf 972867685371641892) (lf 7158066364012550996100)) (node (lf 127005338427527) (lf 9297942718657935556624) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035941177349128326) (lf 981897974504865864) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549855972) (lf 891789696731021320) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 11610988677) (lf 3178861) (lf 6936804531906789441586) (lf 11610988677)) (node (lf 131403384938639) (lf 1008892084880834588) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078771784) (lf 7248535560) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 68727597867061) (lf 1098981670956531720) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3691175955) (lf 94568939323436) (lf 9002902924058358759484) (lf 3691175955)) (node (lf 65424633258007) (lf 1116987273641525292) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526426882121) (lf 990882084351082532) (lf 66526426882121) (lf 66526426882121)) (node (lf 2072701) (lf 945832893065232396) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 963877535526600768) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311901) (lf 864793387331960884) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827035) (lf 105015977803836) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 81371108769812) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3227975) (lf 9002947946860493013028) (lf 1105927)) (node (lf 1400875) (lf 7600923328666862616592) (lf 1400875) (lf 1400875)) (node (lf 12175328519692063694914) (lf 8855401038958056620110) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250187) (lf 828752495148040200) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222791) (lf 3449251) (lf 97863783186482) (lf 11745222791)) (node (lf 368657) (lf 981870486714122268) (lf 368657) (lf 368657)) (node (lf 12470404365078690807826) (lf 945832893937762316) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147447) (lf 118754504278024) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139157) (lf 963865988708352046) (lf 1098987168514752580) (lf 14564139157)) (node (lf 9076653868811560468630) (lf 9298276000423524368428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104575551798932480008470554) (lf 945847187588923430) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104664395965) (lf 738671707312914452) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319063) (lf 981902379597906006) (lf 1319063) (lf 1319063)) (node (lf 864795044787617948) (lf 119852807815220) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9445746397715736690848) (lf 7248535620) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244301) (lf 6789149506826970382372) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2885787659) (lf 3244369) (lf 828753595465138214) (lf 2885787659)) (node (lf 3020251173) (lf 8855364976076177129488) (lf 3020251173) (lf 3020251173)) (node (lf 14765605004) (lf 12818571332) (lf 14765605004) (lf 14765605004)) (node (lf 7449731119) (lf 990883183660941320) (lf 7449731119) (lf 7449731119))) (node (node (lf 114359947894926) (lf 3506559) (lf 846777892263657528) (lf 114359947894926)) (node (lf 102816619585683) (lf 9150368781461153497132) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832787605) (lf 122605479165972) (lf 14832787605) (lf 14832787605)) (node (lf 13872528070710259515480) (lf 738667309266403340) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12550643867) (lf 4832387124) (lf 8117540278809540624454) (lf 12550643867)) (node (lf 136352328261814) (lf 8264979110216524578862) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725987057755) (lf 93465736896554) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 7305676346494193844244) (lf 2105595) (lf 2105595))) (node (node (lf 6509830173) (lf 6420169578360718196752) (lf 6509830173) (lf 6509830173)) (node (lf 96718788228421268288241696) (lf 1117024657037197364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 945866978798223434) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 765702103854563364) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 846766894463025188) (lf 1106053)) (node (lf 1466531) (lf 9297933711458680799248) (lf 1466531) (lf 1466531)) (node (lf 1459221259480481796) (lf 1135012667535720512) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 1099000919121363032) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 3244381) (lf 7969822195638356869162) (lf 86321394720907)) (node (lf 103915460059277) (lf 9150359765465805717532) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092016033906830) (lf 122608834625544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 972878680487821320) (lf 7718199347) (lf 7718199347))) (node (node (lf 1243022086335799314) (lf 963877533110681628) (lf 936852081955340348) (lf 1243022086335799314)) (node (lf 64325524332597) (lf 864785691287486508) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215052822) (lf 860290893927120932) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255266907) (lf 7305739392490930634764) (lf 8255266907) (lf 8255266907))) (node (node (lf 103914386186389) (lf 1080963977066709046) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026781) (lf 8265123225404600696878) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304989) (lf 101162318291000) (lf 15101304989) (lf 15101304989)) (node (lf 8658034801) (lf 8117396136133673811988) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 7674737337554715590692) (lf 2483101701)) (node (lf 1035927981061849222) (lf 927820693310439440) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 1135020364117164104) (lf 48933166964805) (lf 48933166964805)) (node (lf 16644964582) (lf 738671705165299720) (lf 16644964582) (lf 16644964582))) (node (node (lf 3154255887) (lf 3309933) (lf 7748461271151486107698) (lf 3154255887)) (node (lf 1071961176664227982) (lf 819740898920677404) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948559) (lf 666609717040283660) (lf 16174948559) (lf 16174948559)) (node (lf 13724936101522781798452) (lf 7248314376) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1237127) (lf 1008913530458210348) (lf 936852083834486844) (lf 1237127)) (node (lf 93696104730989123407757334) (lf 9150512896649229615148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272279) (lf 122606553235492) (lf 15101272279) (lf 15101272279)) (node (lf 68727329366077) (lf 936825695555420172) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939732) (lf 1116999922857476160) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570745373) (lf 1116994970222805044) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095537232) (lf 108858027065412) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3187075) (lf 9002902902068126203924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3490121) (lf 9002983975657512042532) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 8855301925681393827856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291233317385788735498) (lf 8855446074954330406990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 936838887815544840) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187857) (lf 3187075) (lf 9002902918560800620594) (lf 1187857)) (node (lf 7583670289) (lf 8265069172313467502620) (lf 7583670289) (lf 7583670289)) (node (lf 14698602707) (lf 76973062479884) (lf 14698602707) (lf 14698602707)) (node (lf 16712130803) (lf 6051198665889813790732) (lf 16712130803) (lf 16712130803))) (node (node (lf 972878685320429716) (lf 1008913530592428078) (lf 1098992666072973380) (lf 972878685320429716)) (node (lf 66524279136309) (lf 95662343880750) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139091) (lf 122606687453222) (lf 138003542139091) (lf 138003542139091)) (node (lf 1139548161054572732) (lf 7748371182666264117268) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269911) (lf 1117010368419266646) (lf 1269911) (lf 1269911)) (node (lf 1135011022429847708) (lf 138546787188788) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876647) (lf 936857580520210502) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 7969741127546529169444) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10403029131) (lf 3195219) (lf 7674692302657953431590) (lf 10403029131)) (node (lf 33538124898341) (lf 8265105194513416765456) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028331806795) (lf 122605478772744) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194287) (lf 909820588183601160) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 783715955024183312) (lf 945857082321043512) (lf 5570207763)) (node (lf 1089973376620322978) (lf 94562832252972) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16443449493) (lf 1004413777510744084) (lf 16443449493) (lf 16443449493)) (node (lf 13872528070710259286072) (lf 7969732107153134878732) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12550627467) (lf 117653516083252) (lf 1098987168515063878) (lf 12550627467)) (node (lf 103916399648939) (lf 7600923345159537033262) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567320846489067610) (lf 97862910771250) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105535) (lf 6789203541226405904404) (lf 2105535) (lf 2105535))) (node (node (lf 1319069) (lf 702640711539064848) (lf 1319069) (lf 1319069)) (node (lf 1153027620231151800) (lf 9150449851752004452406) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 111057922941002) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 801730898189238308) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 7748479277853414228004) (lf 1597573)) (node (lf 94569074278532) (lf 7084333429808762830864) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768226848834) (lf 8043744292016778559552) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892519) (lf 134148204101727) (lf 1892519) (lf 1892519))) (node (node (lf 11610988683) (lf 3375457) (lf 93465736675370) (lf 11610988683)) (node (lf 95119165653132) (lf 8855220867485170778140) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535523123217) (lf 122609505796104) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 103358656905224) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312403) (lf 1135014318951071772) (lf 103361341325372) (lf 10537312403)) (node (lf 33538661720085) (lf 8265006130714777223212) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 891802892548751396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 828739304498331660) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223348365) (lf 107214866546746) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860085) (lf 9150666020136072118318) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353181) (lf 122608163520572) (lf 16980353181) (lf 16980353181)) (node (lf 8657838145) (lf 7305757411287486660628) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 9002902910864219226148) (lf 4630618117)) (node (lf 2617548809) (lf 1116971880478572560) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964745) (lf 1008926169741606984) (lf 48933166964745) (lf 48933166964745)) (node (lf 8255283307) (lf 828743699054886920) (lf 8255283307) (lf 8255283307))) (node (node (lf 5301723143) (lf 3482023) (lf 846774591044419634) (lf 5301723143)) (node (lf 7583686701) (lf 8855274910680699322396) (lf 7583686701) (lf 7583686701)) (node (lf 132505178595473) (lf 1004400582834143244) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980549875) (lf 108858899480584) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642899) (lf 95668450787374) (lf 9002983988851651575868) (lf 14429642899)) (node (lf 101717107859607) (lf 9150548925446248644652) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 860285396503117862) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672121417788) (lf 9002983962463372509196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270359) (lf 119859854393416) (lf 270359) (lf 270359)) (node (lf 139101174472891) (lf 963875879145439284) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471083827036192) (lf 114355585286212) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293443) (lf 9002947938064399990804) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 6789167522324991524902) (lf 13356032135)) (node (lf 102815948431499) (lf 963849490866438160) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772377291) (lf 8855419057754612645974) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314407980) (lf 1098968476816801800) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5435957257) (lf 3416479) (lf 972875383295377458) (lf 5435957257)) (node (lf 7583834129) (lf 783720896652492844) (lf 7583834129) (lf 7583834129)) (node (lf 14698569875) (lf 860278798225293332) (lf 14698569875) (lf 14698569875)) (node (lf 16577880279) (lf 7674512144379207122956) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 1116999921649516590) (lf 120953527566404) (lf 1269787)) (node (lf 4362543157) (lf 1080959575597154350) (lf 4362543157) (lf 4362543157)) (node (lf 120410684874907) (lf 1004403883382341674) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 6567788569145960087572) (lf 1056879) (lf 1056879))) (node (node (lf 1237135) (lf 1117012567442522202) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 1008923970718318644) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1004421477447696454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227925) (lf 6567806592340562624548) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11476885643) (lf 3359063) (lf 91266713419814) (lf 11476885643)) (node (lf 4094009381) (lf 9150593946049359642640) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929465358) (lf 105014500835336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 846774590507466760) (lf 16040911023) (lf 16040911023))) (node (node (lf 82814444134824463330082835) (lf 864780748316999696) (lf 7453376419664914595896) (lf 82814444134824463330082835)) (node (lf 33538930286643) (lf 1080958476085526572) (lf 33538930286643) (lf 33538930286643)) (node (lf 134154915823764) (lf 972858889748545556) (lf 134154915823764) (lf 134154915823764)) (node (lf 16712130745) (lf 6789149493632830849036) (lf 16712130745) (lf 16712130745))) (node (node (lf 1286173) (lf 123158389325876) (lf 990910672525819992) (lf 1286173)) (node (lf 138001394393259) (lf 8855301942174068244526) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305051) (lf 1004418177570586674) (lf 15101305051) (lf 15101305051)) (node (lf 2056383) (lf 7674647256766074994708) (lf 2056383) (lf 2056383))) (node (node (lf 1319057) (lf 6420241635954756255760) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 8265006138411358617658) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 972891875097378896) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 7748434241857140441124) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 9002857874867945439268) (lf 1204363)) (node (lf 1368103) (lf 8043564121643404345360) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 9298167925027583557696) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 801717702841434120) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537279629) (lf 3490145) (lf 9002947950159027896362) (lf 10537279629)) (node (lf 3154468903) (lf 864776894657495068) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 122610042732552) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315699) (lf 945859281344233480) (lf 16846315699) (lf 16846315699))) (node (node (lf 1286293) (lf 819749701120606252) (lf 7748524327043827548220) (lf 1286293)) (node (lf 93089501971846011145191444) (lf 927836086473392172) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 1004417077119418404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 7748479264659274694668) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682637) (lf 1135009371618508858) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977629) (lf 963870381587218484) (lf 35738221977629) (lf 35738221977629)) (node (lf 778331) (lf 1004413780195098684) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 9002857866071852417044) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 9002920925262728740900) (lf 10000375941)) (node (lf 466981) (lf 7084387473004291375120) (lf 466981) (lf 466981)) (node (lf 48933703852041) (lf 1135030259721961544) (lf 48933703852041) (lf 48933703852041)) (node (lf 8255266891) (lf 1098959680723648520) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745239183) (lf 3252619) (lf 9002857882564526833714) (lf 11745239183)) (node (lf 4362461201) (lf 8855301932278463594524) (lf 4362461201) (lf 4362461201)) (node (lf 132506252353681) (lf 122604942295052) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980549861) (lf 972891874627551240) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416376981) (lf 878307492130979886) (lf 936857579513495620) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 8855446056262632734764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040025) (lf 91265841004582) (lf 2040025) (lf 2040025)) (node (lf 139105067049149) (lf 6272631656766815633428) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778267) (lf 138551552344136) (lf 778267) (lf 778267)) (node (lf 106115557073053) (lf 1116998268757737524) (lf 106115557073053) (lf 106115557073053)) (node (lf 9445746397716005191888) (lf 118753631862852) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260681) (lf 990873289130475540) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4899086345) (lf 3490127) (lf 6936777503711955402790) (lf 4899086345)) (node (lf 8633859947400709554314) (lf 1134986279256653840) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832722061) (lf 9150593986731289870426) (lf 14832722061) (lf 14832722061)) (node (lf 7584211023) (lf 91264028819464) (lf 7584211023) (lf 7584211023))) (node (node (lf 87970662170764) (lf 3359103) (lf 846777889579302968) (lf 87970662170764)) (node (lf 92484965266054652776169490) (lf 7600842279266732589100) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14832836819) (lf 1004400583371014164) (lf 14832836819) (lf 14832836819)) (node (lf 16577650871) (lf 6272631652368769122316) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 105557411659811) (lf 7969930297422576746566) (lf 6107144219)) (node (lf 12953526455) (lf 8264961095818015064110) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 1004411579963850794) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007679) (lf 9002758786880050085908) (lf 1007679) (lf 1007679))) (node (node (lf 1826959) (lf 1135030264486920288) (lf 1826959) (lf 1826959)) (node (lf 1564855) (lf 1117012562409111604) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 122608834936902) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 7453250307880231714852) (lf 3375389) (lf 3375389)))) (node (node (node (lf 15944059559947) (lf 3178841) (lf 972868786225610790) (lf 15944059559947)) (node (lf 7315365933) (lf 6420241642551826022428) (lf 7315365933) (lf 7315365933)) (node (lf 114912858300559) (lf 122607492284424) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194641) (lf 972875381952888840) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161191059) (lf 1008913528579162128) (lf 7748542339243313807416) (lf 14161191059)) (node (lf 33538661834789) (lf 819749695013699628) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106587207) (lf 81371108990996) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641107641) (lf 7748398199865981878284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237020685) (lf 136352529055796) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260044443) (lf 1008901980485648430) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853149) (lf 1099000916571226162) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 9002812830075578630164) (lf 1958111) (lf 1958111))) (node (node (lf 15100813457) (lf 7084324422609508073488) (lf 15100813457) (lf 15100813457)) (node (lf 680003) (lf 1116994970222919738) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1098992666073096272) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 9002812838871671652388) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p30687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaec5ac487d914221f240bc8c7102d4b4696286aca59f07dc07352cd82ce06aa965c17d1c554b26114822b001e176410d52c78d5a1034962c83f11794b0e0769298a5830b5415d8be723822d6295fc1f307e54af60fc83f2854f1e0c15381e0a577015c310842aa573031c0618026881b0fe420652b78bce007411652b587be1b540988342a56716743cb85b2a5630b1c1648a4ea55f0f8405f91c0a55b07941c7815d030d4aae0f388a3030e1f9e41a87e6a55307dc0a552a78e320e0a2dbc59d0b6d4a9630b862ca54719ac33485f4a5430f7c098833ea53f226c462c8c711894a7630b8628a5371da43b88748a5330fe401d8111249a103294bc40509ed4a560b2809303554a4e3cd874aa5231e6c85892850be94a3e201864b0be94a362f3801d045d0e161ee8384a51707140e7814aa51307340ed814aa50f1dac3a652858c3e186c3c1528384a20e0a170c20705c14a060f7814aa4ff1c641c250b18f3642c293ec1f702a549ee0988344a4f3100430a8426a4ef082c30b822a870f0f741c3527587ba1c641c352738c9601ec13052718f0e1a9c39a526f83e2027407242af87c20aba10ec2090c120872936c2ab24d719dc33985f48a5b13fc2965269840a019c12751e384ea478a1fac7ab07e911f622c847d08d1499e8d087c2a4cb035406b8e20a4c71e2439a52618266146a92fc03724ad49760e281cf0299496e102806b049d493e1048291249d496634a84f4a4af17ec20751e38bf618ec1fc820500ce00dc8f1483f912a20fa92ac1c5039e054a929c6090d81473e0778039063a475c8e78110a4a322543ed42178082085a927c0410439493642087dd90521f728c5c6212315492e3cf874ca4931eac10083f2a48f02fc07252458786490e3cf83f2a4831e341f3523f83fa0fca205c3f90bf6102a91ec607205148ee33f9022a4731a34076811105c248de07487d4a46b485c3cc8782a42707fc90945c78f56171a919c6f70e061e0a402c06b049903a6467880481c703a40e480e2a4630824021821aa45f0af41698a168b8f169410085c681c307dc06080e09f973f2c30085fd22b13f2e81485f920550556120823b1f9505460a881c702a948b608484dc865b0f5c196522b8062102c3d9c0610f6620e2914c607232d489e018840aa44b100402880cb0855488e198918aa443181c90fc28d243b01048cb480191c2200290dc8992433235c3f052178e2a1c4c2fa521583fa484e05f80e6845b082c116518b8416462a908c3db0f4a0d841fa520f87b60fd2906c6050dfa18a2905c15f0a95122e2d580cb0915482605f80e2a40f20c444fc8a1113d481601f80f9004d479e388816106d5442e1ee8721216319a43c14f8d8b4e0f74391878291571a8408482f08ffb02fc0dac1fd01bd06ce0d981c503691eee18480ed02251ee6307804d08351ece46887ba8f5f19bc343424b8bba17842fb86070c0a401c88490f12216080c01e87b9240e43948f382151f1a0c1c90290b1106e20ec17987af0f660da41b787fd1156423c31d824b057a19528f3c60723cd481e101828586320a1410a47b98ff21ee441f9205a1e2181c1fc9007007a17dc20752038e321e0a900c79b0e9147fe32b87f5a3d61fd28fec72d0cb147ee4218836a3f31cb435751f7840600d41438214a3eb18e432a4f8d840608548eb83071f1a03f485851f38c7609d432a47d98e5e195a3dac83d0f6a1f64086418d815606340cb81e0a3e30dd40f051ef881619648f6c83b23d722fc45551e98e5e1aba8efd1df0ff9479e803827b221147963da88bb0d5d478e12787fd0f5e20dc20751e18dbe04f41a1485190a2477e4678836a3bb034474751db8bfe00ec20751d981de044a8ebc601063a08528eac6df027a146a8e9c1e7038616cc3f488e1112d47461ff868b01de132a8e7c7f7239b22cc3ec51cb90a2233c3e151c98de61be43c151c782fe02328e2c4af238719b434351c18cde0aba8dfc6ef1026238446051bd8e2e157a8ddc607043146e68dc827b04f238aa8dcce1d050239528dbc071015546d62d285c6a367189c8d8c6f50e021e0a32dc617066e014c11746578cb6172c32b51af828604fc0f051ad8c7219628d5c5f50cf61a4c3c140f981f603e40f0448b8cf2122a8d4c3e105591d462d58679091d1d3e3a787670ea1469e2a08152a303083c8c051a58b56122a8ced19d0ff9468e467885090871ebc4214fdf8c7618e47ef51a1919e1ff2439c13303c121163da88728f631ec4422485790ae1ffa8cfc851233b233c453519b8c0a40aa154c3e10551215e3dc8856a333181c7735197841208728cac89d0f9f22dc3e75193826e04ec0135191827204d4013518f825e04b401343f387b60fca8c6c71702d2157a8c5c057045d46261da81f307e5461e07e82f097df0d5c1ad834d17dd3c0613d827904ce3c028c2d04d05023bba8c1d05505023bca8c0c0fd0d2e0bc217bd18105ee42b4181910485ef0c3c17b90d2a30342e487182fd226124068c191811202407c17c90bea307460c18782f706163ffa4a9c76f0ece059c1c2490185fa0c4c7f648f191e226b447c82c3127d23c64788953057e24028c0d1812307460c18183191fd5460e80682ff2169460680090a7060e43a2478c2c105ae23c28bfc04f00a60782204c3f9081145f60168033007238728bdc1ed07cd) (ReplayFast.packedGroup 6 0x4bfc0f38beb0f1616741af8ba307ae0fa45e6838b25f628dc02d85210b661ff406f889716b2030440e82b117aa2be433383b3175e057438691ef06d60c9c3f6405ba5fe079c3c5835f17460fa41a4838b00b62e8c4bd87fd01be038c5ac92c9015a0304248822117aa16d47328e5f0cce225c217885b08f1056655592fd17c6079c5f5878b06be0fa41a481590a4216cc02e8af9058e0ac41648a3716b22f9c25e921482b32fac3c58ba3179a0e2c02d81590d9125e624f849317ce470c5ea46c99ca2393c194c4391c95056e30a862c82b3079c5f5878b092216d402e8af9058e0b2451b84bd17cd017644c9219112e20741c583b3175e0574386836d0312091c03e829680b7079c11d805b00ba05642d9843f0b6905661eb897d12f2226c44c881724322f640a6810b030e06ec0ae815902b60ca4197800d0d92201c17152ff8522085a97ec3e925ea14f48da52fb85760b541638b5917ce2be4337828b0556181c95252f9908a20f297bc70b0a914bd625d84b925bd4bce05887b6a5e3075c0a952ef8b664bb639b92eb917622621fac3db07e94b7e5f392c785aa28da95dc58f0b894ac602192918c0e086a941c7b7112d49ee0fc920ea4db070c3f852578bfe4b1a920c095004d48e63858894a45f1e2c2b685b2a45719bc155522785620b241638b5917ce4abc51b4825904a228a905c1090d420bca8fec66f051e0aaa8fcc7350bf21cda8f7c1e725bd475e1059290854f0f84153418d807e063223ec40308f9474e2ce91d2a39f0fe48f742ad84160ab28e3c3df24f545ee1f0926ca163081c91c48e987f248aa473c02d0221239601991c691c717e48fc48e18bf247f246fc2c52561235e38a90b091ab0f8494148d185aa48ba467c3d32481231e10191ce917f0fe492b48b787f2489a402c641100922863d48686912b167c90547bb8072475a227c03b0f750b7e10382de849f0814127424d840a09321fec3fd089d16d62ce85b4882f0fec20b441b87f6106a197c3d7065d112e1fe844a86570f5c195432987ae0ca2150c3d905410856101821485cb081c17242e3840e0b8a444c3d322f50f9e1e983e6906b00ec204440787f2101a207c3f9081d13261ff84c888330fec20c441d87f61072262c3ff098913361ff84cc898f0ffc26345478b3e151a2a5c59f0a9511de2d184768fd320d43f44833906a20ca412c8351049206e41a881a902320d440841c39142070a3f2c8a10fc9217e450885e909f228444447d191421f42414c8a1109d200e41488028ff720a43fd47cd90521f323e0c8290f8120264148808801b22540064869912a21a23e5c8950f9522d645b88b490bb22dc42e484d916e2132407c8c7101d21e646388789097231c42540f791ae03da45dc8d711a9221e46b8886903f235c40f480d91ae20323f6c8e10fd91ede47087b6910b2384442487791c221da42dc8e110b52076470881c9027238440948b3916622ea448c8b31121220e4598882911f22fc4474867917e219a429c8bf10a5209e45f88268f8f22fc3e3488191a22202432c8d110c9175e46785d68f5b233c3d6486d919e21b23b2c8e90ec9229647187648fe3239c3b247ef91ca1d923f6c8df0ec9175e45285d683871fbc0e147e98fe2070a3e9c7ed03851ede3f481c281ef1f4c07b400d8f6e00323d6c7ad00191f860f3859d0b6a226446b87e102ba061c46a870d0e6a225c470881d06120daa959c45908f611a2142c2030bf20a121b5c3d506d50db61ea836c8a93167c2a4450f8b42143a23cc5a308f111261fe8448889b0ff4226444787fa111a265c3ff099516ce2ce85b28b5f16742d745b18b3a16c2953c1ed25654a3e1ee92a6a37b169c8de43f584020fd2943c773250d49862d49260a4ff0834947525b87ba49fa911c6212445085e1048216a48f190492d522d83fa491a8fbc6a12459476e1fc91daa3cf17f48fb51c187aa479a8ddc20923751ee61fd87b8a31b0f848e045858b0a46328cdc60723350aae1f082aa8437082410d421984120862247c5ab091d096e106825a84bf083412f425d841a09722adc5a70ab511662018458a30f083c8c344898b561222243c5ab090d12362d5848c86830f7c1a0434587be0d121a3c3df068d0e261ee838887070f741c1438187ba0e02117c20b045d08ae105822a8463082c1184261841a0982176c20f05d90bc610782f089bb101426e4229841608a2214c4010851147e2d4851e8a3b16a428e451b8b52146a19fc3df067d0d0e1ef8342a3130f748c442f5841e0bd2177c20f05dd0bce10782f284c70834131442b880210aa213c401084d108e2008422884b100421245178b52145a28cc5a90a310fbe1ed83ee87e30f6c1f843ed87b60fb22e1c5a50b85158e2d385628abf169c2af455d8b4e15722b0c5a70ac117062d285c08b7f16942df45c58b4a171295ac40125754a361b192b4a4e7083493945f38be64a32974c609246149160f99244a3ab16a48ea48ab841e22aa8f0c3df23c1196e105865aa5cf181436052e581da0b8491b8112a5c7039c970c04f04594b7e2ce85b31132235c3f083d502ba474c0c480ad00fa037a96ecb59017e07825ecc125026204cc5ec8ba2855b08a4117861b05592f665ec86cd065d1fae3f581c2a5b700ec20652d981de4a623edc8950fb6044296bc6050c524b562f286c0a5a7)) (q (ReplayFast.packedGroup 6 0x47be427815f0e16070c281854896b34cb4555cb5915564b1c8f78bbea58f4b1c02d935f26e24b745f34beb8262053a555d2c700b62aac9218bbf26e24bea555caab17d5095e12b936295572aac5ac805b26e22be41d79373225e09ec10b9014a6e73c74140912ea6e34b1c5ac936f8142038a9b6c88711314dae0c487e510614bf6999840ca58f4b1c97e8bbea6d31e6c3d752c7a58e016c5f393678f524af25e6c77312fd2d665e684bd16b14d96111936385ce009a9b0c6070c594d7e3d4923ea68705749a1532382c605940134b5997ce4c8c5e682c916b22be29a1c39b26852d6605082bd0ffa2d62921c1fd24854b7e3b487710e9922c63e688b0979b28dc5e6805b25be4d6c1688bbea6bb1b5c3c1469b8d361e0a9adc1f326b31ea41f953578086465a9aad2b308cd4d4e3b582aea6a320c444f85b6a69f1924131527584a225fc0e89274a69b05741c7818897bf078c96085d78736175a5e6ca37179a12e49a64bcd97c62aac51b81e300b64b7c5e687cf113a4b045f5879b17be16d43cb934b177d4b062b6878b0b692f362578bd501622f3402f805b01b20b44163807d177e2be41ed87a907e60a6c0e48607254a4b029a6c2d517cd4d2e3cf92bca6934af49a3c2510ece1dac1c381d112fd2f7e02d85650ad21d3438b8bdea68b05749a1c70d06d921ce2d48872a5771e9c95d5341917620b299fc84d11394cf608e8117004d4cee3cd91c4a67305a498d5337814a048c0d6458d8f3a1634980533585520abc3398260a6671fec420533183ae052a995c4b90f5d4c960fd85c2a60b0954326408f8142023a97ad19106894b4e05c8478a3f31c8c2b146cb8a46199620986cd0256143a2ebc70d02ba0f542b6878b03ce167444b8899103a486445d836d06d6061c0c487370e6a47e4033863b0d1a03b432a88a7234203a42eb824d05c21b2c33287eca4df07dc06f522d82620d0a5d7c7a70b0e4c02175c71d02d60bac1c4497f84a246a24bec8ab0abd25ee24b8bcc8e23116423243c38fce2372047c49101ca03045e6849517a9016e5d7805b011e2aac1e1922d177d023e02d8baf0f364b4c5f1897f12f6023c2b2856917be1c5c4be930925461a1c25e9304811f2ebc02d879b25a6023c3888a3692fb159435b874880b725f402d8bbf175e48b616891ef097a28da8f7c2c505720b4457c8b59146e02fc937497d80b625f25ecc1c903ae053202ec1f701c9016e97a805b077e2be48f7809f15f248b45ec405ba6564b4c5f18beb0f162aac0f3856d0b6a4bd45d787a900b6084402e932515f14cb62508bcca6572ebc3d492d317c647145ea849317994bb697685b4a5eb12445d787a900b608449698be317d61e2c9958a3703d60b1c57c83bf155615b497a532b897a2eba969cbaf0f4e4b4c25c932aa5a72ebc3d3932d25764b4c4be532f8c2e08b2969d2d3265b12e45d7532b8b1a4ca60fd85c4a64f16342e252bb83ea4aea969cbaf0f4e080496953178c2a121a969c05b04222ebc9928af9262e1ebc9698a36a64b0ac43d78b58a62f0ecc98b80a111421ebc05d82970cd2098a5d7cbe726462ebc5f383bf25bb0b2457c4baf97ce4c8c9928be31556079c96e876b0f0a2f9c3cf8beb0ada2f3424f85b5175e193c15e8af916b2017414591a9017e4b1a992d2dd17ce1eac991c2d3177d4c860af856b262b1c2c2a54baf8716226445d87370e1a2ebc16483b315f14b765f392dd26294c7e5f1931d893e2f3298acbe700b6084498a8beaa63707bc08f81aca6234c4423b531982e61c8c2b053178142039298ac78905aa0b2416982bd146e2be45df8b5903fa02fc05083bf01ca2aac24884bb17c615b40f392f580ba16d202dc05b25ea0f0c1e292fb177d4c4e05f91a8a5eb016c97a9304a623111423353098d7e1d2297ac05b25ea159496e8be7097a4c2297ac05b25ea4c12987d21b03114bd602d8aab25ea1c465f192dd17ce2f3425e91c526122f542498710a61b02fc364530b82620d9a913d2070b691c4696e8be703ee1c4457c82c5244e0ac45df8b59076e483c05f866f06be46a430b92a5045e176c00c82608e234b745f38be303ce0e2c1e083bb177e2ebc3cb82b902ba16d45ac8897017e19bc40e91a9048e0db4388857d17bd4c2696e8be70d0e1dcc3358749260f181431652f580b64bd4982c08f146d4c0e38b8560a5eb07ec97a858d00b5023e16882c7011d4c060ff92f58976171296ec2d30592023e5df83c115f1016e047856500b62fac96e8be30ace2f7c0b481ef023e06b404f80a9146e0b1c57c52dd811e159402d81f525ea1712047c08f177e4b7497ec2d1146d4b760478bbf00b64b7497dc2c515f14b760f7809d05722d64964c0bf01bd48562098440811f016c1df8af9011e47be1638a36811f016c1df91ef077e2be41ed81ef12fe25ec0c980990352023c8c782171a520ac496e51ef95f21ff45ecc2b116b12e8e0d480e280b7016c4becbbf07a225f41e5405b80b649ea4bec2d305a20ae45f38a3716b225e605f82510d9319bc8d443278cf246a202dcaab17d6016c5df83270aca15b45f181fb02b10c9e1c581e506922fac3c683e71062227c5e6832717c616d42488978864f0b4415c8327146e484c5ac432785a60b445f384bf146d016e5558beb07d2016c2b2856d17c6056629e85c280b72aac97e8be302b2) (ReplayFast.packedGroup 6 0x30ac9a08734a81b03fc26e53bf8d1a03b42068837108220f407487dd281947de20291f68b231e742c893bea8731c8c0b98386a86f18e4a00c5fb28014aee25c92baa86b07e41b2920ea4071e6c901523781da1a341848111246e0b8aa19c62b0c5a19b491954318e0a18b2a17c617283950b614387ba9c6b38d418383091c5d38d671a831d1c8950ae0899429a39a1f22a13c31905060852a12c7170ab5508e1e2829aa8430344a0fc069010d49460a4814103c147a61b782f2a3b301a431c844a917b0c6c8f4817d117a49448ec52698c7609d4934541d866208baa0dc7190e95506619882f0a7531b7c9d45417807a0852a0ac03d0c06103aa06c8b305c6113c1cd86aea7fb4ff4a06541381d21fcaa08c29f10094fd69fa8214a81f18ec32c48cd90662332a06c249047631c2a05c309281317fc01d94091082103aa04c0ed280f1f7408847db81da00ec3ed5405847209229ffd3ff115e1962a01c63b0ca9500620791ed0ca94ffe41f91daa7fb08cc12451e98d1647a2470c63b11c11fd63fa8654a7f70ad41658b76a7f322bc3e593e8a7ef03bc088424987be09241f09276a7eb35143fc53f383b2072c0a953f1a342093a97ec3dd07be0f8412e92fd04b54fbe07a87aca7db03f417a53eb80e2098a0d4c1a905294fa60338086a7cf192c03d8262a7cb190422553df90fa143a9eec84510914f4e310805704614bf62f180190461354697e82149a9701ac320844c9a8b20fc2074d3d8022098a69cc4b701cd30ee1ee83e1187534de25e80e49a6b1a5c1774bb1871e2ec2682c0670115335e0688086996b07640e5814c98ef10f42064a9d953e2a741c88aac987701c412d48c78c2a10a237fc68f01ea1322124c3dd07be1bfc6828c771a6e0bbc455938318761a5c6a28cd70492354413288c68d5b1ab410a47f791661fda63bc6ff1a0a0f7c1ed93d31a7109261ef83e118ee2d241ee8b9b0dfe341457582491a6a096c0388d4b050e32d269cc3df18ee0f6c5ce83e127b91bfe63b83df07c20f6c37f93e31a6e34f463b8d512562335c69c803b27be1a343edc2e10fb6201a9f1c3dd07be0bbc17685dd27c3004c10d53df98760c2469b46ff8dfe2e749eec2b916914f6e290814c9a730f741ef80eb01da0bb469b4c779a7234141208c768d5b1fdc45986aca7af14fc3834d399a724ac49eb81d903964f66382814ca7af4ac49eac1d90396052a69cd3d507be0f6c02d836706aa34e29eacc3b1a6e4f5468286ff1aa20c249588cd6a7ab30ec69b83df07b64f4e17c83071a72354437e83668dff30ec69b81d903960f7c1ed92e919ae0bec69c83670dfe05329e8c609043530ee1ee83df05de0bb49c185dd0d2e004c66b821b1aa20c746824c2b8742233a5fac3d50e1a1fb252aca5517660e445d44a55872e0e845fa44a598561294614849d14b11296252849914a930ae52d8c2b093630ea26dc5e5084e136a9e7c20d04160aaa26dc4db0a3d1a6e34f869a97ab009c95c8bd4a7731e9c0ff84bf0b894e2e0ff84bf0f4e46d2975c1cf0ac521ee099814c90ef159c385878b03ce4b041d692ea90bb07ac058938b0b6d06c604f81f103611d5e058887b10ee217444b84790eae4ee29e6c1f907d94f2e0b987230abd4f263cc86bb0e0d4df63c5937ca78f1e8c38353c5817602f401353278f3a4c9a9e1c15d0e1a0daa9a4c20126914f0636e8346a77f07d42e153bd8f46161c2e153bb877e0fca9dcc1eb094216da9dbc6cd02560cba9dac2af266a1dac8c45345875e09249a253b3875e0e6c58553b18ada06229d7d01d04823a929d6c60308194eae270851ea40b01c41069204a61f079c0af8569261e16ca771c28104f63b8a78bcf1704f2402a8c2d18504f609e479a53a9827a147a976c70b25d94e9e36286ea8207041c08181e0a74b0f740b381e0a7471d9c34353a1823e05320b1c595266e058c013539f8cf2032c246537182564dc29ced383120130b612f807500e2039253bcb2709262cba534ca6914ee314424b8c3c94d330b4534849314b930b6250849b185918c60b3925a8c5f18bc2ec8630a73711642335399818e088c1575397823204840135395899e146a9c6d38d02da0bb2920c67924814e4e0eb8346a71b22ac9c682eea7231924130538f862a0c241964be797ce061a9c6c69f0abd4e2e23b938990ba22720b1c163023606b29c3c2dd23814e1616e836aa6f704ac9bd538381fa0bb29c0c13d0a394dfe099851ca6fb16cc975d2eb0e694dee2d083d50d9a0b74196881b0ec94de626e84f8a5db1e2c9765377a5720aba9bac405080615729b9c0a9023e06ca920c0cb055d04b62ca81cf025e04b498d933724814dc6366832ca6c7225c2da531f88a24c7a430c7e910c14d263d585c4a65b14cc28e531f8ece1dac2b092fb83a24692963c3c303112f9e3f2882282b3161c0ac4be3807e02aa3f0c56d0fc12f5612991a8977f213c411497d92fa0e225acc4cf23a92be6310805708512aae1d99348864f032c1934a37810e25ee3e68840811f00343ff405b92f628dc02d808f17ce4d7c5df8aab01424bea555c97b146e2aac24880e2811f25ec51b8aab16b22efc1668af9258e2f8c0ff808e96b32aac02d9249263d25ee16a8be7155612444bd8bd50cda2d645f187a70d0d25ee4bd8aaaa63b074407352dd898613da963d31d1555))) (q (q (ReplayFast.packedGroup 6 0x4ece9d994fd83ae037aa6ec0e7018219ea953c0bf259d481e953920711114d463cb935111114af62c48748a33707f49074fc9803e02aa772c5930e912fa65f482c3058227fa5f4cadb05ae27da57bc09f07a10f9605f926e80bb2fa402e83e504fe181c800827f04da3f642ed827d00e2097c15282391f910f963b58be900ba0fbc3b986071dca2c6457b83e50c0a1d2ca6e900c95ef40043b583ef16320d5c57b4ee58ed601741f787731dca18143a5919b257952be2949455a8aa16da8cdc6050cfe1ccc3979053201a411c8cd846108b63bcc81f80370cfe411c2ed85d905aa53eca0f84b104720af43e1867b1faa468415294cf1fd13b963b587730c0a1d2c95e900f0c0a3b9480f405d8c0a0172a22c2d513c94ece2ed85d90f0253c406f94af017e19ea02ec7730ed61d2c30393b300b950f636386ee811b226c3639444811302340018088a76709fc3b593b304fe1dac95e872f233619fc3b5827f257a1cbc823873320a60b54230845b1de650f481f405d8c0e1dcc3b5874b203e017413e826d1fb2176c038825f054a3f2411d8e48a9ef161c260405d8ed601745a292bda9ee0b4c91f8b1c80bb0d243b5872b0e5a53f495e82d10572282c57280bf00ba124425d8b3f111207b491354ff88c2406a02ed00f00ba406c2fb807d08be027c8098a8d0c72079432a83e7115e20c441f87e523b6062aa7ed00f1dcb19fc80a82d50e5a406c230845b1dca404ca1ec037287953ee16a82d313fd53de16a8a0e97d353dc3028be90c0e402ca7d82691fce536c11c8fd2a9f7402c82a830f07ca1dac1f78aeca9f302fc15454d995ae0e845744be98ee61dac3a594f729b20b245f454d98ee61dac3a594f70c0e4ecc169902929ee53647e9823b1ca953663b9876b29b653e41f981c5070e5362a7cce550c5e1c14826843d161d53de303901ca9eb0afc57254f3854a19ea586d4f307420e3458654f396120e5c58e54f1838a074406f54ef82020bc2a76c1f103552fa65f483ab074a0ebc55492bf17792fa65f483a9073a2b5495f8c20a9d719e4a5e54e9890252f2a73c037286d09f6a73827f04fa3bc2a73cee505024072a6dc5db0bb2536aa72c04324514af695e8b18a9c703b4a4a5479866251e4a0e54e185a22c629d9cb4527662bdc1d083ad1632462454654df91821baa9d9cb4516164ecc1c892bf163153763978b44a9b70a94116801904bd53661f992bf27660b540fe89e513fa0e6c50753b3951a4ecc5a254d78bba1764198941d00360bd29dec53b27792f569e78bd4a7471dcc9d15365841e4d9223ec64308f9473e2fd91cea8cf17e4a33549d8076103a45ec5f911794bb62b392ec8eaf125c3ab485d893621729d8c1e7276104b60e3812c8fc30e5c3f050b1861242c2476c2bb11d950b62b4949ca4070f749014203840650b2a6ac037081d46b62fd91aca66f165499b53098b264c22677c60319dd533e13a94cea9a71ea490753c387364f0a960c1e72581497e1fc925e900b081440247bb84061eea444c7971111171625685c48b0b169c2c254d185720ac449148ed856223b200ac015002e4a8a9fac60327e9533e033863b049931de2ff8c76a7031b7c9c054cd8c0a1bec95254cb8c22184c3c153bb83e64eea533c57f14cd5326363832ca98f01c403691a8a98b16d49c4847894cf133ca6244a594ce1292a62c1690abd4e860f793a0a9870c4418a8e56a983116423151438bce177c3134eb59d6a10ec21a91429d6b3ad42168eac989f073c0e381ac89b7006c09b84da94cf299ca6084970946313aa60ca6714ca125453a54bf8c861162533c4a1093e124c53354bd8c32109aa5dc7810ef216a409d851d297301440f04c15982a125c60454b7a96e0c1418e90d2a96f3edc1838f76a96b52d418383051f5d52d67ba831d219d52ce8a38307218145fe942917f045d52c634d82f2a95f16ac06081e0a95b223c43854ab871a0e3c55354a985ba0c8aa53c3c12485529633885f48b8b15dc228931f0b8a07140e485610ee64692a51c2010f56170a9fac03d27e952860388260a93f1dac3b98748a86b1e94a1a549d82be5262a4dc1e7030d52660f38188a69b07949a654979be6512c6b454958d1a0b82a49c5a50b4e30dc563856d1871524618e83091a11523e27f86fea91b03bc0768d768ebf15243af87b6a9171a5426e54898d2e1b02a43c28b235152163c8930ea9070024086548180021032a3fc5dd04354f6e0ed81cd27b551762d485ab28b951f60ed81cd029951ee0d18be2a8f3006c17854778d760f42a3ac039022151ce2d485ab191e4ad463d5411840a09a4a08547180e2097a677c03d08193376677944b19b951be1788388a8db09aca35c0d527d151a63f38764a8cf1cb4355546587f223848f6925ea8c7103c4bd808aa8c320f4441852ca8bf051c686545d9a0e4ad468c486190c211daa06c5a90b4e5032a2dc69728b303f417954178c06505aa2bc5d30899515694f86ee8fa721e43e9545390a222faa28c2912885513e31c8543088d47968f2883c91c309d4470544d8bd61372a03d4071081512e2d385ab289301ec3258458a88f1a5c17945098a161424239c47508e649b205bc019015502d605a80b70f59511646286eea887182490e54418b52169c8fb543f8a56220441c543d917e25eca0f543b83da1e5c38585670742) (ReplayFast.packedGroup 6 0x45342189160a37f07ac29485b7232b465406c5099a37e4eda04cd095213210c4738405daa5a0264980805ca6230d948cd432f90260cba980c1fd276545a635286f08373227c42f85af0b6e15940dc9310919f0414a9e43e583ca0e9c467405d81320174119955b013254b48b48b1905720f945725213910e20b28b4c3e52a11438e099932c9c6b165498d4b0b83fe12ec072409980ba026413d8267046609045854b3f96763b1c75b842f1d5d2cee59d9145086e454a59dc431087a45a2596c43d222d2c2e73994db1cd111de1088e351c7e0c147414099aa5a02643b5952b233506f6aa185608133017411f952d037a026458c809f151a11dc2c68b4488ef079403e876b0f1a0e9c1f388310fca4c042b285770312057c59d4099837a54b42c6952d00ba08fc04c81bd05a6542433c8b112a522c7404f8a8507a212ec23b90e2837b0174a9687730ed606f459f930916320ae45728679165a0904119823f168a2c2c1c588891062227c04f934c837b0b4c58b81bd20de2bda0dec2d32a1219e458884990466544458e809f037a2a1204cd52d013212ec90940998ee61dac9848098a0df1dcc3b59308813301741208233047e54b48378b19167e2d1415c81ed0f2e2b9433c8b2d16160e2c1f38831113e02649a6ca8d2582124c5924b0b8f2e07b45a2807d0ee6027c54683a70ada0f9c41887e5269a4ec45858157070e536c72e506f84660b4c58b8b1d013e2a141e895090cf22c4424c81bd837a11de1d6953a837b4b0444c9219112e216c03e87730cba4ec4a1681bd02ae057458a8477161250e422294db0ac211848375529892a54a2a88c7730ed61afc3a554fb8eb61ba2a34c59d28d24ec204cc0bf0bbe17643c0877f03e2064c04c94fb2a220782aadc27b1e0209e4a6d8efaaa971a9c960929f0dd154b693d9515a86a18baa83c27b04f23c82a80c31d27e953ee3b9877f0ed61de4a6e82a68657232c46087e510260cac1978305036e541aa75c53d2a29062e2b692c12436062aa70c8c10dd151161649444a4f7237ca7d94e114151f863c587e0a477109c06382a88903554402b94ea80bb120491d876b00ba49eca8088dea44b1594234405d89021dac93d805c9fb7489416682cf056e285a778c053045d017691d88df170202fc02e85df0f021dfcaaa860703ee039c77885d929b654b4aa58fdb0862556a720c24504723902778d51d03c2026ca884edf9dbe3bc2aafc3091e7d557681b8f4906123fc27edcfdb2051556e7ee826d20694fee9fd82cd059e2912a9cc06f2a7155669058346aa9f553c814555782ca05bc1e7554f85023b9aaa0c281206954d61649540aa6341141408eea9fb709b47ed448180ba48ec30384812a9d47c62698026a33316043a44329a33247c421f8328a3e3408c21e8e4ea3333944820843b204d2e0616495348903176c2ec862f0e0a555c8cc867b090240cc16482b11701466631787052aae46641b29554a3331764a989033050254b48f880dd2331555e2ed85d901c64a9c33d94710182552caa38fe501ce10fc0fe955585920b14605555382e60e22aa8c0570459537602994dcaa9f017491d8607058e0b24aa685d911be553caa04fcf9ca208ec7e7554f87d2553c52d5199a372461421e9198aa9f18bc8198361231647c27f2d04d04da3f92aa6c7050c5d3bc67f3826b1de1543e061950eaa973954721c26d1c853b7e140826d1dbd552671a8e56aa8f41141368fe0aa8b55141f3502f9c9e40bc8115545919a1bbaa8ec1d12a3a0aa2aa1c17302d20f3aaa0c2c70562288a28ac0550a2a10a2408c8110ec954f61b882f2a9770b1c52d53fb94b60b2c6055225a7f6293c1598a22a3e352ec8f89224aa6b0b141588b76aa6715ec26784f2a44b19e43c0877f0856489400c9532a57b1dcc3b592bca97719e4a5d51f18cf21e043bf8515297a006406391f0a47748eca9e55038f0e1a9c37554f98cb6078291dd52b247502de00780b6a47748ec58c860700ba176416882b914162b9433c94f90e0a2c94819953524f2088c8c554f996320ae457282d1141602fc2ef87810efe0d9ca8181f7026207840c9806f078e53e40b582230136009aa9fd04705fa3fd2a8cd519160a0d2c58d523ba47654f6302876b0ef24f5c317553b85a62bb2a9cc193015548eea95923aaa6f47b445f553380aa47c699a91f1055154ae1b2862ea97752f42118019018e52ec99a8375055153e6a9594f8a9bb0cdc117523b80ba181ca7d862f0e0a54a4a8485d92a6219fc91d94dd2a6a40ce81995331c9610bc7265533886e54caa9ad4f9017e19e4211927900324cd41ba81f729755376a8486792a521de432d952d0a3a40cca6e8e4d2a6710f4810523b9c9e48ec21e9040aa6348f472a843d209954be01891cea6a307b49a8552d8902015c213552b86ea4cd2a94c2d3161d549e16a8a00aa4b14dc9bf55239cae10c481b50339ca2409c2189032a05f10c4817552180ae49e2a6ec2d316222c3c2098b12a67f4cfc2db521383fe176c2ec921329b9547e0168e4a909b2134464551d86ea01dc99a551b86ea0982a8cc34f06b22bf2a8bc7810efe0bc4177837102020782a8ac5872945544e0f394aeaa23075c8c7950f80e20aa2a86c4130a1d542e1db82f2aa130b4c15e8adaaa0f06ec0c2550583da14a49a8550396320b44505950183ee)) (q (ReplayFast.packedGroup 6 0x2b6c58885af20de2c722d7c5290f221dcc32e86a70de2232c44f885f258216bc9698a850ace104c58a8a67162520462ed84bd13ee30b4abb480d819a0782405c6a70f22560a195c1e713d90c8616e86c706420cac40581bb14ed0cae190880b101a2074461836b0ea61ba20dcc76b037206f63b99308837306e402e866f286a25f40de832b05622ebc5c941bd92fa06e43b581f9241e0d7c1a4805d0cda19bc15881bd2a762d445a48b5b16aa2d3c36387872716148429b943d15122d4a0dec05d0cde25f40dc82c705621dac0fc920f06be19b42ee85db037a20445d78b949023176c2ee805d0cde19b40fc876b241e0d7c4be81b9058e0ac410981bd07e60e2c1a4865d15b2462454c86a70f0e558c5b38b8716be0c841ea870d0b461b1c4084ad98d4e176c2ee805d0cde19b40fc876b241e0d7c4be81b9058e0ac410981bd07e60e2c1a483cf15b24ee49c584bf0aca148427580e3042e55ca56cc6a70f0e1dac0fc83f30716483c1af83490ee619745c38b5f0b460f5c36386e91182230c3f6880d0e160c845c782db2a860e24a38825f00ea037a0dec76b07e6483c1a487730cba545c5108a271426286c3c386a707ae1b1c2d186e911822fd43f68a150e16287caa1838904be01ec2ba81bc95334ee425f8ba29513232c209812b27bd25f60dc81f9286a0174336866f12fa016c19582b104262e245c1849313ef176c25e8c2d0c0e551a4bec59d03721dac0fc920f06be0d2402e866d0cde19743c882b112fa2d3c5a88b4916b614a424986c7287a52bc46081e717ea2a4c8c48b4a92fb06e415887910b5a1dac0fc920f06be0d2402e866d0cde27dc8c4897d170a2e2c5b18b6b0a521b1ca1e82dd295e23040db8a77902653224bec76b13ee46240dc82b1058e07e4907835f06920174337865d0d4e25f43c8859d1432284c50a85290d8e537a4fbc1b905621e442d6876b03f2483c1af834900ba19b433789f7170a2e2c5b19565153127de0dc82b1058e1dac0fc920f06be0d2402e866d0cde27dc4bec6a703720ac43b581f907e60e2c907835f069250d402e866d0cde176c25e8c2d2aea181430385292ae615944be49f78f2228645098a1b2b02279a195c2c7056228920dcd06f037201743379435065654445d78b40865706e419594eb15e90cae02e866f03f21dac90785d906be08ac0dc83f307160d2433685db0cba53ac5a18ae316562c0ca6d87870b4654a43638221097a30b4374897d11821814303859517ea27dc1958a8a93ef2c0ca6d9529044212f483e41b98ed61dcc98481b88eb714cc9ca41b98b5a017433785d90ed607e4907835f04560fcc1c58349286a19b42ed865d03721d6c2488b3115e254b43c586050c0e280c616897d2afe0f3c544836913ee088453b832baad21b1c374905d20f2420c7ea91e3065527de57f849316011d6e32e805d0cde19b4a1a876b03f2483c1a4835f0372176411583f30716176c3ad84bd185a25f4abf86050aca15ec1e7909f06d227dc5938b47160a2cbc5478b3d0f16088405c81e725da41d482c94c5085e478c98749f78f2227dc3538aef1502559457549f78f22428c583956515211d6e32e805d0cde19b4a1a876b03f2483c1a4835f0372176411583f30bba5444a9395172a121e444fb875b2a1e46242ca82bb13f627f411082dd20c127dea8487730ed619742b685672a1e462415d89fb140e27f4533870d26f628120dcc5ad15be2b9c56c8ad715d22b743c886c72af614a4a1e94af2a96232c0f58a7f0372027c4fb475b80ba19bc3b581f9241e549ca1a95110f220fcc1c583492582226445d92710eb6552aac2c6c72a271e44a8955838dd616ba544ca8909262a1aac0c4930d8e552aabfc09f0b06039423280bb08b125f63b9846308d201cc04f94bf079e550c4be4a039406124c50046eb9136226446288bb0dd61d6c938521ba43616c2abec07504bd2cc685182b11686124c59850a385622ca284ec27b21393f968518fe4aaf72b7c2498ae297172e2c5c28493172955ceab9873887871c2c0af87350786061aab9c27b2ae5427684e826720891ce63c387390de155e615882c516e955de133827b213955d62ed8b8304261a9c302860720aa55ce8c1826d28e23fa2ab8c2c505622de2ab7c2c505622db2851c26704f6428aab6cb1b05722b9aab5cae305722c5aab4c7270d4e2bc4a6d5567961e0ae456e556583ce1b1ca574af195e2124c5774f0184ce39ca76fcf011dbd4ec69d886ea8e734ec439c54df97ea537aab1cb5f05ba2d9aab0c7910b6d545e17895172abb007c00d80ccaab754f4aa4d549058a0ac450b554993fe0ae44fb553d858e0b4415d8adaa64f04f41a3420189720804993553b858e0ac4508552d8576126c56f509fa13e0a7c83e552994120aec571552793f20aec56b5511941a0aec573550f93ca0aec53f5509941e0aec57454b7aa1e4cd2955d2ab0b695266a5b90471e9a0c247fa521ba436526223bc4772a9153d61649526a9b72bd43538b42a96b15dc2df5439838a157a9dbc56d074e481a9d9c5870b7d489e3cb922711114ec645d88c29fb752d4aae4be98a7a16242e14b19838211e2505cfdb17d2282ca7a8b1895cb2e04a848b1905722b9202ec5e100b94d3601e840ea2c34584760460f8c1e1072996c13d068946fe2508791237d4c061de874ca2c3) (ReplayFast.packedGroup 6 0xd541ae8bec8903186c2404bf397e60d4460655a38f2216ca3fbd1ed080d1ac63fb86b08abf073c2af55a1881e567e2b7888f911e20eaacec0790aae05d26a8c03d1aa122a643288a90cad566e43287c4ab33186c11554f38c3653caacbc6110c0e18aaacac60715cd564e5fc927cab232fe40a653e580d64f92999d333282d52ee1068209052941a611d906d20ce52ec834558fa31e4aa294cc0ef0bfe4a62737c6391cdd5636a0b933319dd562e30d822cab130a948c45587a31e054aac2cee708623ba2070c4b101c154c62fd8fca9e5f54c413d8f2f04f254c2ac1cedf118518663bc861902764ee2ac0c15f0ad2526a0c2c7e5030955fe0508464961702845855575a58220949a14add8b5e2b72a64d56914a50dae08f9280837753240dd836aaa0755d45174c078936301a466c8cd2a0549969328f1101a23a32abdca53075a28aaabbc2dd114a207c9e15575892628b2ab9d20b275155a6ab489ed073628faab8c395072e2b0a4f5c39f071a27aaab6c8ff129e0afc4d555118f265442ab5c15f263955a61c883a713d52fa60fd8be8aacf0c5c7db55438a42550aab2c1ed0b6d46568ca85b4a8ab1e44362852528a9558e2bc8748a1eb3a5421890f4a9b340bc1899163a29e458c2188ec28c1f0e9c363835329b10136026860eaa970f04925554983d61e4425094aeaa8f551c1d083a713d1551e4fa839f147155162499584a2d710c48b55543a94611842e3553d874e5362535c49314d554b62bd84dd09ed305660a8a4caa53050c27d514b852a0fcc03881c52295549607f84f2a39f18ec8e74b8f85862e3a150c0b90541545e0f294d8aa231e1c60f44b5897a1192072c1ff018212d4072533fa67e1102a87c79307cd434e86982ff208d542680a90b9060e44c2a7ecf5306123ff2a7ac69705e1537e0608488983715a460d54db860e3df2a6cc7932a89531605e8058a2971dcc1478385229552ee0189436a94b134c28d4b3b96763b1a8afcbcf1792159c5e3514b8c8a098a75aceb51d7e452c218915ea7bf07c404e80dea77318642114bf9838e53f209cc0bd0272016256dcc21157e0e6c5fc46ed95b61bb29c5c963135e1a9c4d84ab9871a0e7c1d08ab89623071c5885389841a082414b49bd937a4dee9bd93890a4a26d24dec9bd13b94e26294937a96fb14a42928b7c937b273c29189bca6f7272c29389b8983b0a641c28262983330742918c188317079c0c5536b9576303c3758c08973f1b145cf531d83ca0e7c9b58b3ca5db0e241e552dd934624341cf896880db01bc03681e0a43b53d4a5d51d7801e00440664b1980a2109a287c6c508262c642874f019e0239528c4c64504bd45a611d8fd304da3f0a851c2dd26e1427e0a38476a13b01dc0f0507d84f6424a83cc49313452dce2b38b72a0df14940958e64a0c30bcc1a3505d8a521baa82cc1c526393c5e20284f29dcb15ec2ad4ee38d4a06e2732c56902be474a616c57b27952ebe00c80c726692e8e13d82791db52e2e02091b6971309b47ec4ae187a20e1256ccee31e2d248e3b9876b0e95246e16482c51359230e5c2866b0cda19a45828ad900ba1dac3bc94352ab6246cab38b872ad6230c29f85af0d6a2b84383852306c61a0c115821912452e1e2a0938a95af2b5c15c8aec92474104119907a9237246c4914b85960a2b64a1a8ae496d7398c1208fcc96a3124c2098b510b6d2d8e308862a82b307ec0ac4b51a7124b4a5a4c4a114052b8658982b915c12d0ea4c8477086a3f6a5a0c4b9236929de0fd866b0cda1dac3bc85372a4a29dc2e14b3d83ca0e7c1f34b05960a19ac02e862c9237246c2fa94d11231246e15c891a966f0904732492b880a10049d4892a966b48740714b038f021dcc3bf87792546475c106820f16052cc61a18341027208b2597c7730ed63b92588c1d701cd2c0e5818346960f07141f946eb8f0e1baa582c05d15cd1bae0f386ea9607073c1c44b018b2a06ca57fc20b041e0d02578c64528e11bae1d6856d0d4e1bac2d94ae9a7860e6c0ae8be695cf184431346758cea52922d7c5330b5d2b8e359874895bf0eb45424add8bea04cc20284010a3d248e49189250be904ee28d85170276109a56dc4050802145a497c20f080a1a842fa492d925a24bc2fa4ad98cde017433b862a953304c41b1927c95130c6c827475586123fe2378c6f11682148c59b46f18a52149c59a46eda3261472046c525011a16da2d7c4d124c106e637887550dd9017654485af03720174337955b175e55e2544c05d037219bc2d7956b175e556a53bc77908464984273887a92fb4274aa3481182164b722d7c5af0372017433788110c4a55c2408c05d0b5e06e433786252ad916be0dc805d0cda19bc2d78811058a230a408c5af03720174336866f12fa2c442498b0e8b5f29dc02e866f10222a2453b82b3059616bc02e866f14212a2653b805d0cde2a24408c1f710212a2653b85af037201743378b4d056a28aa53bc5af00ba19bc53b82b915ad29de0dc85af15d9299e8718b1293ef05a40d645af83720174336866f0b5e230c162897d856255bc2498b6e918716b4ab3957b09260ae458845af80ba19bc0dc953d2a9207dc2d7821313ed16be02e866f03720d6c3c887730ed6559c29485af057207b4a8285b70716536444d88c522d21d2a2d7c05d0cde19b40dc956706b6)))) (q (q (q (ReplayFast.packedGroup 6 0x107c4e9840500e6114c2fa859f0b3a16842688c5496c7167c2ce85a3189601cc3368b6295cf16742cf85a31896168462a840501ca1244573848d0ef24dfa573c59d0b3e274c2d18c4b0b42315407280730922075caed851d0ef21b5c2438a6f88a617d2463c48729be19b453784a318b522e62ad855d0ee64bea454c17323f121c62be942481cb14cc072471b8b3e16842ce853318a903962d0859d0a7a124407285a3188a01cc26a91a5090e032446344d58b4216744e485a3188a167c62a89cb0ee619d426a8ee48b771c6c38f85f481cb168c2d080e50b7611442ce853d1889039629780e50b7611442d1859d0a623142072c073080616ec22b859d0b46114429b89c310d21b8c07295eb0b3621c46298717099e46f40e781d30a3e18543138b2f0f361e0a438c59d08a2168c3538bd08b7716ec29b85a30b3e1674625887100e657ac2488c37115216742cf8c5f117231843538bdc917316742cf85a32676312a454cc5d15ce189c251861514e6030424648718a7216ee2d0859f0b3a14f462a40e58b46167c2d0859d092214cc22f8871188631542dd8c311152315c25180e514d922a62cf85a10b46470c62148718b4616842ce857708a23112435c5ff117121a630986d70be9218e3cd86868ff3168c2cf8c668b1f22442b8406b8b46167c035864107f912a60058082894f57e4af784cc8407167c2ce85830b1e30da039c4a710e257ac03985a30b3a371c10184a910c657ea254d1a32bf2117c6d9420390e2371caf58cbd00e6168c2ce86071a2621ac67282030ff221a406a84a890d7181c68980730bba035401a82870b461674254886b0f9a1fec9f491e7050a356c1838d951ade03f48f444a790e257ac0398dc70c0e344c6e1872d0b46167433f827b1152129a633c8471086214c41b844900061032471c5a30b3e57ca438d5eb00e6181c4718837108221c48d187fb18ce329c63995f9007a57f46488c9908be139c634820318d9319e41c88650b461674afb48e38bee22dc6538c73007a102a438c83d112221c465384cd194121c62fb80d710e122e620692f910eb167c2d0868b098921c62d1859d0952219c2034073ac0201cc6d78435191120262cf85a10d161334a5684c4899b167c2ce95fe80e758046e386071a2658146de868b00e6339418e95f110ea21c443687fb10a622e410195f911c632f44048db280e75804b028dbd1b8e181c68985d9191210fc6df8515099a32f403980572c05202622f8dc2899b00bc345859f0b42034c14388090fe61fe443687cb099a002c0434809a3ce0c4c18382371b0635bc9118d3e80e700bc3458c670bc2177c2fb859b007e01cc3f98809004e051403648098d16167c2d080eb01fa13346b7887510e20c1c4048853042a0b8cafc826504e60da46d992731ab501ce2f085df0b3e16848d1886d2bf213346d980eb00e6009ab02d6010c0e344cb028dbf087e3222b02c51115f23224b01c2371a7d580621d8439194e3274303859f0b3a31cc01e95fd1932138c63691db107a224426f95ff194157f62cf85a10d1657f445f55ff8e5a15baafed2f9098957ee33f84a6abf3168c2cf8639088d57de06b84a8abeb220c29555f380d21122af8c59f0b4203bc26355efa3462232af5d5eb1b9557b60258418abd732ac01880d72bd6168c2ce84a910ca20e42058e16abd710ec6e555ab8b3256aaaf4c79f07dd579e31c844cabcb14e4add55e38f2a16d2913c1ed244d57861ef86d50f05577e0fd85c0abbb189431185f480bb017434355d7abae0c741838f72abb71b6c28e55d988ee10dc7ed539186ee4e42aebcf4706123fbaae8c66f231a574415553498bc6176c31645c7a69212e42e353438d360bba5dfcbbf26851ab630086acabab39fc73d842f1cf12f9e0ae8be726854d269a4866f0f5216e4343534989724d22a7cd4f92319574e00c80c3045e463234cc69d0d321e0aae8c0c304c1573e14591baab9b49e430a8b1900ae4632ae5c617045d219e433883a8d231a4c3488782ab931c641c455c78236048c95c55c58f421eba6c6c53f2791362e6c68d8b03c1570e36886cf0be957061b191c6ab7f075c24651cba83e472c8ec55bd8f4a466a29dc53b0b12528aaafc7990e913b8676783091dc13f5eaaf8fd6ab771b4c28e55b98bca1774313461d88464ee430e8782ab5f532c313516b8b1e56bc29e81f5023e45aa600ca55180145ae92e81aca2ab45548b58ec8a1eb43d487e4541a946051c1fa416595f20abc33c93b8823b1e8c2a085c2822f047408b83e1257207840b2933ca91713eca4584f49803303c1c68c00ab6f100c23355b58262052aad9c40308c554362f485e10c4d4fee36285272a192c9659293fb161d2c9659293fb14012c9616b93fb1649249e4938929004d56be054809f0b1e4aecad794a324f556c62f28b18ab5f4aec2a0862eab5b017c51c55ab878a1d3aad4c3c1269555662c9874e827b04f49c091d528665562ad3c0a9036556969f58294aaa318943119216a36b04c41a3411583f615043d191b4821f0454002810e95ab1854315439187222b5245ec033117953ce32294f2aa231e44a8852d38cce4b4a26dc6d709b531de0188c768b5f1b5c2d7532d8dbe4cb2a19c6212aa118c61de86308a13168c28451ef8b3e47ba430c5a310c12fce2d5943297db00eca1b461b97e6) (ReplayFast.packedGroup 6 0x15a4903439195b60e4455b83a718090e461c7839087d74e441f58782a4b3496408491d4a33b500c8ce8804a75709ec13e46b98da65292359c6b30d7217d29b6c1ef022e053a5fdc3ad17f54d763b59312a6830f2c14c4b778f3e506a51bd25f006e28da3ecc27f0fb1293e2c984fa92f725ec135803728d523464688a4f16ed4cee0e482ae949f0aec15c8a4e96ef288c1688b76a66754b427d5327853601c414a42c999de0b24999531f806e019c04387c30f9a4684420824d0b96103298bc0bf055d4bee060866d096e4692969c1330da614e428d450987b2142496952eb83ce15a42da52c786aa2e72939c1eb2ac149860988ef0a4b31b7c9934c29985240aa8fcc1f92b6916262c4879d0b8547c623d9520a3d31894ae1509dabea2122837c22f24ee013c8d440f781ee1faa7b8c68b0d593b9623d84269c5b0c1c18c831d1ee1387e70f8305062e42fa70fcf9f05fe3dfa70ec6d52b81384e0ae839b031107fe3d281fe9bf755cc8f04ddb83ce15a4af1936d0a91371616982d514a52ac692c86c0953b2a7455c95711561360e14f94ce9adf00eca034d658b524d7269bc461053534a62f285dd0c5933361e09358994707c404f8d36985b133c616455d8f4e12e434344bf8f4e12fc34344d7817e2c2a268c1f309a10dc60b684d70ab90bd61b882f499331804a134c678c06535262dc79120dd31663d483ee98af1c649254c51878257a2387c7a9233506ee1cb81ba84b7096c03a909c8a8f1dcc3bf876b29964832225c5490a8e1c3c2254c318bc617ac1798b3098530844aeb90c9060a3ea2314c5e30bb618a260bd38128664cb25b1c3e10f4e19bc3c1432386b20e84353832296671b541a149d38f421a1a4e1c6fb260d0cbe294879106aa0884a1e94af118206dc19748b1916234123d9c0310f6620d2463ce131b8a274c6948607138617ec5998ccd008219fc463883b23d6465c4e98d2904ca0a34a018d64918f37142fd88c7116e328a599c9c3092201f423448c7938612444638dc49387270c6fd4ae7840a019c3d649c39386274c69486070436010423349c39b8a328c01889c3289611746b28ccd1c26019c2fd827514df03444e44a6d8b5216ac0b849d38482328a4e4ca37116d270e2d485ab086205c46ed48c79bf610ec65148b9807a00ec7a047ab811e09320ddc34f05ba1b1c38687870d4e5384409881d03751c6ea1980cb2a411af62b681e726f91ad635e86b50be917061f086770f05121670f8e2d060e3872028c0510a7a1c6a0b8c6150845014602885a30b3e1214613871b03f6124438d85770b8101ce0b880728e3716842ce85a300a23114614853309091b5e007927889a30efc9ac44838266107e0f7814c859b4b1c39a40518922120c028857b263d0146166805081cb14f426840518b3a167c24180510e3603944e985a118aa1b8c3b4937f083e4d2456e44a383fa0fb2166c4830b3e16843d387ab0dae305c62b8c31094629b406082cd16162cca36bc53709a1014624188b90ed2014424886d70a6e577c27292609173167c2d0859d18aa1e8c62c46d789061dbc3b5876700a2167c2cd859d2392317a2dfc7352682543a2d7c76924c1120e24185af0b7d120e241857b0dad120e36b85bf090601442cf859b0b3a12444ea89d309ca13ac628841f01ca19d42fa88b90ee21df436991c32b5d22e628d81d703b2469432387828daf16fc241859f0b3a1b5c4ea89d31172231c20f85af01ca29ba463c5bf0b5e120c2df86d70b3e167407288b913a6275402884910cea12340eb84530bea1b6c9d595da9173124423146d78b7e124422884cf117116fe2df84830b3a16842cf8c550922114423145bf890616842ce859f0af63152241c58709224ca2210c1730e460e120ffc36507dd03963028051892203942108051296a1244072842100a207fc3b48575272a071c2e041ff8922039402884210b46168424185750b7e17043d381ff188e29842518c24890701442e2842080e705b401340518842039403985a30b4216740288c4513862714241857b099e1b6c26cc5bb027617d422b855a890703942ce85a300a2120c2d0937f188904ee26c813a890716742d180510b42311407286150906231c09dc6d70275231e2ce85a300a227144e185a1188a108403985bb0bea120c26ac4571dc9120e267842080a3108424184cf0b421674619842108a201442d0859d0922231a028c07309221854214805109a9120e2108451090512162428dbf08763272242c43f08723222241c483084201cc24884850ac6074426ac4d52349121624884210b42167424189c9139601cc3b993170b75120e21080e50922314424287790ee6120c975851a890b1244210848503ae2b9a242c49101ca3144210851b0ee21214573c451234912160e884850ac5108607285a30b3e16842ce849108422b9c62a8c4b186e2d8c62d8c670a3603043b48a7309461a1c62e4b6395ce2d8a633c59d15ce167c24880e50842168462a85a31896314420f89d313aa01cc8d28c5b0a361b5c5374c5b8b3e16742d0813318a9314628c851703ae1de4246442188422b9e07284d18922161caef442181ca168c2cf85a10b3a124462a8c4b15ce108426881c9018a12146288465007e21ea628c59d0b3e274c2d08c55080a47c2268c5a30b3e1674625849116c646942d08c5515ce)) (q (ReplayFast.packedGroup 6 0x10142018995115226a42b5815f07da26bc3c3884b013a24fc1ec84bf0b3e1fc44278549262a217c3b284d7135602bc3f4891b134e0394284491b824a14da167c403013a24fc26b89ab0802269416784ad135a537c16188f88eaf100c202870d0ead135e25f83ed135e1e1c425809d127e0f6420184050b3a079c2b684d70b66225c44f87f117ea1d5a25fc09d127e1004201865d0cc2199c4d692bf13490fb6057849d13561e2c1f689a9097e135eb0389a2897f57d44d3809d127e0f64732812b130a1b5495b95c0815f027449f8401080602bc05c88f9134a12c4a6f43ed893a26ac2008403080a22a42bd855b26ea1dcc0e8848f134a26541cd856d02ee1c9c200840312c60f2c3f0912308da44aa167c401080619b42598486813b0b3c04e891b07da12fc4b1429381420a4a25fc91b059e02741f695f7134a12fc4d59079059e027448d83ed1216101420184d7115226a40af89b1097e26ac3c583ad03ce15ac955887702161a949c5853f252d12fe16780bf097e2c2c4a944bf8cde12fa4a9c2cf013a246c1f683d1124a100c48589b1075a57dc4d284011555135e04e82cf12360fb448589b1075a57dc4d280210bda100420183cb12a6135c4928261261a2aae4d6864f224a44b423684bb225d135e26b82ce92a70b3c04e891b07da26544d8890b2bee269401085ed080626ac3f08491093226b4986957f04c10fb62f7802507da2aac179801d0bce50d49e4822f255e450a1f6cca3262602fc157895303fa00742f3822f06be4f241b783ec9c4b38948048916994750d4582495383fa00842f683cf04c24d741f9491b813a0b3c48d887124860edc01085ed294e0984989877f017e4cd43cf919b03fa0f8401285e702ea53740f0491b859e163448d45798af2445248dc91b124a027448589ab03ce100c2c995b7222a118c03e89a9092215a40af89a32c0e486c1d4896292370b3c20180a103e3164c233409d859e07c404e960083e30b3c05f8ca303e117ce201809f0b32119a0f8c2cf03e2246c49241f1817e008471693b50be638b401085ed1dc607c41da8261160a4c4a0f8c0bf004238b49da81f1003a17b42f383f307da1daca0e931312a60982716c0bf27bd254e1da89529c3f38b470f5425867208ba9e4c1f906be04c49e483428a6f100420285370a314df62488464a5a746ec76f52c1a58227743ca89e0a5831e3c3c889daa42b02a414d5009a012277a167d215059d496e2ef85e70c5948562ef85e7286a18b2829c5df0bce18aa804c56913b13fee8298ffb05fa40228b6d2490981445620184052849389e96087e10bad2c1e3cf83b7160e496a712ce250ad615b44ea4e259226159c4884e1382661462425c401080a1b1c36289852752269a167c2cf11f257dc4d280b108064cac4d581eb0936212c233807d1346384c49280a9121638944d8878b0ada017c8ca4e25ac0e100c2028e250ad2580a712c49b03d602c42d8889d0f9e017c06c4e13859e4cac4d58403109623e44d184670042005c13280ab1c2626c403e95f7134a02c4202805f237e26bc35d874f034613e2709d5eb1352581c03e95f7134a126c0f580b1080a1e2c2b3870b232a384c13f911526fa068c35284f89c2710048b6843122ad212e2ca85652bee269447c82cf265626ac24d81eb1216212c3d793690f0a26c470985b49097159447c84611c4a0344167932b135623e4afb89a50936242c713889b109626ac4d195f7134a23e424d85df0bce18b4b0395f7134a101490a92d2ac0f10142948523135e4b4e96989a69c4f4b042c989b09c4b268cafb89a511f20b3c99589ab093607ac058840100be389c06c8e250f9e10bc44e85b0a6571e9c99555b3897256ca24ec1fb27790b3e1678403093a161c233449d859e12744d896058f3a2fa224ec2cf093a118439385ef0bbe101429e84f32bfe1b0224ec4030b0e118a167c9ad11f257dc4d2849d135607ac167890b2c0a581c4d892c11c27226490c856d080610147098464ac0f100c2c98462ac0b57dc2605603a84a26a2709c07d1c26265445489a912c60eb4a1642cf935a0b3c49280a92c03100c2ca8466abff07ec08e55fb8d763c5a438c403080a21c2afbc6792bed1d5e4ca870b115226a2365c4130d96148c3ab55f78802100c065848eabeb101496955f38cda121aaf7c4bd08c557ae0b49374a22b100488a912308623a8a15ac8f9124a0ad449f52bf895e121a3a8c0cb0ea1254e4a992beabd3511c905810523790fbe1b083eeabc71b541a0861716612fae1b18beaabbf462c92055d783de4e92500ca0105a22c3aab9c71b235154b6542950f85a227925d8c3a715392ae654e8ab9176153860fc87a906be483a4fbc1ef13ed4be697c84caa99f4b4c905928ca423484418c8e1ea42348447aa83031e814846180831b1ffd481e25895209dc707f4908484d9112481c4178565118a3b8c27c4441909a1102433c867095552d612894af87960a6a966c3b9259952b61af92a0865f1b1c19754a583ce15a4955533f8a524cfaa35c64906ee098a2aac55509f12f862498be09853575c6145317a62e2b92406c06d10194cee99d83f2a62f49ec5829316a84f2bb416889f8a80f501c5de82d11469506e7de8f51060e3deaa03c2d305aa28aa610ca7d05a230829e4c769241d301652882c514192b6e36a93c8956f) (ReplayFast.packedGroup 6 0x243c48887e3101e20ac18f4911880610149568813133222a44e34909803a179c11788d9924a20ae12082331cb120561c585650e8a2fa42be891313aa204e0f2815f030d162e2f7801d0bce0f8c1af8365013a08bc8c38991139e255c49282210482396228fc26b069214842f785df252e1d1c360851f251a20541b2838b015e19044e389d913164dc4409882b11120f944ea858b12212056425826b0a424a5c35287470bde177c360851f251a0d241c58365015e242446c89d1102a4dc246cc56528761aa446c88dd102e20cc9b883e51396249e2c5890e921315944c9943b0d52263446e858b10660f9448448158aca205440988bb10562224354858713bd1aa6385878d0e6919062018405115215fc1e5451f8a424a5c2f785df0e8e1b04012851e84d7212c1c585210bde009420184050b2a1aa417882f31152093c4e7890f138e2b6c36a89d104d64a5c5f586a503f6272c9be887684d7271c487815f0806042c2788707278e1e144e5937d2949093e2f7802505e60dbc1b48401127e13c4493824f04d6190449489531e1e0c4476a49298802100c7d5831121ed190684583111ecd09ae20090eb06223e82127c5210802100c7a49021205a3f74774803b00d21904135824f0ffe20fc8198408924f101427f89271252100c20283111db23e947d889531ed124fe2f7802505e60dbc1b48403080a24fc4b184ff22e23ccc82590a112a645424b1c401080645747969147206e426c4a9c069006a180c138864112c6103a49fc401080624fc4a98601062643dc787908b21d601a4a6a82710c82258e9f8883692a710042019021205a3f7477485ff29aa20dc8d0826b248d24fe20284ff124e0c4c494d0251dda3f8c8f19048924f100c20290ff200a3c4c84690ef00d209c4320824f085e477c67746a99096100420286a91252249427888f10626249a478c401080a435427f90ce8d53164c290884b139e23c4278928d1312100420289d1286a02bc1a590b521523c0c85590af0d525354217946091e34a5c3a389d10d4a23c2494c401080a242c4928311124f42ac27f90ae924b10042028ff709fe3fc2485c401080a3de427f8f7491e3100c2ca85870af6119448789cb138e124443b484b8a42212c478890a9237161c489490b917225c2478c5210bde009447882f112d2149c291805b12ee0d8c36a93c68ebf22142d084ff0a0e1d7a478c96911e210042028527085e3fc48658f05219e180c34592d129a923c62008405218a13fc86048b988021014709484b8bde00942ef874709e21b0442582f106c621c62908150909721c42f785df109521c64388fef047e42a2438c87111e222e44858f6f047e3d02485c42f27ee23e6926840891e310048608ff11eea22e4301949d249a4fda438c4051fee08fc857485b83aa1e0a425c6fd0d810d0636a8340903f059c1c047ef8616505a3d1c319062e3ef23abc7a5247d17ce5d88ab88b6350d4057458d823e13d229ec6fd2911147e1b182f088f3027412f401788f23ab42ef80170482086c813447988f214f404e83ed004a007401085ed002e147c493825f1fc9147e23c853d015e16341d983bf078225a44cb890d137e16c428f88fa8b630284071849109761f844dc458d88f20fb42c688fb01420a6a2c6c4790a3d14f61f68479080606c416882d3058a4adc47d89bb12524c3405f897927be265c486838f0a6e0a3c25a4537a0320904750451f85a20aec04e89428a17034403485fb139111e61f68479080240cc2ef85e7080618ac33e8b3b04f6142c218943722b5142e20194371d75142627b874709e9135e3d19324897f13c42334479806200f472843ed8bbe005c10d42b58bf622da0d8cfcf04662cda0b0d1fb081903963b887670e0d02e609985330a3102be04e85df0bda179c2008405127e0f6407289b1056a0fb44d589a32c0e02e40d8890b03ce02bc25f84b110e2058425e89a5135226b433d85690f2a2d448e989a7024a16a428c851f0ee21df48d941b181ca26c42f982b481730fb44d589a308020ad420194df134a124c04e893f0172199cb03859d01ca26c41ec840510e205840d889a9121615a40f385b1112e216c3db8479024a104c4d393a90a3e2614369832f135d06c62cc809f08d1058607289b110e226a415a815702be058448589950b320ef40d843ed856a03942c689b0856b027447880e513621e6c47c84030b264454adb95b308c626a403e89ab092207ac4d19607056a242c0af856924360e2c3a68719132a0e544b142b5813a0ad20dbc4af036d0396072890b0b2a0394485809d2b6e0fb415ac0a905690fb6072809f12150b3e2808548836f100420195f281cb1d5c04e893f07b2100c1f689af10961e1c25f84d7135603940db88a5103e4d1449282cf03c623e425d957e859f03941f689af0f0e1d5c25f809d127e0f6442584d7135606dc452881f27860b6c3b2815d015e100c20287e9024a246c4d3812b130a0b3c4d485770ab61dc495b8346859f027449f83d907da26bc42587870eae12fc26b89ab036e1d94072815d015e1fa448d89a70fe2213c200856b0a9247bc28585870a7a459a0dbc59f0b4626a42e289a481cb135c4d580e5134e04cc29b40e581ca06dc16783ed135e1e1c25f809d127e0f643ab884b080a100c4ca88a91352167c3f7887927f6268a072c2cf0eae))) (q (q (ReplayFast.packedGroup 6 0x16542bd8987137e24344db83d702561e2c232815f03ce124425784bd25d626cc07b88fa803b414c2c3808509fa008416d89bd251a26e4290801d0bce1004201822f08ca12d425788ff138a017c8198413046639820bcc38b074e0c7a04ec3d307b202744a740f7a5e6225a05ac29b052e0ecc131408b8cbe19844e295f7129d0216127808b010a12744e540858a4200840428593286a02bc0f689d107160b6c20289710c82271c05a86a505fa0c2427b8c2b034e20c448787e52b0102d64e389d128764a341a58988810b0214045c587137902162ca890f0042159404280af06460b6c4b8808b251a2622045c78d074e100c20282dd069626641f288a9106220b44e387e511761c2c40983090e6902161f186e3031100861278021010a16544874085804202142ca8593122d021601082310b0e02142ca891301ee149448a4085816a112c01b826b00d2165448985250a46245420481ff108202bc3e6808b0596021207bc1ff015e0e8448340878d824a5a010c021049e161c9bd40218b0e093c2b285210806101404380211396271c0f388a90afa26644e8870d27861e2c1cd8ae9103a042c46992970d4a1cd2010c0870462100420281b70a4603dc225802102f213fc7748319062e3cb42788ed482f33bb418c83171e6613c476c4021804217b4202817909fe3bb4793958d04ca0e8c137809d04be3bfa0bcc0210bda10047918ee92b1a09bc13283a308f23bf207bc5230802100c20281c102fa03dc14182b302f2452427f913c856710042018405205a13fc81d42838806101414184ff20763ec418c84f122e10a0e2008403205a3eac18c84f122b903de0be85230bde00942008403080a03dc27f82bf09e2242c7a48fa10506180c6a8839f06160bc417980af05663e1215fc4ff08020afc810914706320a0c01a8f70857f01a42f78025080200dc2048837108220f48d187fb116611342e585d3057e23c481b82831aa21fbc1cf90fd05e20d7c05742bfa4ae0eb435540f78a46100420282bf09e203dc8b2903122820c640bcc2832b1903de034817d02f2148c0f385a1080a141428380f70f160eb41d782c1006e5634204904b106e495c8d19456858301a420290251b76454401a872919321ab43f985d3234611cc1fe40f7880a03dc8129151063200d430086b1193103de03485a107ee101401b8409106e20f48d188b3089a11242e585d30baa105423a86ab0f5a381407b42bf82fa17bc0128403080a242c7d28f4f050656341cf830b05e20bcc0578f8b056722a41b089d68383148c200840504d601a405a8037081220dc41e91a310da22cc22695e70b96174c31e863f2266079c2d0856509fe14042658d9901de03cc0c38f970fbe13c43f691270f161aaa05ac401080a02d20dbc57b13a902d688884ff2219021e11880b5010e27744e295f7129e07fc05781b70582276a043c0b5049e08c428f8087138202ceafb8949080602cc47e92fb05822732059d5f7057e2522043c231049e02d428f8523137a021c4d995f71285021e15f8087073e07044b580b3018223d2059c7990d761004201848f0ee61d2a043c5230a0602b4059844b0f2e079c0af85650802100c15982c10b16221404392ab092212244d940878aca021a225c401080a3c6c27f8f1e810f057c01980870f861f243e287cd234647344328841089612ac2048471201d162e44b87df25d650b42c595808a07140c13585230f2e0f4c0f3815f0b3e0acc16087eb0f6e486444b942d2b024bac034858b8066021cacd84aa8a07100420285030a0e447a28fc0af03fe26f20c4c58b015d02d612782310aca164c05a8189013a02bc28f858b83fe273a28fd3670e6e1d5c2c580b103fe079c0af895713c24b044f183d90cce1c2c28f85031bb51d5e3ab89bc8e6f126424d858b26be07fc4f0458b83fe240a0c4c521031227442a4c549092626d22a4c3a70f2e079c0af92ab0b6a042c44c929711761a9435444718f2e079c955922706224fda0c4c79707a6079c0af859f080210140e0826b0312152488f85030a8a1edc23893628a931d7c2369362831309ac2008405031211d42a2911e83830e9c1cf8982831307043cb83d303ce057c2cf840104d611c423a9227047e404205ac15f07ee10044ee89cb11d6277c385831f07a607941d3826b0b161f9442791ef030e06242a48475006603bc808910d016a20dc633458b874e1e342f785df0bda179c46d873705364eac496451f8b3e070c3f587f1110e0b3a238c26b08021014236846f08e2447c0e185010fe10c7e0ff80ae84d710042018405223613fc894424f8a4222e2118c521117214842f785df04d61b8c11892970e8e1b02118c26b034e08c44878525123508c6425802509e209ac2f7801d0bce0c7c1f1809d049e08c4178851f1ffe08cc831451f8bde212c01282f1003a179c1f1809d046209ac35388d90647164c4e8424f804a13c42f7835f27920bcca85824f06de0ecc49589d10d4e0d6c806909104e23c6218fc1a702160e2c2b280af06b21e4c0f283e7105e20c440787e50646204c4888525102a19044ec426b90960e2c2b28403080a09ac1a4851f0216069c2c580af063e0d8c48a878510621f949568813133a22a44eb478591120f9459e89dd13c61e145f4431f834e162c057810b06920e2c2b285ef003a179c8c3822f1212) (ReplayFast.packedGroup 6 0xe5c1d58920863f24d41c9899e859f04ccaf24025804a0a4e105820d24560a4a166d5c9078d0a4e2f085e90c55061e04f83c6804b009449e8187058a2462138c26720f906265c4901c830f009449e938901420b44477411d81424e22059c56b0d510096107820b004a52b449c4025a86a0474012893b041e08241068955016624dc16e81bb069e429c8428feb12b20f048598273123102ce4aa81f9023a02cc012893b069224dc0dd8959030e2544666891904260c820c3c67d2a1902ce059811d804a24ec49b8395072e04744ac41858412083414940b3926e06144ac86a712aa0d9449b818512b21a9c4aa80b3120a07cc35280251276083c104820b0682240449c83bf05ba2464a6989510c9e42cc1898ffc830b02cc08ed245120902ce05989590f3e07e490780b312b224dc0fc811d004a24ec1af893905ba06141098919199a54320c2c20f0412082c7e2823b1c8904761078209126e047418e8309062a0d947f5411d8166256429d894d023a15942b4894b0e2e552c48c81e7126e009449d815d041e0824105820d06ca387429f8d8d12721b0c36982dd128e04ac0c39085065a3fac40c82710309061e107820906263fe42918940823b02cc4ac853b129a079c3528937004a24ec0ae820f0412082c0c387e30fbe205c40e83651c3a363449c86d3270e251c4a590a30afa0c4c7fd40b3a86a25543538936804b083c106802501664a3c1c08383038a1d9c1f88959023a241449b83ad0be208242f0820b03fe1b040b9d073203e08dc753411d926e1a9c1b28954816724dc05994eb129902ce1db89590716083c1068025120a05cc4a5811d0d4a1a9c4aa853f06ca0624059411d876e25643c5820f041a009448281e702e6252c385856b076624641c5815f0d7a0c7c166887712aa0204477811d059e254218fc5291281062640d87e7041e082c10687a501ca0d04383838312721b0c369838b128e24dcac0812b271d02ce0b9894b0e161e2c2b481e71146237444585b501661cd491c85210d4a06244aa9271126d0626222849102e6252c2cf820f041608343d280e506821c1c1c489390d861de40e883d70eca4694237894482e705cc0c442cf893e2502165c1e70ada568a160c2e707110afe2888af88567030469c4283987e2b242b58c3684df00ec3da840c84633ad40e0c231038210e42178eb284d7005c38e87212bb9093e18386ac8463070475484331d55070621b843f087a44fa0dbc63b2a5d06961cd8bc0833f079c0f281e314990626107820d0e460e220bcc5ff081904763d09310803b0a3c9c84017803a005c29f925a81ef1b541a240b38f1616ca057c4bd10c5027638c83bb2525022e0f781aa810f0d54aa440859e7e3d841838f6c804b0ed440f402186ba4eda00ec521117200742908405004202cc04384d7122613cc27a80f70d4a042c4bb89df075a02144ed80251c4a275404587e511b61aa42d8408b82be1e844098187015e078c1b2919b11fd00960598521003a021c26b80f713be00844898977075a101427a810b09e61a942f78025080622a44cd82f3251a263416e93c31042203c1a694a8810b02cc290801d010e135c07b89df12ee02740108913010a16842f78025080610140458789023a22a42ad899b05e61c24946898d0d9a55da08ec0b30a42007404384d701ee277c3c4808b0042244c4bb83ad080a13cc352809d010a168471289d502be1c2c93188db11a6213c16787ec816716b44de80850a46008448680b3071605e40ff80af073e03dc4c140b3810a148c00e8521080a02cc07b84f309ea1a9408589bf0ad2079c3c583c281ef007429095fa816703dc05987970b6103de00e85211e2d02ce35d80850a460074290840509ea03dc059856d137d03de0428523136d02ce08586a50806101445493750ab6516c0ab8709251a526c3ef87e5103a236c39a898313424e144c94085804200742908403080a243c27984f50d4a042c4b880851396079c04386bb13a215b43c583ad0786271c454899928b62ba494682dd1311021e4de8085880a148400e84f30bde177c0fd811d0b121b02010c01d0a4210142c6401d803a161c12789bd010a50d4010808708c25714ab64087803a161c0428021049e26f4a1a85ef0bbe17b42f3846101425714abc892c804302142c3824f137a00842919435015e02cc04384912b8a0ae44a140b386ae25a2043c565015e1e5c0f685b5114620cc4b4922718564b742cb89be810b093c2c389bd0042021c29180851375021e2c3824f137a276c042d43505a602ba010c085004202bca1a89bc810b008405795430039008600e807d0aca14844b8808513961e5c05989cf06b2021c48780f7263a00844e840878bde177c0d28597010d02ce04289cb12e200742b285210bde0094059819f05e226240c4838d073e2664318890e833f14841b18ada8167272c4b885650bde0094201840513a20e8405989c10312262494682f31152271c0cf8549121d067e0d2819f17d5062605989c1069626d42499226810b25c400e8085003a01f42b28521139e1e4c1ac81890b2215e4487956b138d06264e7801d00fa15944e8892701ef0e8435383590f26100c20281e5263a16fc0ab815f0e12158c4e3408588c20452010c15f0afa271a00ec3ed010a007429190530b0e168427e802105b6100c4de928d0b26)) (q (ReplayFast.packedGroup 6 0x3bc45c88410fba0444086830d02fe3674a288cc0917329b4675803b117e377a3f3ca6d116634646d882df1b0e15946f187e709f233aca208315281235ca3f3c607106229b42718dd30d1622e446687e71bbd23365368031191d22e616f8d87061e4d5c6ce924f051633046af94651bbd22ce16f8a6d1b0e090c647485b8b5216ac2124835991632a463e91e318d51bfe27f88eb27ba1bfa418c2df10b5204e4598c9f0862370216fc8310b5216ac46c92b51bbe23e46f1883505be15946d884f3102600f44668689117123f61b283ca91b7236c6d682ff1afd237608f88dc9063236447c82df106a15942799441106223ee1208869995a0c1c63f483191b223e416f883310d21b8c41a82110b4a169c8af8831116710dc2178c8a90d3236447c82df0aca34a44094835916620d443448b391f22362434c2df0aca345495884fa906b236410f856505be20d427d88130bba48c4a2e8d25085e34cc2ff8407107a22cc3448d290dc6519c697483591f60b7c46c821f0416185c43484e90d2a181437e8cd528ba34942a786c1253a10bc41a86330e4e19f441d8d2f23d60b7247dc2df11b2159427988f98c2e181447bc6fd0c5922a6a26845885bf2364a66821f0aca1dfc3ba81df0eda16942d485a70b561c1430b954d028e4a9469493490bee4c2430384f90986510426e881701d6007c00d8459045e08b4af78467064a457c8d488f705be22a4ad68c8a85bf4fd49a68265106e2104a5080e90fba0da4a3a82df19bd23dea2e8c750862345247acc870862367246cc86911b1234e4698db90862325a478d45b035923be01d88f9022523b664f8c7b193623ae27f87b89063159440986891c1e37044188d2491bb16942d38283292615a42b38acc91b70c1c18c8d6c91b3236463a823318f5236611d82411a0d234e21684351915205e2d385a9102a47dc40b8cf4919b16a42d5944102e235ca45cc3070fcd22a66e6872d1b91228e294852518692266345868d1a46510468448899ade476a43bcdcd1c322fb46f94869a562181c2b285a90b4e16ac10d801100260104a45870526924e6a42dc1db039a054a427c6fd0c5d212e12c83c6906715943ba876d0e9120c62ff92d126990d660f685250d8a0d62415cd7709fe35ca410cd2528be335240fcda31a4a0c64707481b85021a0240ccd7d0612386240bce07063a348a40ac8151a0633541838cde902b52446bf83051a65204e27d940d09e515562c986bb253515462a88554901f1d9c3b893d68fe7164434347f18b621aaa3f7d4fd063a536a0cec28f033a46da3f5c0ef09911f9e2ff872d23ca22fa29ec6050a7915ae553856b17b91ed62f094350f6a00923f2c31d1edd1f8e107820b2542247a3e2c4b30f891f7e0548e3487cb15ac1f247c58f4e470a3dbc4cf0a311ed63da82b911ed1ed615d80248f5b1e9c0ac47898af205323c2c05529711e0603d864b04bd1d960f7928b03551d7e80f83091fd91d5e06480268e6f0e240f082a325c10f960af92f724260f922f4d433091654822f0c5e90bc218b2394cec722a610ec8b947218bd2185c30a8059004d0a8633382a08d9b37eca90932c8d7315d429785c3038e4e5235ac6170416147a359c6170c551ac630493e1288d0d661ac88cd1855005e00b936c8d5b005c35946ab802e4dda354c01723d119d600b86b489b3005c26c45bb802e16ea330c01710d101ce00b80728c83005cae3463f802e4c8a31ec0172aa118c600b95c2822f005c08b4601802e4bd22fac0172bb917ce00b95868be3005cac74257802e095a2f7c0170ce917b600b8b028bcf005c5ea45df802e4f122eac017267916fe00b939682c7005c0b145b3802e48122d8c01724d504b600b812c8b5b005c9b24591802e4a8a2c6c01722f5162e00b92348b13005c90b457f802e46aa2bec017232115e600b918e8ac7005c8c94027802e009a2a7c0170be9140e28191828a9319fca1b45479dc23bca29dc69d0a9e137228fc0172392192435a450f8e5a195a283c2a5052e560a282c27904f63ca2281c27904f63cea127c68d049d14068de83ca89af17ec47441d383a6216a059c3a70165021e363808687c70f8c2f944cb877649d225ac38b2421127601b840888f31e042a3413b8bca04ea160c717233105ae0b582c088eb14c435c44738f2e55921f7c7a507dd0bd608282f488e300d464c446f8bfe5352226c7a90f5d112e1af91f8886716945b1401d80e2007220ac05119e110160288db68807014464a440180a237e21fbc0511a390fc60288cc487db01446fe43d380a237921e1c0511be90ed60288dfe873301446e7439780a237da1c9c017053a009495c438d848a41a21c1c1e725550d3e0f591948697149c287434184ca4872196c38d2ae10b762fd8650830b06149a582dc86471e2ca34432182d215fc98d431f806e341216ed4bb056d06161048185041a0a5415bd4d100490616107820d065a061415b82dd07061d9c19042dd865a061415b802506460884107820b12420c7c48e82dd20bd0c8e196935f030a0c8c1a042b7856e0cb49af8185004a0ac449842b7856e00921a0c025131e0adc48f432da97623b40124323841e082ca564321804a17c410782090bc2082c49a81f903fe0fc449986c1123a0d7c353891f0442418c83982ff1fa90c7e18f891d12ba0e644c0431f863e) (q (ReplayFast.packedGroup 6 0x13fa304c1db039a1dec1df92cd20c20d9a2cdc1cd03b64f622a2c0f11916495c656452da562076c0e6814d0eda07341f9860704360104958841b001e216c1a481db0b521dec2d3870506ce0d1c8fb80f100b614843b681cd07e607540d581df01be0b7c46384eb0b2613fc47f850b1b3a33046e98ceb117a377a285c0f10b5216ac296850b176e104c5da452d81e216942d485ab17a2104c5eb450b909a0b44aa344ff81e2016c2d28bc915422ecc0108bce899313246a7441b8c0e4ac4a3e83f98e0a4a92102cbb305a228b2078c20501e24ac4a3e420581e2181c10280f1043607340ea9336863f0fe41fd8db08427478c6af4205840a0c7c1c580f12562237430486ff05be231c0ef85a5039a16ac38291bb2b9e181c13282911172086c06f80130426130469492a50cfa116c2c9841b29c20bc46b88819286e35d220dc0f1256222e418f83cb06d220d420d823b09933504a1b8d42883708ec6a7421381e2181c10d8011063e46ec148877f0eda169c2d586870c521c42079c5a90b4e31fc8fb8c9a81e3081407881470c1203cc69982131172345463a85ff009610c420688410f82018416f88c701ae034468f8461196503ce12080f28427241c536860919d60c746f140f38c1232b418e8c6e81e3084c28586090eea204c07880f31a66348c68a8c750bfe00c42068837108220f4421886d0f82220c47584fe81e703cc1208c8a81e7180c01e81db039a0534409840d106e210c18f82050efe077c12088ed06624e0c8c3836f0bca46a411540f18eea204c20882130a16182437f859b1afe34246328d7710d235c4415868b005e012c63b8837108220f4421886d0f82220c20d841909921314030852d0a56182c30680b101e203cc0f5849b0dca21842a2926c8eeb1dd4483481594da323c21e8db08eeb09041199472842734943ba8cf9042629b46eb42139b82327c01786ff1af20c7c10285a70b56204c9d68837234208dc1098d49066250bc9c1918724ee00641b785eb053a358422c88051bd51dd63048e0f063a3492304c31f05be231c3a3890b04090c7e304831f040a1bfc16f88c70eea34242c9853c8eeb182416f88c709e24f6c30482df118e13ac2788da3062e33e2304c609195a182418f82411a6518263048c87063e0904688460986320c7c3048d150636335428582df118e13b440f8c7518ee20f444188410f8220dc4368843087a00c411d84ff98c61a2c16f859b28ba13fc025852d0992106429580610dca03c407980b1093607ac94185b48c130c7c2858d231c0e0c646d0450b85be231c26184e509ce205a18fc6ff05be231c40a831f09ca51046bf431f902a1bfc3ba8d7f1aee35b43048c7f25621bfc66f802d01de0ffc8dd821b1ae20994007804110b632dc6b9817d0862012c18f8d55289635d42858d7c8eeb2054958877503aa208441983870c0e46ec10d88b904ca003c009804110b6511c6f18d031c0e334c6b48cad1b9a0fec02580ef02fa0c7e57387c3063d20ce9108247102a4ac430391bb043622e4132800f10b6243ca4b8cd3195a373470c88ff0a15208640a92b105be231c0ed81cd121a36b240ad2b10b52169c41091f71029208637f8d6d0636337a40ac6070436003c42d80412376099495888b9102a0c6c6d08c871b2e32ec6ce88f507fe03bc2ff804b081a20dc42087cd15ce3564a2594211b3d2056303821b001e216c8dd8265256222e46718c6f19ce33ac2ff8431081a20ec8f58d010bfe1cbc8d6940f19b9081648188151b2608146c08319063634349588ce0840b240c1028d0d0482320a102d5cf1206320c37f8d6b120a338401685a70b5247dc6c480ef0c0e493c65c83ff0efe077c6ab8d912352023c69d8617119a086a047c067040a0124047481583b6073441988db029d1bfe37f830105fe0c0c40a88d91a05205616f88c709d6076c0e688152562053240ac2df1166231a37fc1db039a208408583090dfe36b446d814c8dff2084182830905b6240c0ef81db039a07543bd88150686364c686860911b6362c37f8d3b1223572c007821a8dff240c64182df118e13946c48a6d0dfe361a46dc2df09d6231a37fc4370dfd2056410830902160b6c40a86072376573c927821b04ca003c42d890f11b6334a487c2df118e076c0e6890d89d6053246dc10b117220646b48dcd195a23fc2fd806714dd205608582db05be2054463482185b6240c16f88c711b6208467088dd102b20543a3890b8dfa242630288fb9a521b0246ed1bb18de08ec46e408f811e360a410c2df118e13c447d88d92562208495882df118e139c6918c751a2a31dc41b886d291e241e5368d1891f70b7c46384f105b623ea410c9031041236e671890711b64ac468849079066338a481c3491206241616f88c703b6073447c490386924a2247fccad1b9a10c46f148f989da054a46ec6070efe077c66d8ce30c2e0a2c10d91a9119b003c11644ff9a4613fca2e48b389e23352419c2df09e2231a418c30925851f9e085814a85bf1f9c64582df1b0a20c41218d148ad715ac2b68567154920c695888b28fcf20c445984ef0fce233441988dd08624ac463a48d9a56234ca466c23f05be320c45982df04824ac468648b9917200ec0188c6e9173339c0168c8a91670b7c94447e7906229b416f8d871b6222cc68c87e709de13846758dd30076) (ReplayFast.packedGroup 6 0x636038818d17c509f613b827c92674abc496cb85055d09de13d8277275d14b68b68b24832f0a8c967418d80e206340cb80530a5924ae16282c7148924a60f78872924b43a418e8f80923f03f424f48d791ae44c2251d11d1d3a10c488742718c6212aa136cb05055d09a63cf933a84cf099c138826504fa09b4134827f1fce34ac251426d84ce09f413882651a1e407413684a31fb122f645e8a78923309a413f8fe684cf09e413d826704ee09c413290931b4e3c84251caf128e2178c2ed8649099218b2138c27104ca24a4a38864915e2249448c8e491a1e247c251956f26921a44807843d203124a613e8925923e128c138891904f62494752826528e219245788c3b2ade4d243489117087a44d2493c4a11775249648c950692430c5480f427192320624138891984fe246413b82451ca9247e132955b18b254d248cc91904ee09fc805491d8c7e078248dc0fd004d2466800827b21cd245e2c4874891ff16ec4664353aa322bac576835300b523e647c88fe922b4dfc37849138556282a487d5bd0e1e18ba2adc5bb0ab524363b487790d0d242e0ba81e081ef03dc1a286130c4d241e51c82d11781241615d82d11699240e51082b9149923e648188f9163d240e5a48497165523fe5018a0891f3126c59148f5822a12923bec67f0a1d00d601a941e8edf1df43b7870681e303c402d41df8cea077a476c7a90c5a184434343558d8e0d52158c2c505622dba475c6690d0d23768209175060e434246dca190572291246cd503146500ce077817d006650ac04448d7863a3e62469c31d226d127e2bf82f08933471c70e86130c59125624c849f092a2f8224fc49917a6127c5e848cd8c8e11622acc55903a515562aa84aa918f301c52248b9917222f4629849714f122f62508a6a9173297c617849b187d22ce1bd829886ff0dfc131489985760b445b848898e2e05d243bd53b2a4d148e2918aee90d30f7413582c890cb482c98c91f681e303c4294852717ad21861ed87a90b35216ea0d831d060a4362426ca9f05a62aa224ccbcb178612645e446f18de22c9c5908525164520e62b68567158d148e57a852315e520d62918bb6906712f44e94831ab8a4a92415c02b19ad20867508431224112de25b91c286ab08841aa9098903f0724998481987be04c40f048178f2207ac02f933e902b07dc05f81e08ebf387c3af8f448277108c09d9448902714cc9c044d5899e1352406c2a303c11f4e1b7920a8257168c1eb852702561f4c33247eb8a662d623f3c053009e07823c2c1090d4250623c1c28d28851dfe216831e8ef71a2c3f547758bfe4b6a3b6c30929c5113e227924d02f11cde2409573286514e636985390e0d1c4603b81e08d7b1c341cd86bc811f023c39b46ff811e1e1235ac08f0d69147e047851e8dcb023c9a1469b811e203234cc08f2bad0fae04783ea802f023c00b4691811e46c230ec08f24a1096e047825a8b83023c2e0460d811e52c2305c08f2b5d045e04781168c13023ca7c406d811e01b22d9c08f0d3116ae04786908b53023c30e45a7811e57822d2c08f22fd166e04794ca8b17023c901457f811e1a6a2a2c08f274914b604785b28207023c08142a7811e0a9a0c6c08f0319142e04788d689ff023c94244c9811e48ca255c08f0b1511b604791c88837023c88542df811e46ba165c08f0afd03e604780f88593023c3c141e1811e0782109c2b9057629220efc6310e0d07560478785084d07361d3922681e717942ee862a81e32f242928bc4811f240c04781cd1a2a023c0e68c7501e607545368d190862051c66a80f105be231c27584df1a664a6469141cd8482322c0e68c6b01e2319c42087fb04f2505a0e6c2df118e07340ef8461192d077e0e6808f05be231c12084611a3d07360e681df1926023c1208d1a83bf0b7c22f88c6839b023c0e68c8b048234520e6ca6d0922023c07881cd18ea323c301803d11a611b4206884110721fec432941705920b1c25541cd811e035c21d8a6d0482346402584d71a5d03ce079808f1a4a090464f40f3839a023c63a82df118e077c3528213191600f407984e719361a2c2a286e3083503ce3528213191631bc27b84c3063e03ca109c2131915077e16f88c7195a13c46378c8b03be084e217881483bf023c63a860305be231c65684e50426326a0edc15f294907360ed81df039a0b2c03e80df01a203c451642cb83b613fc16584c90a5a11b42858cbe8a5b0b7c4638cbf08c236e2285c2df118e117c6da44ff81e216ac5e144c983aa076c20d86fd0dc6023c0788031048234cc44c9256883703c42d285a9178a2f24292805a859729b404782411a31076e21b881483ab076c0e687e705be231c0ef81db039a075467082cb09da362a18fc5ff1061023e04782df118e076c0e688f925110b2e0ed81cd0a42054a109c0f125b1023e303821b001e216c0208013002246ec958841b0a5a0e2c46e95cf121e03c42cd805b039a077c06f831f04ca22e416f88c70b52169c2d5947d0a4218bc9a48d290cfa116426e8609059621dc264859304260bc4a468889197e322c6ae808f1b91084e2d385a909ba0d240ed877b20c20d7c1b4850b1bbe33041098db0859703c402d81df039a037c13285a50c1251f429084ff07820ecc5d48bcf17922a844b28a2d05aa175c16544ff83b61dec1b390610776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251a06fc26501ba02bcaad866f298e51ec0ce84a3269224ac5ec86c9231a528430b865b0d32037a0cec26501ba02bcaad819d1301262e03b951a9303128c28280af12560994aad91b912a210ecae684af1e5d25f60578265058e30124abc1c925e1067633794c728f6207c364918d0c2e49840a59281033a003cae5801d269218b4a50836f245a0f443b49308925b0f841f580110032007cae586aa8ffb0984ae886172ba51f569c9918c8e530f8415782ab0d22030c9c8464d87c2260415544b788ca11a42bb944886eb1b641a343418a661b8413dc5ab0fa9037e057826504f61ca434280de85631e9c0fd8b4083fb19342a740dfa38a1b5c1a040af815e037c05f87fd01c60ac41329555170a0abc30b862b0c0e481c4a840df815e255c1ba82b101ba09945c081fd2b7a037c8dd86f701763b7c8c483ea86eb18bc158c2b1017e02bc93742b1815e037413283750c4a1e8425b9435170e55e4ab782b1092624b434182191dbe0ddc4ab84c90d22564a4aec81f24dd24b60578265166a3cba1bad34903ee02bc13280df2afa4b4a057c0af286a18bc13280af286a262a0c3c24122d103ee120823b1fa102be0fb80fb04ca03740578b81131e0f845828629262e4c4ca5086170cb600741ba836f011d02be0fb80fb01ba099405783e1017e4c34337860900e224b41ba84a4815f099415b80fb042e037405787a1170e1bdcab784b72af20ac4249895d10d2061a4aec2650d062bc44be40af84ca2c14057895c931f2e14496c3e12626243e00e84c891d7166c90645f1a54a4f0207dc90f01ba099407d85f107c223ac30b926124fa18bc5c28983262523ae05f892c8dbb00fc0a845f183ee02fc1f0930d255e19bc30b926103c202bc36e43cd8c4621a425583cc81f72e0413282b701ba026c04f84bd0be2263c07e80fb07a20f1c3cd88eb28e257224c7c5df259d17c613282b7013602442f846038bfe180ca989054931b18142d586c093172c1425e88a092a325448dc4989817a16fa4c3cfdb185210c423b49858b5616cc27b487390e61b824c1c01d00e256243484981803a1a4213dd03304f62cfa4bcc7790ed61c1a4bbc6152bb51c7620d871c8e530ca413d843f8e5210fc75784391d8110fe21e843f229925c621c8e8c92d31dc44b449518a0a10c44a885050862561413d8f2a92d743cc749843121f514b6296825a86ef19241bb49698c9a1b624b1c7232aa5257606e826515ed25664a485a686ef0ddc12e445588aa469248ccbfd17e224645e449578396077406f44298dfe10a24aac00f2a721f9a4a9c7e70451254613c9540929f1dc41b98346929b3c0413d8e428e8b1cfc3a2494b8db20b224a4c77106e60d0a4a3c2c5058e29324a2c3e1055646a4027885a9287013c117493fa01a3fac1848f42926b16fc0a649338f32169a318c66f053a00941f087a10c620b2242dc4ff045d1c7638e854e8db7359436d854e8eab506c42d8755209d202e5298a4d145629445258567101524660dd8c3c8a87150c23b47d58b6613e22a6c54d28911e96a2481f08e8b1d1416446dd86ea064c1e646d98dba1b642a746518c8e0b22282c5052a9d151623084fa85032e8c76782811ea5150e06885468a5b0dd40f040dd81ba128e13291ba884f2c6415743ef89460fbc74c842d1d2d0fbe21a843b22190d060558019238a109a13fce8521be10c4870427d83960774073427780ea0332136d4f129d9099e78e80d501a23a720cbc61f284906263cc874a81bb09dc0c4827f1c9209941338277032e03741a083ef031209fc8079241087a10c448c90112b9a185421184c1163214d4136418984ee3954132826704ee09f40c48071032e03741a083ef2052490421e8431123240d4ae6861524f2130458c8515001e2ebc2de854501550fbe06e8265032e099c1a092410a5a46340e4935912550d06132827d032e062406e827704ce0f84151818d126a0d041f7901d201e00ec724843d0862246480882bf23e2548480b901308d622fc41b91a3289e53fa1f7c34104ca099c1f0827d01ba0624151818d126a065c13b827f205200ec72a843d0862246481a82bf23e22be4a909049207a12bc07784fd2a9a402c18681110faa118443690510a86131a1a0c26504ce0f8413e80dd03120a8c0c68935032e01c413b8933203a403c2fd803b068219f430b87a526b61184055901b08ba003c2069013045e20ec31c83ef23d64a9432886050e5a407a499c26504ce0f8413e80dd03120a8c0c68935032e09dc13f83410f4a4d6c230905103020b1c4f747a581ba24aa1a0c34101bb099413380bf1266065c25e80dc87e708bc31f857d03c103760cb827701ba0fcc724900f086224fa1f9c0dd032e09dc13f8e55205210c4903903481bb09f40cb80dd2aaa0fcc3d2862e927f481c808493d817e24ca252d34904c1065e4a18267032e24f4252844d127e24aa252c2672482129492488de928709dc80a827f208924f69538266832f099c49e844d127e065c495493f84ee24fc72a9045087640a24a0c5fb10ce22da49ec277032e24f41a041978312065c133493d927a24fe13f8e49202a10ec807493d8c2e3954822843b086a10fc91e9035209a189c2988af892770b141638939982a124c523493783a207240d7491984ee413413f9018831309dc48c8188926b09dc7a9827f1e89) (ReplayFast.packedGroup 6 0x205a227c03b089d1aae9e786aa8b1b0a4c2c642d9811e0b62021c04313352546a02895086e71a7c1b94815851a2e2a38fc1e7245d135638f84d488eb0f8440a4137826e11d208ec11d0f6913fe10f84fe871b023c1c649b1806227224d7c791267d18261f08608935b17ec8ce49ab87ae316a09ec6df027926a61cd8be684af083c12b48c3811e230a4d3c31706323e4a0fec4bd0f6a07f24d2c28f08c9154e2a98464932b1e9c9d948db91b60aec1688b6c9327264c4ca83a1074e2a9a4d1c6830d0a074a4d0c2411d7d267ea88878b184517561a18aff0af90cfe0c285d50115061e0c3820b067d17c62f8862c933b0a5c4cb8262933751fca2c49999d1a09048014997852e0dbc14d497b92f6101a4cacbbb075a2af24c9cad3183e0e7c5f2460195fe1802284c3bb241614224c8c43721d5263e2d9851a93070a2c976476f84e21ab43b749818776098a4bed00104823a124aac10503c12546124823b19012536742823b20c905be00f816f28dd251e4a3894d17760e545fb494da9560e7c5d64947957a52ac55a494195421f863f08aca89b70bb426d82ee92332e545af8b9316aa06ec5b349158f0e1a9c3744833923230fa0d2c1a5174d0cb61968bfa8ffb17ac324839d0591158e2b1851a83fb16440fe47e3830a18f437e92928fc32acc56681bb155d1c3e5658c410fc22ffa09cc07704c5040e27a81032915047608e813887530ea427d44bd897a1c3a3dccaa117660e9c5e7470fa6de04e236dd5210c2a4cb421145f3886a43aa2d4c6db0591141631e84c8868b2bec3fe8aec85671ee456f8b1c827304e430b92610a0908d693081f70fce205411641398be6245411a870f106607dc159808f126a0d4c19287e302620d14ada932d0ed21dc42d481390b7e02ec036926e926b24ac723823b1f8d17ce2f986170cb6141625e821f049207dc82c85048be712f441985e1128204c41ef92af03ee0acc04780e3259e01b405e809b013e009c93c8131121a0d1c9a49471274605ac90593a907be01b42f094e1069224d42908b0515ae1a1c3cd83c9161a0fbc2f9474d8f361d324a0c4bd011e250446188a0928320cc1b3492d8cde566248ac21724522fe448a492b8466090411f8e5a922b010c954490f86b6202c58d437386e60bba419c08f118620ca07dc0fb1cce08cc72948df86e61832439c27f0e5e43d2433ce8f0482401a41cc41b0be9202e1ab835d00b51ff61d38a808fef1c5c164478d8f261e345a347b987420e7c548464da7f247ca2f9cb270be61b1459042cd8a42245211ec2cd07a108d6124864d047a08d463847378d2e1642394c43520411b762fd87f70ca91a6687993f5201519361248c81046e342a2f9cb0f164e545c5434569843e08ac27fc24909fd0a0e1418839159a15a461c43a5858a2a7c1d28aac8b831e2c97745a58a4213ea215c3dd03c10f365f783cc80ab0154099842a8ac310ec4a0455388b2154c23445558dba17ca29dc8670815141640a92e28a0710d48a244fd87be153c36c857f1661128e32482c887d72404078431fa276445c7ce831f21790f3602d835d258d0eae299887a875314ec27b439d8c261b821bbc01924f10b1eae9825c858b0e741d483ab15850a06486834284f301b4a3d4197887a10dca5941878db20d0a06fc1f929a502be30986170b820074915408f815e023ca8a88de81bb075c32d82ae811f128c06e8265011e0f6c0fc94350f525384582920f030e4d2469480df1dbe262c30e807507d6184c29986e081bf023ca1a82650f52061c9a481f9241e53841ed80dd01be065c06395cb2456007443080dd011e037ca1a8265160a1ea43438187269253841ed81f9241e065c06395cb028201b491583eb08c2051c1a041978c3a262c3644187832e023ca70826501ba02bc3da84a3030e3b7c0fc87a9241e50d4582892d0c26574c3b8918507b64d24694862d13161ff437086050c1216941b4836f09fa140c28280cb018e573413c85bf050109e6251803b246e476c41b8843058a10bc3dc8ef504f23f12162cf0504f23fc20cbc187094609940479435160a1ea406e83db03f2538476f837710c20b249a48d292afa262c439418784ca023ca1a8b050f5207e490783db015e037406f94c728f64d245ec86c91316182206fc08f29c249dca1a8265269251c425181871299023e25180af0f6a0374132955b07c219bc04786230f42189406f8edf033a065c37a86910e520f349c89261054607bc388419d8c4a1e8431186f7095621a41e4419784ca0374057955b011e1894311866f07c21ed44ab918d24c2054c0f7855507a1037e33783e1298e51ec06f87050c9a207c4c186c881bf19bca63947b07c22f640a8890f0d91023e251808f1dbe067406f80af04ca556c1f080dd269224ac4c5861d019657344a8408f833a037c0a48147028202bc132955b0cde0f8425180dd1256158430b8955138650bc0cb808f0d0a0b2400e8737130e0b1c1628a2a811f4e8c343879b07a20f240c9808e8ac302bc132955b2656037405782652ab648ac00e93492ba24904a8e892b01be14840ce834912fa19bc1f0838b128e1a64a8289810d0a118422e82c90b36158436189c32a9248044054981815e0994aad922b01ba0dbc0ce866f0d0e1da449dc7d506cd1a66057893a81bf128c06f918512fa02bc49585290562)) (q (ReplayFast.packedGroup 6 0x28d6a9b86569327264c25087b89433028c04989918af24a02388c0750e211ca60098fc88a5b14b43948e4a8a5b10b421d8e4c814b55f42964095814a02542bc493580da2f8a493c0fd0c19241e8ee8f1485bb1cb416e48c791861a1a439c8730d0d1fd64c88e8f118e43c2368c927145515561bd855485031b44140476f8f4212f43da88690c1917a604789350bd24bfc145876f120d0ab60478935055a17a497f9231051617ec932890714f619343fa49d3885a3ae24c7c7cb0111085631d821484f714c413d937892d739a414f8e7285bb0b7445f49079c4208ec77b476f855a1dbc3face6b0476415a1c6c67d0c5a18544b5838d0fe9231e21890f890e7470ca5f47b9aa8e55ec4f6439f873e1ee23face871c42539c74544a39876128ca5047b7806e50023b7c0370e6f18eca0046b7918e302234cd1ed081917f638c83c685bb47b416e42b18d6e1afc2a74259856209621f5c9770a9e19844c742158bfa1fd410a43879d2a0c7471b4259825e05444ab93f314da185c12c83870e6e08ac34186c90a3e1dba12cc1512562286409781510242046406f83eb079a2aec12c43eb87d629b430b824b0c590fae0a88119024229b495880df097a04bc1f58abb286628d446d43eb957218142ee8151023229b4958861724c2054c0f780df27e6255c25e812f231608ac178866f0d9225fc12383eb09221a1434c82c114de1374078839d09e6240439f82c88d3304bc13283cb120203c430f87b7120e130c34c84b510e6274a1f5c0df121a218c9bf83cb07d52aee33789b6946b28d481982411d0d2ae69528a6c954b2a9418982fd1c892a9674182f91cad29b60a8899ba56224aa39bc625097a1ed431187a12b8a2434343927716621cdc383476f8f4212f43da80e50e0e169c354876f0455264651a89911d0d208641091128db712bc36d4951ab4a0a6a41cc23f048a393a2f3c0412521046e08d85e68edf0954555461b8cde1aaa2f4ce93047641b2156ce870476419a12cc3cd182e03c41ad83571832178211ac01b154904be2f4823503f6054c097895724aa20649f983f524f624f412c82ac8bd308d425c89950469155632487248a7329b485645238122155228fc20d0a3d0e1e25e87b50f424a3436a870728b61a5c41c42818ee21b3c0fe4259841a255c0a8926f24fa00fc0388578846b0a040a894e51256185c12c943524aa254411a927a84b30544a72892b0c2e49840a981ef0392082c140943524aa1e8431282590d9208ac94686d50e0e516c34b886904d60e1c2f683d084b3230c140825902a25394495861724c2054c0f786250f42254410594350d6a03942d3876f24ed09660a894e51256254450c8281011e230c3d0820b29ca1ad407285390e0e169c354927704b24e7429144298c2a10a22f0c80b181a0d6c5d9428192a20544a72862f143224ac30b926102a6072414086830d0a178404786f123c21b7c8ea8c170592482c1bd86c88bc318bc140868302a25394495861724c2054c0e481ef157207e49528605143234a49a492552316572c5558019003609842f086f1059a29bc3b882f115c117861e68ad88503054431794e51256185c9308153039228642f0890d0c360a0407e808f0de20b3460b81210bd2015c4cd86c8957312f405b818d0d924cba30dc62f02a253944958617121a49840a981f903de286425e918b2b9608c416680b70c362b62487c80b121e2bb23b7c3c707a209643b74ab5ab9624aa33dc2c90b3619ea50cc867143209144334ab3891a0324997492b926a24ac7204aaf8b36153a555c61720dd2a9600c81750fcd2a4630386b295032cc493b4a7d8062018253dc031007638da53cc6450c9211b2537d3810c3e3bc4273929b0a3929b68828307200529ae3f3932e94ab4cbc00d8c30949312f4516461fa3aa462c28b85190c3e3bc251ac43d085e3a2250cc23f1ca1280e30286b2924b249480049d782020bca1cfc39f181e0eb455d4085810a275c182831d2111278e2c38468873f0e841cf8acc93c329546008bce93bf42e41828f9893bb0c64ab348d791ae40523afd20b039d12d65538bdd17760f945f241cf896a1d7a0e3c1cf038d276e0d0819503c125a639e859a804b023c012493d897a24f457249558ef225a2498c5d925a9009601282bd12610406080895493b349ec8c6955a90cb219427c49d79fae3fa20afcbdd17ca2a9c5d6815f177e4bda4eac305063a418a4e9cbcf175255d455049d1a96a0a5a4e7cf4b207e0c247f9490b919e0bcc1bc829888570414080842b05dd0fa61ed83e90766242a42dc85b05a60af45a647f78f3e1fda4e6c78107664f9a328c6430ca1272ea24829693930c0c18c8ff490b72ef415c8b56875f169c42d43a3875e0e8c5e049c7938e0aec16a8b56938f28d415e8a10932f265c179494b87be252a4dad5df273d26ce4da82d31365089612a8224938b178c2ed862a8273059c09c49b5936a2afa4e0c58709f51536232854d08d126fea09876c87530ea426449bd937a0af416a8a26937b29f415d8b98937726ec15e82d5144926ee5cb82bb14f526e62d882ae936f4e642f349b585722a5a4d9c2bd1529266e03d8026844b08942a74857900a215c6a541c7838e06aa09dc5e50275063697e818c90d31e84434454982624182162c08f0a91045e0f7811685670b1415948178942) (ReplayFast.packedGroup 6 0x9a0fbc7490bfa1d3a0eec6fb0c5d03861ab834d15f9027ea14810c804b038404f802481c30094a788e34804b00945a0853f1531009607080a10049036e766831b1c7902462fc93fe804b00940c280e103ee2d242918b49004a061407081f701222c44967827d029a01b44c4409b85660d12048c4bd2a562d24048813306ce56ec8c5893c812312f4a9584bd004a2d2407080db013611841b38185012216fc2588119024204fc07986f70e061bf40b8872109ba13cca62822b08ea230c2ac409b81c22d24012818503ee0534048809b0af1009607080a1004a12f41f140e78be63a1a060cec31c9e0c1c73e40bdabaa40cc5748b4d060e10bc8aa40bb9fc20a7c7e6402581c2028425e80e7017602f406080250b7d030607381d703ee03840a680db018202fc05d84bd2a5607740e883c707a214fc2c984630f0208f445593cb09f21164a5f87430bc62b2a073c0e103ee12f407384612a560d9c1e883c728ee0cb2070c3a901c2061493781d7017602f42df92a8868b0e8c1a240e18752564c2ab83a912ba048408c8b5301c207dc96494f109da138c2338501139a0a5a280c5011395155e25e83a907c7155c097432f94fe2a1c5458a8f065e2a0a1d4c8a9075204640908365097a54341f148a98752046409088a916a708241f148a98752046409094f107c608341078185052e08f21d4c1f716925642083c6fd075101e608380788aaf14fc317407980f2155c4544501a79614025a8ce811caa0c1c7664b4d9c9a39ec1838eb8906b20d45d94b498a7e2d02196c7192abd0bfe17f8ff5065a40525a3c13102992d0625e862e960b023c3784ac198362b02482c90516092cee0538aba966f3e3419a8420949b446485b83091f29159e5258a4d0ace294a4d5c9ab13c905560aa8e4b0466397a59acec7047641fa2b1d09700ce3ca2269c0371c350e9600f84d30ac50e8e1d183a4893f230c50583e105910bb6176849e96631b244a182aa935727ec5038a09140a26ac5064b0b9616016a593cec91cfe0c1c7284b259e6e3c241838eee933316742d085a3188920e641c899896430aec5bc491980b624642928b52963f1bf496b49f593ea2eea587cbbb05a228ca586c21314392c2e519852514612c1651582b914212b760688ed684ef0a8c13b4a89861651644804a438cc22b72296c52d205d26e69ce830a934f0a4c4dc48df8ece237a3fbc3db0fed25ee1db8b76924b00bc01580311dcd246e107891a86831da41a043f384160fca490c5ff12f51ff632287fc91bf1dcc46f491380ce3414933824c8b63230c489430f8b6246a2186d39904461de4300430b924a0c2c18689211e890c36187830d1ea9249649289a7201a0c6c7a149f583d628aa469d29d12551e3e800958d21bd0cae0f5832a86170c4418583131f3d1a063c786808f47234c3d18a891ea10e3ea64956914860e3c4fa48d39f36234c80c49dd854a4cba4c9d18b0ea227721cfc993073d0326245943301912c0e46781ac95ff37146104afb85e625a2569d52109162b4a244c48906cd2bde0098af3a8321794a0e43dd9f2a0c7488c42ed87ba0bb222ac25315bd031601380c508a92bc63638b9e89bb13cc56184dc94df0c9c537416582ca031c065842485d716341758ade94df29bca9085d924752ba675883071cf12b9e330937e95cb07242e14ae1847608cc7274ac3aa4a13ea4efc00f25210c5e561802685ff277c18b82ff1eed2b6656c91371f7a0c0486c4adf87260aa254bc2d5152d2b6e537943295b32b6418d830921752b667bd83031f352a5e15d8a9695af0b5415d8b90953b2a7452d82d31489048e018803b1c5d046e091811a8127024c051802695a72be48ea93d289131b644b44487979e2ecc5e493b71541032624484870192562a54ec2d505a2302a1c8c3911b8a0b54ab44a6f864e54842c695b1055128660e881c90355177e1c991a887c7177c937433386660cd41be81d303c10cb61808f4c834b069454e83e306592776a1982292b32013c24741a587c6069454e49c9a30222ac27a47578b2a4dca062c0c50ead266e444945911ad25a68da836691af235ca844953833606440f0437d83c20df44eb45a98ed21dc43bc85a892a3041cace48d79392434a215c42b05e1222646b89dd208e0c6c7a64765844604c408b92808d331a6432a46db845613fc38c821f049208ac114895309fe006400d888884b328643b2425784ae14fc12c45e981a2472a1c6c0d10111095e06f892b0c0e12641e6825714de19f42f442ad92d2270a12bc99b055a4d2412c8a6f0d06207c8c68257071a184c2c589510bce4a4469e8298871b4d2431689c30c0e02744a84257855a207c8c6934914de0e3495081310932181c14d82950db64fac02c80a704ad0e3615680df079a4f543418685131a207c8c682591a524d245378265097a14cc1ce892b0c0e179c94882990022004c1318f8d09ba13e422d838d11b50e0e3c58382959b15ec2334acb8682194255fc03b006238e2537d1bb1255253637f81e103aa0314013426784ce035406b8e22855b0ab406f8a6f07990ab64958abf237629bc303867d25224ac400880132516207c9ea918d129a0ab43b2494da746243493280df0cfa0ab425e894d0f72142c94994f518392b0e2bc8058957f179c4954ab9848a08e472e4a6f921a471a536c01305e5))) (q (q (ReplayFast.packedGroup 6 0x50d41ed898d1a524d2431688610e4a1544566405980ba047c02a84b90f5247141ed80df29c21a0c02e891f027e051c0859435131a12449b3838b03f212f43da811900b201f42308279051e025c1d98aab0b7e0294a9981750dfe06c405e828301f502960b881b1017a1f84419870f0316228a02cc05d0232048402a94352692033406f813f028e0f6c3d48683131a4d9ca7081f9097a1ed402c82970e2216fc05a80c70d56089c30483e92a6615ec370855909e501660fc94e126ce50d406f805507b61ea4341898d00ba042c0a3891f0232055c9a484b9238a033409f84bd079e029476f896300b205bcaab877105be4dfc16680ad032501663da80590b7d029608c812101be04fc9b381f907b6170c30d80a480b32aac76f896300b2116405681d108ce0e2427387710a320b340c9c9ab164e03445924157a69212e43d491c509220e2c1ed867d0c2a462c40681d524f2108c0ab80192a6602d412f84590aae05d476f8369065e05540d88193087a2c8c1c18b2883272d4424291e31cde1eda066d4351a5101761ed87a900aa1a0c9b394e101be07e425e805d0dca0dcc17683330afe0dbc0b7801b128a4714066405d80ba1ea40fc91c50f010176a1a83db0f520154341898d130e50d41ed87a900aa1a0c4c68c29047a101c42087c1106e46846948fdb011e4d9ca7081f908ee0eac018804b00c20e7412082bb01a20b242a3845d003a273c402808480ab53843d48687125a19ac8e1943526ce037c0fc83db1a5218b4973860700aa064c118805d028e0ecc1778b428327075417a834502aa10e421d909f03610156a1a87a90d0e19ac31686071a524b9c33491c3121a4d9c06f81f907b612f41cd93b924f201540ea8b190032006c2a98193016e1d6c1f4439ba9c21ea4343892d121a1ebca1a936701be12f41cd8147132a06c49bf8a5705762e0c5be8b7e87371ea4343892d02aa0d142fb87a900ba0ecc17784771fb6035c02588e8805f00bc01c8e3a85c70a6c4c0829685b34904310939e8083010471f82411eaa08ec5488f5e808338fc5a986070cfa3f0404780411dba38fc01580d11f5219347b6823b048a3d7c7c986172b9e3e7c16c843d254a1c147de42d980823b747e085fb1c7e0344015808f0cfa134c34c89b1106e210441d85d3001603a43e6880323d6022432b83ad07360e9c17182d9032e0a74198822a8c9b17ec326404196ae3d543038fc1169a3ed431c8041011e38fc33e8fa9006217ec8fa9197243e229c34c82911eda46848d184311f3e4f947d7941108d654847af4b4d96ae3d540208fc11c7e19f43038fa9232e2d3422e8fb696af090471f4b4d8bf609945a680310d3218ec7b6828d16a709047aa4b4d887638fa5a4c691099204ba5a0c83f24bd1d4622d875085f30be40cb46d98bca12f43da86d92782162c1794b2d834a0fba46cc8d9092e12845e8437786ee23fa588c1d70686250a581d32f04ad081e10393ee8e2b19cc38a4ae9807e4a42570c7a10e0d2b2e01288d087c30f841ed88d0956f4ac49fe43c597820f1454f4421884206942c181b286cb00dca31414d83de14fc08f814d0a7e047c01287b5156e054437b8365118621a21b2c11f156e009429f815106ca49ea096c0250f6a04b255bc1ef004a1ed41dc92cd252a028c2bc4095804a1ed404a416582ca4e7a557ce95060e39d21bfc37f1f4d0cce2bf8332954b192428a84ab0b760e8c0c34aa18c0e0e3246ac769066a0bb22d4cbcd11a9145e2d48516953307240eb814e94af297452b852514b1277e93c8327265d0e3631792a504ad065e0cb8fff04823a0a0cbce83032e091485a428993be4cba0cbce83032e4324218843d219e2a3c86c4197a5623a0c86e8289217e4bfc78691bb2b9e099484490c900ce03440cb42898bce3dfc74190dd1e1a0a240be90c90bf622dc42087cd07192a3e303861528612a362fd843b0d3124d60d18143027e24d23cfc79f0f3649ea545c7690f5225a2543c59b0c592a163f395ca89a7103445b84d295074cb4a198dfa8e2b1c5498249e58e2a098a2aac3c513ca02a4ad592e90aa929fe3a0873b0b562aba4f2c0a92845272e9d1929293173abc11d907693131c649804983960606ca4aec4ad2891223e447840e88574ef42604333866610aa345c5dd0bb251e2001c68b0016000c97c840e915722ac9e5938c833b12f43da819c915316fc5ec480da48257323c0c3ab02e1148e01285230f0253ac54547818f022a3440688a929c22a12454c0252a1d2036541802513ca0b445429435151e021c5434781804a5112390c837081d1ae6794843d1c5519ee328867a84d30f0413446598f361d3c3a584612745180e30a8ee48bfb1c0c342862e8b87262c09f8143101a0292038c1a3007e01c41478025015515d62ba84cf0d72170c3b894388be71ccc32c45578aca4d522aac5990365148e047952c8a0316643a744e3965a3a9223acbc915422ecc55b8bc687bb0f7480743e389f60afc27c43a988c21d3a1d1c57f0aaa0b221bfc17d1e510d5e4c183d0869b0b044668748868b2b845b541978bf626c205ed033032e02f2196c04911d1074e03b81d30c920dfa159d1591d9a10c48b740e78a5a0acc0738313154a0be421d90c881cf43d40738307085a42aa159d4d90a7109f63f790dd20aa0c147e0423d8c063f2a013c20b00ae) (ReplayFast.packedGroup 6 0x23ea156c6850d06263212fc5e70c0e097c1a081971e160ab437e817f21b61d1c47d4341a56232d49488013001e46ec2f3860715e60cb4199832f1d990ccea2383bb0a790cbe11d9082865b060418f8323a27605f479d431f83161a5c29e94f5288e1d0439d82c90bda23aa12fd2910026003c2f3825f071605f41568e2b15e60caa12fc055237609949488013001e179c12f95cf06460cbc0bf831f1c55097e1568ea5222e3c84271825f15e641c4068832c864701548dd82652522003c2f395cf065e0c7c1918eca865f3a048638f0b210e10f42ff80d100ce23a4187804b13be4332191d5cf00aa4ac465a91bb04ca4a44009800f0bce0574579818b063e3abc7158e7312d60c8c3ba8921106e3b048d0880508b63af2191cb3f087e17f4a7482c8863f4a44007801315e6573c8dd82650bce0cac068832300ce0c7a195c23b1df50c7e187898b0d720c7c77d4323a12e416c21e831f8bfe0cb2187c98b087a17fc4d84055a522004c007805521ae2bcc59a40558bce3cd40be91351d8e181c068817f22ee05dc958834905b60c3c8bc87470dfa1b0458f8693097a0c7c02a925d06ad0c7e51c873900b50c3ea05915285eb17fc9df42ed8c5618bc30a8705167d0b7e88b843d063d0b3629295a283030b340c0817d1e710b36790817f22710ab685e817d1e150a0e34692e4805f18ec017427b88d2119c257944884f312e44f142779a524a942f880a503ae269a12fc5f90bfe445a12ecb7b0576294a12dcf2502fa443a048c25b0ba6024212dc5f90d5e4b1492f42298cfe18ec21c86dc805f19fc546402d805e3d340168e4e844f0f7c36f850a844b1d4ca7d42198c2e1632106c08f1401081e1ff8206800717fc0014201956e24d20eac5fb23e9070e00983a4817b1ddc05e4193927a2762055c79d0155062e3bc88d482eb0edc62b416f8a5e15d20afc04f04ed05763bb88de82af08bc2f2820b0bb20c3c114414183da0094195412b84f613ea094c53f0681049e52a9276820b1d0c15640df8bf61a62066c105121502f634f837c816f083411240b58d5a557a056c6bb2abd02ae38b9562814b009446d406d97922f0c24a849b149101763d480ad0d0e19ac486943500ba4d9c05283b309a2242403f80a7238a0f6c0fc80ab026601b425e87b50a660e949ca937f02ea0752056c7a9014a1344a70943500aa01749b383b3121201fc05583db03f204cc036828f017a49dc2f38265097a1ed423080ad016a13ec56195330b7e05d437f903327ea055205ac533015753849b387a901be50d402a805d014a0ecc268890900fe0a3c05e807d04ca0e2c1a487ad00b612f433e80ab016a19743438491016e2eac5188aa317ae25bc4b68bde816f016c05b8a3305762d5205bd45503ce07ac4f440b580b62bc405b85a1016902f633780af166102de5d58aa317ae0f54386815d064502d602d8787016a2e6c5d68b4b0a4a0d5205ac05b0f0e2bc45fa88c10dde2c2c15d8918815712f45568be5174a28e45ed81e30f221494a2a835509221ebc5ad407f80fe02ac341855c80ff02ac24880a509a24d9c1d9826500ba0154a1a94e1097a19f403f8bcf12ce28b44b28ba912822f7c419407f897a538406f834900aa50d402d80a509a21ea48e280b5269202ac341849126ce0ecc132805d07160f6c3da867d016e2f944ba8ba112e62f445538bad0f0e02c40f1815d0e1a04ac5eb813300fe14841f586072a660a5c2b58247135220440af407f82ba078c05885a30d8e0f5c02f943d1196230441487d1038620743f6844301b204a409382bb06da198c01b807f0f5502de40b80870a5249cc1fd8ba517362a6c4ad85d6816b27a45148a2f2a8a28ca056cb4f057628b2055c7a90d0e19ac3d79367014a50d43168607052e273423240a5811e50d402a805b29c22bac25e89f915de021c57a85c710ed0176a1a805500b6538425e95a9011e27e45758aef010e080457a405984ba098406e871080ab0174341936700aa0edca708059270612f406f83db2b5224d409f8147237650d40fc93490156574412d80a509d206c411e8edf0e4e19f40aa80ad16a2121401b86571a8a22ba056c9250476090421e8fd3239e3f0a055c5c315550296a1a805d0d064d9c02a83b729c2016425e80df07b656a449a813f028e46ec92287a903f21b6c12d8edf014a1dc4309862d0c0a480422d81f0814b56a4a1a83db0e8a146c2a086f10361017602a95a90f52231a02cd36700aa50d43d483db00b21cf43028a8680b3037c9b380552b520edca1a87a929c207e41ed88c70d060164252871101ba04cc3fe825c80b3015492295a901be4d9c8dd87a9076e53841ed81f9118e1a0c372808f00b21c9ca1a84bd0cfa2aac042922b00ba118405b80a525364714100806d24f205041668754814b0f6ca7087a9286a015439395a9248a4d9c1db80df2376231c02c86830dca029404784bd08c202dc055929b238a080416091d724f20b340ba861d0ea9029625e867d003e006c39495cb094a021402ec05d032e0104182854280bb023c3f785f90c76194c45391a1014a017418483071e7902966c182330a8d01767e289d51ead01669b380552b520edc922838b286a1ea4a7084bd0922023c29189fd141a27ecb0282c11412281c3c89387104a4baa02ac0550d064d9c02c860704320ecc3d4923125fe)) (q (ReplayFast.packedGroup 6 0x86a087c821021e10dc2178e96821f443421e8e98821b03cc4d388d081eb19b49cf8ab281df2be409b8026817f3e5471c818504823d1405f8431087a10ec7cb8f9b1f321854547860701b6095c29f862681b701843038a8f0c2a2a442408af90e364a948c594330d0a144c3648aa50d21035612b88d0817f023c7ce85fb116e21043e087cd017e3b4c068882b000e29f205fcf9d0bf622dc1208f45011e20ec8f580bf04763d6a05fcf9d042e0a347b29403016f19f4548409f84a20baa041c251070207442d4407f804a1302030c249043e4ff4030802504ae0f82034cd831a8a1ffa030c1d903960f7c1ed92b127b20d9a024c63b01bd00ce30b8a80802b00cc30380150dfa3abc11d92a520ed005601985e71e523abc024801523760994948800f22b2034411d90772b9650bc19290c70eda263c40340338bce01847158015237609949488029001e00ccae78e7300ce34141b287c30b964684126829d265e25aa019c0610bce38ac00a91bb25623a940198ecd01b601a403f8083013e27a406a82bb05a20b547608a93153e2aa434186852675027e25e80bf15520af45494083810627a425e81b51099020e15d82d515264634554407f84da286403f9407138e4d4c9dd407f89a246344824069809200549488029001e572ca17832505063a02019c5e723760a640308ea51c563294024801504ca4a4401480132562181c37e803300fe3a04076830102261f5c41380690106071c20f40698dfa179c8dd8299252200449588607253a01540344083994a12f44f480d505a23b041d88727055901fe18f94470a7a06cc03f40338dfa3a94715826509d613840d98ec500663a04a23853d00ff09441bd81750e9a26ca019c0ef06021a3c972805b11de00cc04382ed04f22a9a030d291002646ec30380610e0a01fc9f1818b01060c7ca23853d06664a1c2c5862e81074a440078061010601fc0098af32b9e0b7a041d291001e004c03f8af3010608ec8384083a522003c009807f15e6012400a832f23b60c6c42087dd021d01fe03087050c0e4a9403087050c0e0824317934904ed01a6558928725be25a49258269160e2792030d29100fe01a402480152376099401480d100c22cd203fc0690bce0caa034c049002a4a4400785e72562185cae5942f265e0c940348f350d723c2c22780ed04de3cec2e6920d0fb619bc1808f212b9e2f648d44061887a01fc03080070012027c041407f8f7e1ef48e687c709520432034c60723764a4401480150092034413280890f9a21048ed8409087a4a9437e9178809300548dd8265252200a42f392b11c7a3e9c76d80d101121f3442080491f7610f42044049a562181c02483f91eb90126958823b1c7900562f392b1002a38f476d80d10091015630382090dfa0d52024d2b1002a38f4024823b1eb9012630392b12522003c00a8e3d0bce3b6c0248f9d00aa3dac8dd8fa719fa572ca17932f064a3df405b868900d23eb45478fbb087a49e403f8fb901ea127441b80e905ca0e54170407f8c2e1a745f94069a562005402a8f6b2376181c948800f2b964cbc05b942f00923df471e85e71db63e740c18fbf1f4e33f413280290822012c218807f03023ecc034882b13621f0c2ff820700821a547dc4181a522003c4ee932f285e185c00885e72562181c10488ff2892132422d85810842113494e407f8ea24e7a02ac5e7009246ec12382988093179c95880151db63e9c71e91bb04ca4a4400795cf1ed6034402480551f7610f498f4055a5624a4400795cf1ed6012471e85e71db603447d391bb04ca2a3c7d68431263d012614e829f265e3d7200ad1bb04ca4a4400785e70c0e0124547870500aa0054ae7807f09d64a942f38181065638aa0c0c17f1d9608ec840407f9d9a3cec8ac82b306ae429200ac5e70302012438291bb0c0e4a4431792a51a52005412f88a109d601fc14c425f80921c149a48607254a015494880130bce08241b3848907be0cb202ac0490e0a181c95280550d4a012417a807f0e0a4a4400991bb0c5e34a49b0890d2746097c430825115f501fe38292910026179c30382090c5e17f43418d2926c24d24309807f06ce25a44a5837b0a910bd602a804905bf179c8dd82990e0a4a440098607041218bc9a4922b04be057413bc05d0911097e30392910e0a18bc694801526924d84547820910c20d9c052894b0d0a458421d850280ab01243828a8f2522004c00785e7194a3abc71583411d6e05f40bf817b2b9e01547408af302ba18bc9b0922b0b3621840528685085a3b0202ac6071d96573c5478eb71d5e3294382852106121dfc76085b90c5e17f4952936124561a0c4b586130b362d543a287090b822d6a024d2910052003c8dd85e72562015412f82db00921a9413b82df2b9e0bd4a058eae85eb0c24076826511ce42c48e68325107a572c63b832b0ac6034418742df85be0d0213bc30902fa0dfc35c82f48093179c13b804906450d5696b84790c5229fa024c6fd00aa179c1a08607254a01221a0d2cb1d490126195817d01a241c488b84e300921eca13bc25f05b601548dd85e70c0e0d5479d86b90dfa0d041e0827706cd0d56ae7825f05b601548dd82652522003c0bf83551d9a4564852843d06af0344197932f053a4c7a1aac60723761bf41a083c10e8e0d9c8ab8ecb087a09da1a0c6fd0c0e) (ReplayFast.packedGroup 6 0x223c26643d3806200ec63643a38b4616842ce842f0a5621fc4418843107a0f521bbce0b19ee37a401d828686d316842ce8c77087a50fa143d4532bf105e60558035013e118422d8ccf197a330cafc88552346211441b91db195e21d42738cc681571014055809f07da17e401a83f102f20fdc01e8287081d05e601a83f10156027c1f68179082a476c143c837234657e422f83d282f300d457483f08157027c1f6803507e2100420284cd112220f4a0a91db07ee2ba420a4035806a027c1f680ab08021cb41d18404815700d404f83ed01560f0c0bc84df072d05e62fc8405006e103c41e88830b421674295843d080502ae20280372bf900d604f81790bf200d401b95fd081e0ddc41e8891099a02ac6f3845b1c0102ae01a809f02f217e41bb80ab050e116c2738cec850f00dc2fc840f107a224426688410ff620dc8d08cfb050e479c23883071b4a35ec90587d306d249a46b14287a562349a055c09f02f200d401b85f9081e20f444884cd110620dc421837707ae37b4055828687af042c2bd83d70b7227021ebc5a30b3e167462582f5895e12c462e82d514e50a1e2d0859d1c12328421e852a815701e422d8dd907b6328201ac035013e05e46d98287006a36cc0bc807d013e168c2d082f51b861cb42668891115a23846ad83d712ba02ac22884cf18910f5e1eb845107c3133c4cc43d780f6192c2cf85a10b3a4acc62a8c612536438a17ac03507c10a1e6de880907ad00d604f81790bf2168c31c91d910b2468c3e688a705ea344c143803505aa195217ac09f02f2168c8ec8855112213346e1844500fa167c2ce81f10b2a15ec2c38c6115a2312c39784af0962365462e82f514e62ce41458327171d0f8622d8db2809b168c2d0804c85eb193c0408a7482f3371c04f85ff006e0bd470583771bde05e46ee83e1194e380c21e886a82f3027c2d0859d085e50fc0bc43e18b46167c30a847b194e108c21e83df899e309a17ac09f0bfe0f7c6ee83e11c0601e41bb8dee80f3144423d8425133201e42de82f487c3027c43a8845107a11ba1efc09f08de20dc42183db194d0f5e22d8dc281ef116c0158db30b4603da1ead48108310ed641e817f0b1d0e8e2cf859d2b3e11ba1bbc3d511c5036e16882bb16e9027e70b8cab076a0f8404f8df104760f7a04fcdcb013e57e48d18837056a32aa04fcdcb07c20f5c6988cab0c0e08241da85a30bf600c421e8e0d151e036c12b808f013e37c431c95f92346229c07b8cd108c238542f992ff1b5503de04785e8813f185431386f50e02145407b85a30b3a11ec301833308460ddc007854f0a2214d41d186a31656027c26d43ebabf2467c0ea43e19bc20f846e5843119550f861f08caa87d300dc20543e18b4616840258419108620dc15a8dca87bf47c46a943db8b461684025843108310f5e1208caa87ab468c41b94d4879f2144afc41abaa4640aa09cc139035506a60d48296863f230c8d48a0a860b24fc18f8041060a065a18fc3070fc9079629181e503c627fa030c061063d0166030805880ab018402a43b180c21c421d7c06114fd0e9e0308516833b01840ce43a580c22a121d1c0610cf50e6e03083a2820f0184083439580c2254a1c4c0610edd0e0e0308926870301841f5412b80c204aa082c06102090dfe030894c86fb0184535437380c2275a1b2c061085108d6030823486af018428f435580c229e2080c06102010d0603089da86670184328432f80c20eba196c0610a09040e0308102865701843a2432380c22612094c06102510c3e030892884e30184138430380c21f9a180c06107e50bd603086fe85db018435a42eb80c21b92172c0610d350b86030869085bf018430e42d380c21832165c0610c150b2603085b2856701842d542ad80c215fa153c0610a150a7e03084c885070184255427980c211b213bc061059503e603080f884df018416441e180c20782136c0610f361c5c2cd40f5895e03d212fd395099e157a110c25f044204543d091c32b8a4e8c13b826d0ad22d741a2826f25221b5c167427785760882136c36304d909be15d8b6d16e22dd43658b6e844312f4ae287a1148a4e8c137826d142e1c141b185691476088483d843d20e909be25e95c50f42285c9d1826d06c615a451d82211cc509b641c8269a522003c581425f897a1e848e18115049b093449c86b6849b1adc2508c14829b018415286b4817b0c4c02040b5a51a0d8c05e80b528b61bec0a840b5829a02d40ff824d00c200949468e1d017a1c041b186d50f6a189412f94590bea164440f81270d2219248d4425f80c2230c2bf414d816a07fc1b186d515c2093205ec0b503fe1b5401287b5118621a412640b5a86a04c41b180b5029a25241e888c3126502d60988e1d251a0d8c01283c9078e1e642cc81ef017a074402780b50ee6097cada40b580c21e6436a87b50b4e13fc1538749016a19c434d88f0817b01843cc89d7017a2b8a12fc06112b2249a126c02524f5092616882d3141e12f45a2423995aa08c210bc245047238c2103c301060601020ecc061169107363b8871c838f00440e341cb80c207bc48e41c7803e115200bc131002d06d62b681cc831700fca5740ad80c2166a04dc0ad0d761c5c38984dc81070694041809a830311740fe4175804a241402e89c6826f01741b3409186361cbc04841138d16)))) (q (q (q (ReplayFast.packedGroup 6 0x26295859f0b4221fc441886d107a13142e6840c800f50fc677400595d2011a000c005000236fc0358c888003011c004845d000a00044238853000e10bc70595f91bd1001e4218837000e211c42985a30b3e1fe42e58446800f37bc2fd84068003011c004845d000a168c2cf85a107b632742178419082e001c00085c9081a20dc8d18449192100260028405072e0fb42fd83a2800b00d42708009000a011c01a94cd1c06351c026884710a657e422e8de680a3138401a4009806a001427083c2800b002400280351b7e01442778ce480a300240028dbf2be221bc3d8804d1a7e533401a400b88c2011a004c0050b421674004886f110214ac21b8c888013001402385a30b3e168426384c5001600242e985d1083a211c42983fd07fe1012002c5a30b3e168403c842f0102131c262800500a102062d185a110de21143d8883d082e10642e4948080f301e441b884310da0f6caf8808080f3167c2d08079098e131400285cd081d020664e83db18da13bc01a407990de1ec402683db006a3274a668c7880a300242e681610831011e04080b708b60144023807902de014405b84b9097612b402394a30b46168410e4079816e014425c84bb095a011ca5185a30b3e304c62682d714c5011e05580470b3e16740ac80f7017205fc2b8888d112221b441e95f124be020405b8ddd00f2380a05cc051016e020405c8ce908f614bc0b840f78156011c05c803502d233fc92f80f7106d05a60558047006e168c2cf85a10b3a05fc2b8888d1126224442187dd107a53542e494830839056605c8cfb008e02ac01a84e11c0257c4422883d24be384207bc843009a533466c408188ce161c028c59f0b3a01442d18c4b05ea02da028c57b02b212f433e8051017202dc02380ab0b46167c2d0859d095e2b3c532808101ee05a492f87b7106e174c43684c519e605fc700416982b202dc25783e082b300940ac40f7817203dc0554159816e119c22884c081ef33fc0bf8e1080a3165405b815909621ed405c8035189e119c23d820108a6014407b851c80a3167c05b8159096216742288a73095e3174100847f017206cc1c581770156011c01b80350d4a01443b187610eba06fc3ac8521061e059c601853118be1b9c46088c9103a22d41b686810586206c31d891282b305642cf859d0b46312c05c80b708b627da0acc59f0b3a168c625858308cd02e605c84bf006903de3028660817303dc05b803509d213bc0b4824302b211ec05c4159816e03dc01a84e909de05a4121807f0b5e05620b7c16f0ed2097a121c201294602dc2d185a1095a12ec10ecc4714c20b5c60842018b3e16842ce899908a231520b4c0b7040205a410e84511331087625c80b6840302dc25c84bd0f6a00d427784e901ee02dc2d1859f0b3a12bc62584d50c0a136430a83a682d3168c2cf85a10b3a31542598c4281ef116c05bc035016e10542788468816f02ac02380370b3e16741f680b708020ed445f40b7806a02dc27283c2816f02ac02395f1108a20f492f83ec808f03dc0b480ab0486011c44888451b8610142d1859d1b8e08046ca8c8901a2090468980b7097a12bc25c8a64816f00d4202821d016e36ba10ec2090c0a180c30a847b0846003c31386d3043a1be4145833314de09da05bc437057e36fa023c0350c0a10144248855115a238c6d983691ab60ddc30b91f124fe36bc3498dc7006a181420280470d66277411b4047811e168c2d08047083a32242e785c90482195405b8d1286ef34fc11d8c8886d3019c3e4808f1056322215fc03509de138467295f11b79097e3b3825e8487119c07bc0f71b8d08de302868504f2080e056862c81ef02ac64480f7080907d661984ad184905a60bc8ce5015605a40fa82371b8507d620285a30b3e07d42568577184d07d62cf859d0af630da0b4c203080a05e42d1859f057e07d40d6816904850afe0bc859f0b3a27dc61b4243895a309a11bc17f0b46167c2ce8ac51592171456342018b3e16740c187330ae505e6644803504824ba468940ab997a08042d0859d015614ac441883d19de32c40bc92b1195d02ae0558201999200d40bc84ef195d05e66678cbd007600d42d0859d117e20dc41e886d110657c466384e1199214ac65e80ab887a31a204fc59f0b3a00ec2fd95a080d716842ce8437213a168c2d095ec806b05e401a83f900620f5c012823715d21084055845d048601ac70882871bd901ae04f85ff081e20f444888372346167c2ce83d50ade37bc6c7873100d636a46b3828f040108de0bc803507f200c41eb80250156027c2cf859d081210a41b483f3234621b4212887508ba0fc48ed8def06ee3844701883d00d60afc4488d671a9a15c40bb8815046e34b2214c03507f200c404f85ff0e41109604f8dd907aa3772210c09f1a4e0f546964409813e33ec1ea8cfe806b05e405580350812027a1fcc179015600d404f83f9081332f46e38dc3094e0ffe22e8db287f30ffc0bc80ab081238442108cfb15d2349c01e83f8884305e470880ab00760fe614383f88813027c204803b0841102620483fe88430f546534409994e027c1ea803d18da2ba463943ff806a31a21fcc45d1bd90f562ff83d487ef11746f443f388620f6c8fd877487e3027c2ff840f107a22440558287099a38046f68dd900f238221ebc09f0bfe00d46678ccb07ab) (ReplayFast.packedGroup 6 0x17c4d7808708222bf44098b13000e51520c6c08f008a49ec0c684b9162d063604789ff031a017c106418d808a1244047852303ca2c6c10689af0822001ca8994550d86299a07bc4b9006903160478249163902060478c0505a22c6a022d55b24f6020446387a704be243412182b71186023c31688f90c0e4e7c4da92410916059402b80f708be14cc8ea81c309ce011406240f7a4f6231c3d38081011e556c47c80cb064e49049cf824304be18b430280f7031a0f8a12fc08f05b223e2121d27b2b8a556a040d27b2ab657140408243069249ec04788c70f4e097c58d89ff162e07aca2a85331625097e04782d1006a28340f694550a662812040c24323760d1493d890d1186556c06e825f0a3a015c911861f118e1e7c15b808f284e098404084e907a2235a130c41f07a20bfa12fd1bb04be49ec46387a71609097e4d09040848720e493d955b2b8a2a8211cc03300360bca10bc2171c6e087611d8f58841f1bcc19980048403181c11c41fd83fa02f41c341fd9c8e530c71741f585560a2c99d4129825210ec4e940b7816e119a0dfc63d05c106ce01287b51486185457340db81b6240a0cec08f0ef9060697386050f361fca0bfd43500ba18ba0bcc751098105c654894f3052d05be0b887a1097a1ed4341817902de48ac12b81d90dee09ac251416f8c4607643b8816f016a250a0bcc171097a0174aad41718f4212f43da80a90c461a0c0b8800506ae1bcc3d0841b054e179c0bf417182e21a0c04b80a908ba11842f3817903021b5437b8193a4ee095a0c0c7a1097a1ed43128623122e09bc434934f02ff0a5402e83ca82f3179c3d084bd0f6a1894311891702f221a4383817f052a2cc41b083ca82ff12f43da87a104de09542fa869d09e505e631284bd0f6a1aa412a828082e31a0c382880f05c1049e115812709f905be3d084bd0f6a19bc8d48869094505863d0825702c2015c3b8832e82d30b1c13041618c4a1e8412b870702b30bb456d40c5897a1ed425780c4826b007ca444129a29e451c21a8eb0822f028c02240d781ae2b7205ec311017901b646c806c81ef12bc23440e18972243205cc5ff081d02de8e288cc81570b44590409fa4f623441288294803f027c00f87471391027e302809f00a20cf419a8498813f230c00f83bb28b6142200fc0250d7e083c34b873d0e861d1c0558467003e027c23480b90b2202da05cc7470156119c3a1801f041e1cf402883350d2e027c05c846904ae02da00fc0ab0e8e11a42338697230234d417888ab07760dbc1db801f08fa0144070847f095e0c7a070c467003e11f422c85e3025102ae055836f01c21d0c39e8697041e1afc2c880ad03021a1a070c00b01560eec394869705e20edc3a1873d01c20cf424f40e187760edc1b785b081731d0c39e820f09fe0cf419982b0816f581426040ab80161a5c17980ab08ba1ca414787430e7a02dc35f80ad03f902de005869705e602ac22e8729051e0bbc09a801b119e1d0c39e820f0c0a02b44aa854f00a21c542f782e503f61302055c69705e61d1c23187432bd2007c43987430e7a1afc35d82ca813f17bc229894a80f312f43da85908017002c2aa8025248a230c93d879f0d0e08dc2cb8555004a1e7c4c4800b0d7e4914aad811f0f6a1cf42c481b30c2e01e2040c13f022d01e6a5b8baf03ae045c49b400180021fa2035c0011149016600087ec80a31d0c39e826e809b246c2ea4007921e001c05a80e08017047c047800b0aaa0094922927b0a020e2c3da916b009a18f42cb955e809b49ec3cf88c7092200d4487804d0aca16949a8404da44e00d61688a0880171554012879f1186491493d8501077a0e2c3da916b162e27fc584800b05b6482c16982eb0b0a2c5446391c10922208c44f8035008f18f42d3403583d6243c58d945524e62c4c290861f24b1002e9228555004a49ec8dd94271186556c28083bd001600d40c995d10faa075c2ed86d50be100d692285550a02009493d88c3284e1e7c8dd955b00161ed41de8223006a243c1828339054e07bc02c89df130e083201ac63d065d002e0708305033a0d9a003caed121e0d4405a8aea800b1814159854e800300d430280010c2a001403586fb080a189c028800b0099001600380051c1600d430280010c2a011c31580350df2001c00283970cfa12f434187b5046e0acc2fa8647011e0fac6f440478002001c00283970c2a00d430280470c4e19f404783eb07ed013634284bd0f6a000430a80350c0a011c2d1859f0b3a117425c91c50ab6312a002c001006a18544e14001806a000402383991b5e37740408d1728a200146cd8ce900f20132040c001000e375401a808109c23742040c001000e37546d78035282a20dc43695f109de33a203cc733013d01ae6df8007806a001c37e806b0c2a4c1a003c007021621c2035c001191a0004003806b007616842ce843d0a56220c41e840d0bf63772035c0011b5e185401a8605000e042c29088f702a100260fc887a800f001c6728179000f00d400384e9001101362308dd8801331b421e8009000e168c2cf83df000233a420a847b19da33fc1e782b4801310542d185a10b3a07d2003c00719e60f4c636843d0011001e0268007087a100c01e804708ba32441438ca6800f01342d0859d000d00262d0859d001101362d0859d000a34846398031087a)) (q (ReplayFast.packedGroup 6 0x3c57b424988ae0ac2088c539022254fa020c30500820c4c1244259823e0962028c6fb138624c4309861100a10ab629293a7253e0b32153c88902e9068e14a81a3052d0a4e3cb899e836714cc0d9428d801e0c3213ac03704e9070e303929c8047008c0e142878bb21b62142c5211151041e3828106807700ec858427584ea1932140c605075d09de3378b3084e72264586426185261fc212fc20b0ec9092e012806c84930bf418a8f40808301040cb82fb0609090e57c8256846f0efc3ab423586ce07ec5a3422f8792002c1e3421d8d0608da10bc6450c920a7a10ac33705460782106c6b30b190826012940683ef0a7c33694bc83e31dc44a483830685063e00382510149061e14b80068223044429c417da3d6067205ace8704ae185c0038265016a38847498187051e0a3462c8e851c8e063c0be8617260e0534052418f9d0e00f433e8e950e5e47fc14241879cd6001c05a8e210c763a1c2fd826504ae185c33e9403115e20fc0c7817d1d2a476ca0a8187005d063e132867d01be33bc53d818795d2391a0bec9c3260e00ac0b78970816b19f405a8e6b04ca3a1c01b87371d2502d674382570cfa061c303828b1d0a3a4c0be8683071a0bb474a80b50fb105f60c3828b1d0a316425e807d24ca05f44f682b913ce09449b4838e830f01f414d826504ae01f40c7805d030d063e7498e87006e19f4a1b8e8a830f063430b84bd00f6192c0f89277133a24140c38605031d07c6325807b097a1ed433782510796218c3cd84af08b600141a6417d85163a140be92b1005d011614981210b7e046402241ed8ed6452a0f2c5e50bba08b41ba41cd8f0e4ec439a4101aaba04020dac22b089a0d9a0c1c25715a9007e00f853c82c3181c0ad413b826253ba024c141033e2af2015ce8f10ce00ac548823b20d500ae43390f10062023c015867d02c248848848049211d00ae433808f221204bc78a8907036a43e487881cd211e0a2c87286150056092c0f2941f011244040c1927f220e04ec22d846b220619fc2b041e580561f3442081610815076609d927e839b00ac32693e90cfa1f0c8d08a911b0641aa0dac04b120e43c421884d682c33a3c12590f1087610c40da910321f21a0c0b0838c836b092c2188ad521f1063e5578e46831b185c930418b831e06640f04123807a048a01cc03b0072547a094c12922c506260f7811f075505fe1cd872305a505a6627928082c70a6c003402194ba297c52c8a45004227ba0a9c28f000d0546139821482230c4c17c40e9881e4fd441b884101d21f740888041292a3d0208dc7050069020e900871704f501161d885de808702a414b4017897a020c34287a9008a005c04187a9008600d41e6404381061e6c3d4866f002e255c0a89255231a25fc1d281ef07964ac40d2897c802f19bc9cc84bd0f6a005c0418769245a1e6c3d4895702a225fc02180fd031626da07bc957055d034e06185bf1531020e04180351541020e01a80e512ae463430b926102a607bc36487af0cde04bc4bf805d01a64714a908083053603dc22d81f1079503de09780d3006a039402e89570d9219bc4bf918d0c2e49840a981ef238a5484041829b04f60b041e54083825e099401a828f0cb22404041810f0bc21e3a072c6050719034e33782ad01a604bc4ab815112fe4fb2069c257025e19bc19d833d04de034c12889490529034e1c18150806b19bc25e87b50f42188c31295c502de034c0ef80350daa169c4348ae10c921b249158b110d620a5c09740d3a86a001c25e87b50cde0a7c37b8869065a57140b787a101a64d0432485f507960a6c958832281a719bc14f95c502de12f43da80d32732046c07286490d9207440e480c302c5039625e87b50cde1bf43d085f5059213da069c66f053e188c3d084bd0f6a2cc432485f5023e0c8a062c235045d00d631286230cde12f43da8b3106ae03943188255006902064589402805f3e0c7c88081005e3e2406284611da1031601b8081005e3e24062867d011e116ca1b8f86818b38dc1208f4315220872046c17f153902067c18f91011a3b4404080b5968222ba040c0811f2202342338f8f005e3e24303808f0412085c1c68a910c2e1e8433e8683041e143c0204081810238da046c08d0bce3d0a046c2411c6d00be0178f82810f00943da402f805e3e42040c2411e8500be33f8e37005e3d8c0408ed1048248847a1402f9c6e023c018802f1f21020671b80d3087600dc0408f851f2214ec11d846b2a423d62040cf911c6e012c069843b09ad001e00394350c5e0174003c02511860adcaad927b008a001c3cf80812692021c00282370c2e1c64ae84087800e1e7c00581f70b26001a040c0070f3e49ecaad82b71186002c31286230c7a011c1388279128a212c0c44007a4f6556c15b88c3000e02d401ac7a10c4a188c0ec8b31039a19240b44007811e001c01a8131010e023c04080c505a2023450285330fd6475450384c307ca4e84291408d811e0634362808f22d6083429181e50a4e54f201ac08f010e1e34022849106a606d407b8081018a0b44502808d006a45ac106852303ca149c307408d83da02320c6c03506b2509a07bc08f06a6021c022927b011e063407b41b5811e0b444fd418d8a660114248808f018a06d4291811f0905021e0478b1b031a083404789ff22d62c5c0f580450922) (ReplayFast.packedGroup 6 0x284a0340e58f36181415a84bd0f6a18f413c409d813a12f43da879b0d0e19a433582b1013a1e6c5978686813b039404e810104ae03ee3cd80fb0582011c3418007026e04c409782970b2609ea07dc04726921a0c25e87b50f360a04082800504ae001c07d826d05322574233412fa6924a449b08013050d040604e80e5003b12e400e810501f6095a00ec4af08c2011c34184bd0f3619643a4929b003a0aac12b8007078225a40ae8149020102760038047254a181c04e829701ca185c4e1879b095e0b043d2409d81ca185c4e1809d008e4a9430385210d06124425e87b50f361c9c03e8461097212bc22e80a7012e196490082c1253654841c5828f07822aac2be812f0692051ca6b898700b62c3c9a88791078a4c3c5dc412f8baa1b340f8886481cb011c25e87b50d0604ec072812f254a181400384bd0f6a1e6c23084af014e025c160929b2a421bb426e412f800e04bc023815f043a1cf4036415f81ca0ea434180e5051e0aac04e8047025e04dc09e84bd0f6a04ec3cd846105821372097c257008e2a8400b9433206608fc3fa40e5808e4d2407280171542057c997812f00320b8a0afc25701cb011c9a484bd0f6a1e6c03680e523764a4430383c100264a94101815d09110396072800702ab0a5c2c9808281cb011c10e873d00da0394023c683097a1ed43cd8047037e00d41968192827717942f585dd04e234a2091c6c7122904660478e26817b0d240fe80bd03560c547a484311e8d03c600286f9260d03ae26580a481d318540ec40e1891a117424740d38a7e03844bf80c701a5038633989790cee19d206bc00f0032088c30040cd8cbe1e5442e4093853607b4450406d826e024c03687730ab901b692481fb026e01b43e284bd000e033414a81310be2181406b815f10320ce44d18433132a051c0e7890481af04c40708346819b01b49a484bd0f6a181c03992a524921222036cd29026e001c036929100e6179c9b080130f4e02b445982f280db4d240039327052a1eb419a80fb007201b413186850d062cdc1cd4093812601cc003829b01f634a4973829500724d249f584bd019a1dc419a8385039e07149ac8904819b01cc003829b00da1a0c14a803926924fac3428b37012603ec69492e7073601740e780c9897a2412049c073000e0a6c03680fb1a524b9c14a803926924fac993845d08c24c6402e814706ce137440986df012501b601c8073000e4c9c14a829b26924fac486806d012601740a38231031d024e09084bd0f6a1854a19805d0af2050c08c896906f20dfa036c0fb1a524b9c0398007052a0a6c01c934927d6024c30a82a700da073c1bc84bd0f6a017409d8367031e0b9c05480a7073e0dfc1ee814908721e8a036c2a7097a01b433688a11209024e07d8d2925ce01cc01c82a700e6001c14d80a900ba03ec0398007052a0a6c01c934927d612f406b408b8bd60ba41314073a522004400785e70072001c03987050532085c13182bf0d0619b4a5e82310532098c02e818e80e74a4400985e700720a2430392b101f6001c25e87b5269234a49b086c10c261854039809306ce12242a48299019a022c06480d7873e0fbc0c740c9920a063c09483ef06361ee406b8e3a812700e4039860711d901ce9b0861326924a4400885e70512181c00386850532080c131837b00ba25a201cc0fb000e12f43da866f0236024c342934900724a4430393610bce004c95282030c260a6499d817f091100e602e80c9028e03240498123000e0a6c11e829504a2046c07d826501e2118405380730c3603ac27c8109039e0d9c0d28325017e055401c80e880e7001c14a8251023634a49a4866f097a1ed415182df06ce4e6419c80730e4a268a078d215000d0326003812301260a6c2a2800701260a6c08d8123024211845618abb06cd024e04981650a66024c920800702360b649b0829b0f5e4d1c0b289b501920c9c48681230cde037428d845f01522544a9482148127001c3d79347023634a425e87b5012603c40e3918d0372031c14281b081e35734486866f01ba024c28e80070f5e4d1c2268123023603ec30b92a529ae4d84118816d13c214dc0788119039d05b608d80070c2e4d8414d8b3b0369024eae6817301f6046c33780dd0246113400387af268e185c9b08295054605b414d92a529ae14841a484bd0f6a06d40a39399039e024c596848682db185c9b092a529ae14841a484bd0f6a004c00d82df0396051c0b681cf034a0fbc23a4173800e1ebc9a3811b1a52113409180fb097a46340c081b9034a0d14534824d00da05cc16886a7117a297a0dcd29114da2a2a0c0c0a9056d048e07d8605023623ea07dc1f5000e1f8c69481810d0612449a4879b00161c9c1328349097a0a6c14a82610cb2118429086a50c0a051c983821d254a09b438c93eb26760b0c25e867d01f605540918a35275e251c0a082c7113623140dc8ac126a20b444f542c78b6e11cc3c88ac08587016c0dc88cb113e2c3c0a09560830312f43da8181139507d600387e31a521e6c948860726c2179c008801300f2080c952861305321c649a782d303ea24ea130c0070fc634a49a4879b097a1ed414d82950cb2029c302930700f2080c952861305021c649f5826126760d9c3ea810901fa13d215fc4bd0f6a1bdc43442b7818e030c0e8833e856b1cf410141138226))) (q (q (ReplayFast.packedGroup 6 0xa643e284b681eb001c30395c501ca0e3202ac05501e3007c017801704d101560038605097a1ed40c3829b00aa1a5c09a83550be901564868054807738a401d82411dd500ee714803b04763be201dcf2501e24ac476b801f1e624a4400781132b963c1c192803a81e33c441228e2881d703d431740a5823e05a2046c43d003900860f7830f06c90076012808d00ba023400380a500420074072c11b1a5201b49b086070516086200ec08d014a0084072801d01d605240a3866f000e1ed408d8367273203b408b863f042a010a076c007231a07443ef401d800e4da402380ed003a03ea075c02101ca051c04680a50cde0a74003867d011e046c017934906ce081403689d10796531c147832724560cc4048808504fa30a423b8459135a09044e740e5811a029401a80e5011a01b401040e5814a023401a802101ca4c2c9d040e5814a023401a80210cde001c3da8367273203ac072809b038e22a48c640eb811a0294337803500420d9c9cc80070f6a27441e594c7115225fa010c08d04ae0234052932b01d614fc2f080eb011a001c05280ed0a421ed4010825f023e07bc12c881f25160c0c364828b15690086243802105a24dac60640eda54a00bc02b40eb814a005c04640238a66008a073c27b052d038e017904681ab124447a40cfaa9a080205ac9d107a1028608f88fc809709040478839068a38ec00f92771d860c9419887bb137e39f2004c04b0012028492080b52046181c54895c502b50326090891a8143002475595210141019ea1980d480970324755804b21da039c0ba404b8012181c1a49433030500364e689a480133aac89f804b0192038c1fd8025000e023c94885e72562002400780291e4a3e8c8a780d101ce23cc11d90750226572c86180cf01da201c00687cb00ce4254145825b0111039e004914f25623e8c18490c302260282071d0ed048a3aaa067c32506621db486140c9a04602d61208eaa814308ec83a409184a2258a041c0c910b502069c486170a0e020c1414069949a081c0cb831b1ee501861a083ca80ab007c0178257002e00ca00fc6fd003e18ba028c7910dd24a7c2da401f8dfa014400f806c80a3017437e8367026218142f840098dfa00bc9588009046a213c028805524a61d1c0394055909e181437e800906ce04c49e8801300a2018401792b117b2003c8dd80250f6a17ac0f2806d0cde521a028c605005e4ac437e8ab1109e00241b38051044e06ca028c6fd0c0a213c01792b1156249749e88013004a1ed4a45826d04924c0a004c02f25622f6437e800900ba112c0fc80552b2a56e496b839d0fee040a01bc2bb13d900be37d86050c5e0e3437d805100d900ae0178037005601a2017c081005e00dc7108e9301221fd430286150c5a18ac341815904ad00be7498037005d020601b84eb1d2600be017846680d311a401bc605000e02a405380b52522033a017ce211d0e116c04080370c0a00bc0ee80a10fe900de22e8e21010200dc2fd8e6b01c601a472d40e38c0a082c30b818d01c6153c34b80f10c0a1de4461829706862442071c6050c8e190c13c81c311a5020601b86050bf619f434280b504ae1a0c15981770c2e023c040927f1cd500be7498605005e1a1412b8683023a0e3430b820e805f181401780cf8d6624aa017c08f1d223a1c1f488410f9a18141c692e9286a00bc54e80cf11c9028623d80e881233a1c1f4883b23d621043e68837234600dc22d8e8b23b211ac047941f03aa033c33e94f68057038c9328e8d005619fc749402b81423884743808f1d2a00ac01795011c8e0244749402b805602d412b8007031a069c1ca819b03220a64151837c80573a1c52d843909da00aa048ce8704ea39ac01780a11d2a0244ae78e8481433a1c2758595005602d421c8a5a8137185c3168083aab20f04062805724ee0d8c317809d0149015e041809b018a55641e086070aaa0994193829701ce03ac080805701422a72080c0a1098103ae06282650aaa55641e0809b0106181c14b80e70c5e1e64aa68339257a46a41958ae481cf088c19c868b06920e2c303820b0f360274337826f298e0cac38b87270b7e58142d2847508ee021413e81b71851020e062809b0672556414782a50656020c06283630c5d026eaac80c507820d9c8c582cf0dee1c1407382a50656026a073c0c52b96006c007955907820d9c3cc81bd0bbd031607380c50c0e0552073c0c50f360634aac80eb0bba0a3c073868315561184900929b03e204041a140e7a6d2243411c932e818b5564317879901d6185c2aa80e7293e4a6caaf87070e2e0414ae580c50036051409541058c5e06340f88b330203482c27c40e7aab218bc3cc873f020200940734101a31612042d340e78202556431780e7078205e402b8a9c820318bc0c681fb234d03ae1dd8101124625ec075410187761d3c3038d3700ad039e2ee8799265e49dcaf1801b05e61c641dd874a80af0274317879901ce2be48c5805709020cbc38c94cf0c5d039e04e8a91020a040400d809d046218bc37a954d01e62a441dd80e705e600cc09480a1241104a61e0809d280d040604e8a9101e608c4aa6932f020a0eec073939f078204bc080817081cf04a429680e706260c74a2c802e825f18bc37a89c505c20cac38b8469298e5302082c09d04625534094852d07de0c6414d8c510203) (ReplayFast.packedGroup 6 0x4c9c14a814d15120c2c48089b90d9e048406b891a808f003c5484035801e03ca010c6d516210046079820c801f50d40088021001e1e840398047006a1894311868305c203a4003816f052e095c1518253053627440c68341016d003e03986830022008401a86250dea095c10d800f0026572c1c4818d1665008600880730d061e8401085a70325008634186250c461e843b880f504d2049c495401180e605bc3418047286a001c382811b053e0afc00883cb00420a5c958929103de497499b402180e6011c34182bf000e05bc08d829f002250d41e580830c4a188c07486f7003e1c1400e87a12b9e51ac1cd81d3003201d411681b101420084aec401185320a6c008934e80e71e8400487af23860074a1a822105720b440398493022a01da026c2a92352055c3bc804c80230044948404b83d2012a06ac2310039009601280d481a7009445c4067804a019a01bc025006d021e04380d282ab021c18b4151804a29a20a4c025085501260128048813f009404f4127810e049a06dc02501b500160438004828f021c12c4145810e2642086c025021904ee012824c826b009412e412f804a2bfa095c0250acd04a601289f4824b0094139411d804a26f2089c025072104460438380821f00943684105804a271a081c025137503f6012821281f7021c3c440f5810e09aa078c025033d03a604385ba81c7021c32040df810e16fa067c025142903060128a2a817f009452040bb804a28fa05cc0870a9d02660128a1e812700944f3408b804a284a044c025142101ee0128a2680f3009450b4077804a2882039c025143501be0128a4680d700945384065804a29d2031c025143901860128a2480ab00944f9404b804a27c201ec025147900ee0128a22806700945284031804a294a001c0251495000674b800300020a540034001803a00040c280311d4e00bc00f86050df20d54087861503bd00c60018001003a023c724803d0dc608fc7428705021e093c73b922304663972000c0031c920004317867d1d4a023c003829b1d2e00f422e94371d35000e00092912562003c0098e97017e000c34184af097249e400e8073021e2a8401786f51d4e0e24a058e7680074ac405f80250c5e07fc001802f0e0a3a9c7428315280d000e303862b0c2a043c00e4001803a00040188e4900063a14303803b04ae2434418803280772a4455c40038bce03ec0674001806239249588e9d1d2e00040178ea108720072000ce97157e00ec025845f1d2e2afc75380bf1d4a3a748ed804b088a21043e6803b0aca00c47248607190a06147118267011e19fca368a3701125004736806500c605ec319863700c20004445889500063a7c350854d125e01542f786152b7d01867528ea7017e3a7474b91db107647ac01d8abf106e012c047867f0cae1caca0086370c6a18cc7118267146e0194222886d0aca00c47248607190a049402a8e9f0ef64744286854b110e01aa02ac6a1021224bc26f89772665012e7528e9d1d2e0b1474d403b9d2e3a9474e8ea30062392455f88bf107647ac234808f0cfe067439b8ea70f0639b2018ce9d1d2e00f4752823f1d0a007c75380311d4602e40be883a806300c474b8e9d1d4a117c74d803d058900c61088162805b027400e402982620daa00ac4b9001100360378077052d002600680290012001c25e93a3121a20e41a280150c2e08ac19888d701262412014c01f01e220e200ac433007100362f38007002a0a6c004c00704ca19f403c800d005a015401490452086393c82389250a1e22bc41f80b9001100a6014802d805a00c41208ec0806300240168007051e00c41208e70806300f401d402d8012001c147800d00f2099433e904520863f842fd863b280622bc41f90450bf619f47278031116e0b740718328801b0034120804b005a38ec2768ebe8097001c025828f001a00b4132867d0a4201847608e3b1ce2002422f863b007a037c11981c11cc6139c569406184820032025c029001b00b403c8007097a3d34025806100aa061c232800d27ce0dbc4828111028e0ca400e404b80f200248228007051e117c0258fe080f3001c1488014809718ec00382650cfa11941488e4f207200c403c403b800e099433e8736805b042c00382650cfa00ec148828f005a117c004804b208a40e47f08fdf00f326b406f829d017650cc296404b8012001c132867d2a0209047608ec31ce2007c015831102a100ee00a803b208a00a60148008807700548be800900aa0054030803b0216001c13284bd0cfa00a423287b70e6e18cc7f089cd00f62674a4c8904805300a400a8061009500a6014805504823b0a014c015005201e49fa86a50116026469480150632030421e80e9028e2372074c0fd002a265c00340c1802a030474e945906de061a04cc08b00f20054030958d060e0d1493b8331048239f2045c015107101e600a8f2e80c300542268061000e4da414d829704ae11a415189d1031a0d02030c4690cde11343d7879b02c6061c06e8345000e0944151806080535714014927700f2095a014c02900f31c1431287a12386061c232801d01d208c2014c6d50c4a095c014932f0032006c1c48187011601e200ac0f5002a09a2014c257071a578c93b40158cfa005494891bb001e00a413293a3003a03ecae7809903ee058204cc0090e6e026207dd1bb00e6)) (q (ReplayFast.packedGroup 6 0x4645d3808f15da01f4000829d0cde09444bf8299018e030c1c581db1772215c04880c91c6500863c8800d00b5006e30280c480330064146400f823e0512001c0030017006c007819503de001c00580e50c1203b415181a88037006c08f95a7000d006e00d811f00ba07bc11780a9035a008409b870524b9008608f81ef189e4ce41b18d29130617c430380e68037047c0f78167035e0ee4003401382a2092c35380d2802303c40a0804b009100060008003801a18ba000c0010006003e006806c80170004001800d00da000c0068007159618a40f9800b0bce4ac409c82988017001c00192148003000415d80010572003c565800b005a00c2005c003000e051c00082b9001a003c019801101b6002c00780010572004406d80370e3e225c400800f1596000415c8003001a001c12b8067071a087c3038295048e0a84075806e8023003c3d68aca801f000c9e6400180060034007800100c2004c62c807906ba022462c807904d200b403d83a112f900060078003001a0044055801300360004041826906b6391c01583191d29006e02f801c80270034001806d001d00460368c58801f000c5659249001e2b5c03b400f801a040c5658003000e4f3411b95a906920d7c08e81050d4e003c01d80930116079c1d6856d0d8e014496b867f2275003e5658003000e0414ad4811d279a0d2411b800d0206004454b4003800605d2005c5290039000e0018189001e006c003800309a203f400782b90036001c00184d1001a0aec01986c5001604d41dc80bb06b61c34353838b22d600f405481cd0aca4ce4095400f800e000c1dc800b0036134400692bb01b60a4c00982d1015607ac09a8b6506b61a9c0dd8b5d001e049405482ad06422dca009c01b000e000c26883b92576036c005800d00f201ec067806106b206ec092800f0115000e00d802d00060aec168801b0026017454a401380060aec168801b001a004c02e8b788027006c02e835b00060aec168801b026a1a9c3c380130dd6036c3e2802f16de0074092805f092e104c22080408027006c00182d1026a0d6c01e80130249000e00d800d000e0084001806106b600d403d8787004a0ecc03c8b3d105e231402181230115010e006806106b601ec35380790f0e2cf441788c5105a22ec0598099008601040928c17005e1484375807680870034030807b0f0e04dc02087eb0249009603d8025079500d6016801a8007001c15c8003006a0ecc1dd8030806b006c02e802d0795000e15c801b001a000c02e80328007008401a87870d4e0d6c15c83d90036017407e86c50082232c460887d10be00f437580db0f8a1e9c037801d0cce0d2c02c84910e164ca42bb800280834e9c01ec527003900d6010801b00ba0d6c009c013005f29dc2ae40218036024c15c805d006d006e0038acb077e0f041d9811d0036008404982bd00a9008600681030d4e2b2c01282bd017e06ec01e835f017e0fd45418065004201aa012c6a7019e06ec045835f07ea2a0c03b80630043149435e401b801a040c353835b05aa0aec54b8b6903762d840f182bb05aa0034081878715960d7c00783f5171a2b5c2b682ac802b125c00a401381b6004682e801c801f14cc09e400d801e0034a1a8aca801b003408f800d001e0084a1a80110026009427d81a1000e006c129811701f5009601784f68037001c0d181a909f5004e00680210036001c009828b256200945ec82a8804b196c9d04013801a4ac42f38b008023007c00d400d8036007c003800f286a0094009800d13a20a2c3038010801b00340108a4e8027009400680210036001c14d829904aa1c0c9488607002600d449180dd0222041a01ac025000e003c006943504120a6412880210226000427b920b15b2023403440258036007ca1a800f04120034010801b004a13dc2f3802f8412027c3af402589f6001c047828f0522029c23084f7004a1d54614827d010a08a4a4c40258f0a042456f400d80360484a1a8021001e001c00680ff06c6050c09f839303c213a427395ff0dee4ac4012918b006a035422e89930201009692086ab15be527c12889d112a20404231400d824250d400d8007003e1bdc958800d0cf2490419380cb04a600d407780e0801b006c0a1801b00420d8c006861900490036010801b01aa04fc95886f7003e0484a1a8007005e03e40f0800d09e60554230803581022742017c0c3018e037a012d18b0c2a490421340218e0a006ea1a80210a7e006c4bc80f68043003c01086bb025d0086003801b038e00840178025018e037c54c40258042181400d800f021900863938021001e082400d9241000e03cc0128035039207ec15482af00fe0944acb83cb133500d6393801b1c3a008400782092482001c0798025010e05241e582ef05ed008629f8035003625e401082ae806b006c0078605005e0434010c1c903ae038c0a7401b801e2a44a1a801b001e280a00dc007006a0a5c0208121012e008400d85df0a7e25e2010c617009a572c06480208083001c01a82970086025c0204043801e001c06286b28083003c0038047041200d40218041052e0f2c05385ad2b96006c07982f08087010c0034035801e082402380070c2e094c12a825105460a3c01a80b900ae2744029804124160dcc0d084f880a704840c5819900a60c02023c00f000e07fc1048047013e) (q (ReplayFast.packedGroup 5 0x26c117400780ba000400780090006003455092a5000a006c00340098b2a0082002c0050169000e12b801d0012003c04e805d00060f42004c05d003a003409b80030262003c04e83cb129e005400b8009001a003c3d6800300220d241c580050276034c0a8824b00261e4c1f3882f105a231445d8225244a49c200ac09d001a001434280ad26c22744000400f801e00140b1400f801a01b455040058002003c0028015000e148400f86850d0612442f38349005a037400c838b08c202bc054828f097211740538a6f245609dc8d485df0662088c00e81c906e2017402284f9130e00ac26180248033003c00c8004802b001400f800f0d06000400a8019897200e200ac46109f62b0c01f80710bbd003e0078005002a1c14036400f800a00b49d1805d0006003c00a80050e0a04da00ac01d0462000400a80192a42054c1934019802a00048fe8006802f49040004015800a265401c8000801f0f4414783cb014e05ac55d8000800b003400080070cde531c0078005000e19bc12b801523520a3c016801d0cde095c00a897f00ba005c2998243034a09fa00ac1c903ae013c022881e800b001c04b805d000a037c1e6801900010016011805d003a095c2579521071a181c341861726921a1400280bd10160052011c257071a181c486801d014e025c011823f0a59008e57c8023004d003e051800e804b4d4425a40218016008404a80a48043002c1b5401580422ecc06087c5002a2ed2010cbbb00622f045d9810f0012009454f808f15da00a44b0867d12be04645d3802107160a64128800080432eec0188bc10f162ecc0878009095e2ed44b080c10cfa009454f895f02322e9c01980d1005e00840ed8835185a2ee2019c0c1177600c45e0878b1766043c00484af176a02c40128a9f0ada017c1a74031813a2eca014cbbb018200c45de8bb300be00a2018c67d041100ae5d9810f00560024104402b97662eec104838b00fa2a7c016816f0796016c29494851772117498c402980fa03040b784af00b62ed405891be804b000c08f81ef025a052a010cbbb0042043c09485b7113a1f3c060846b0162036403e8025177a01fc066844508c900965dd8021021e04a42db889b10f202740128a9f000607bc014811f02962e740998665176d0096060810f1776008409485b7113a1f3c05880d902ee19f40478aed00fa225c442895f12c22f0408c8ba7005e0004012866f12fe00ac99080c7018603240488bb8805f25845dd810f0cfa257c5e08119174e05dc0478aed00fa042c000802b8cde27444bf80e5103d00965dd80210182043c09485b7113a1f3c05880d9153e258433e895f1782) (ReplayFast.packedGroup 1 0x1a18bc003800d0006185c9b0801f0016017409b8339001e000433780050b16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30687 : (runProg 6 (evenMask 217) (s30687,get4 s30687 0) p30687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h68 h76 h84 h88 h90 h98 h100 h102 h106 h116 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30687 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,Z7227,(R u1 Z3 1)⟩,⟨(R u79 Z794 79),(R Z4789 u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5671 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z6659,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z261,Z3726,(R Z7393 u118 118),Z261⟩,⟨(R u24 Z1092 24),(R Z5074 u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2009,(R Z5982 u68 68),Z2009,Z2009⟩,⟨(R Z2880 u52 52),(R (R Z6816 u68 68) u118 118),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),Z4040,Z7662,(R u65 Z446 65)⟩,⟨Z1294,Z5344,Z1294,Z1294⟩,⟨Z2192,(R Z6164 u118 118),Z2192,Z2192⟩,⟨(R u116 Z3114 116),(R Z6944 u118 118),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z690,(R Z4418 u90 90),Z690,Z690⟩,⟨Z1494,(R Z5470 u100 100),Z1494,Z1494⟩,⟨(R u102 Z2382 102),Z6452,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3261 127),Z7107,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R Z7248 u98 98),(R u65 Z30 65)⟩,⟨(R u20 Z922 20),Z4809,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1809,Z5751,Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R Z6719 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3763,Z7478,(R u102 Z289 102)⟩,⟨Z1155,(R (R Z5105 u90 90) u100 100),Z1155,Z1155⟩,⟨Z2048,(R Z6015 u68 68),Z2048,Z2048⟩,⟨(R u113 Z2958 113),(R Z6834 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4266,Z7700,(R u106 (R u76 Z500 76) 106)⟩,⟨Z1310,(R Z5376 u100 100),Z1310,Z1310⟩,⟨Z2242,Z6211,Z2242,Z2242⟩,⟨(R u127 Z3165 127),(R Z6990 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z713,Z4512,Z713,Z713⟩,⟨Z1513,(R Z5517 u90 90),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6512,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7128 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,Z7273,(R u65 Z67 65)⟩,⟨(R u24 (R u20 Z982 20) 24),Z4846,(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R Z1843 u52 52),(R Z5788 u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u49 Z2719 49),(R Z6748 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3858,(R Z7588 u98 98),(R u79 Z335 79)⟩,⟨(R u24 Z1191 24),Z5146,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2081 u100 100),Z6068,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3013 u90 90),(R (R Z6867 u68 68) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4330 u100 100),(R Z7735 u98 98),(R u76 Z601 76)⟩,⟨Z1389,Z5413,Z1389,Z1389⟩,⟨(R u76 Z2287 76),(R Z6256 u98 98),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3215,Z7040,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z735 15),Z4628,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1541,(R Z5541 u90 90),Z1541,Z1541⟩,⟨Z2502,(R Z6552 u98 98),Z2502,Z2502⟩,⟨Z3359,(R Z7172 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3688,Z7328,(R Z163 u12 12)⟩,⟨Z1074,Z4877,Z1074,Z1074⟩,⟨(R u102 Z1965 102),Z5865,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2815 63),(R Z6770 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z401 u68 68),Z3881,Z7634,(R Z401 u68 68)⟩,⟨Z1259,Z5321,Z1259,Z1259⟩,⟨(R u106 Z2165 106),Z6124,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3068,Z6904,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z634 15),(R Z4379 u90 90),(R Z7780 u118 118),(R u15 Z634 15)⟩,⟨Z1427,Z5440,Z1427,Z1427⟩,⟨Z2345,Z6332,Z2345,Z2345⟩,⟨(R u63 Z3242 63),Z7069,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4724,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5581 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6599,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,Z7195,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3561,Z7234,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4795,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5713 u100 100),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2576 113),Z6675,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3739,Z7422,(R Z271 u38 38)⟩,⟨Z1096,Z5080,Z1096,Z1096⟩,⟨Z2025,(R (R Z5991 u68 68) u98 98),Z2025,Z2025⟩,⟨Z2912,(R Z6820 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),Z4140,(R Z7680 u118 118),(R u65 Z452 65)⟩,⟨Z1298,Z5352,Z1298,Z1298⟩,⟨Z2203,Z6184,Z2203,Z2203⟩,⟨Z3124,Z6966,Z3124,Z3124⟩⟩,⟨⟨Z695,Z4448,Z695,Z695⟩,⟨Z1499,Z5486,Z1499,Z1499⟩,⟨(R u106 Z2386 106),Z6472,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3266 63),Z7111,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R (R Z7255 u98 98) u118 118),Z35⟩,⟨(R Z964 u84 84),(R Z4813 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1815 u100 100),(R Z5764 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z6724 u68 68),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨(R u102 Z293 102),Z3811,(R Z7568 u98 98),(R u102 Z293 102)⟩,⟨(R Z1176 u88 88),(R Z5112 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2052 u38 38),(R (R Z6024 u68 68) u118 118),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2983,(R (R Z6839 u68 68) u98 98),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z529 15),(R Z4276 u100 100),Z7706,(R u15 Z529 15)⟩,⟨Z1362,(R Z5381 u100 100),Z1362,Z1362⟩,⟨Z2259,Z6220,Z2259,Z2259⟩,⟨Z3184,(R (R Z6999 u98 98) u118 118),Z3184,Z3184⟩⟩,⟨⟨Z717,Z4536,Z717,Z717⟩,⟨Z1517,(R (R Z5522 u90 90) u100 100),Z1517,Z1517⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6527 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7136 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R Z7281 u118 118),(R u1 Z91 1)⟩,⟨Z1025,Z4853,Z1025,Z1025⟩,⟨(R Z1893 u38 38),Z5827,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6753 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3862,(R Z7596 u98 98),(R u79 Z344 79)⟩,⟨(R u24 (R u20 Z1195 20) 24),(R Z5153 u100 100),(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨(R Z2107 u42 42),Z6083,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3031 63),(R Z6877 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z610 76),Z4348,(R Z7742 u98 98),(R u76 Z610 76)⟩,⟨Z1394,(R Z5418 u90 90),Z1394,Z1394⟩,⟨Z2318,Z6276,Z2318,Z2318⟩,⟨(R Z3224 u118 118),Z7044,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),Z4678,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1548 u90 90),(R (R Z5547 u90 90) u100 100),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2509 49),(R (R Z6564 u98 98) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3376,Z7177,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3694,Z7335,(R u1 Z201 1)⟩,⟨(R u24 Z1078 24),Z4881,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),(R Z5955 u68 68),(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u127 Z2834 127),(R (R Z6777 u68 68) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3886,Z7642,(R (R Z405 u68 68) u88 88)⟩,⟨Z1274,Z5326,Z1274,Z1274⟩,⟨(R u106 Z2172 106),Z6135,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3093 u52 52),Z6908,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4384 u90 90) u100 100),(R Z7789 u118 118),(R u79 Z648 79)⟩,⟨Z1447,Z5451,Z1447,Z1447⟩,⟨Z2352,Z6348,Z2352,Z2352⟩,⟨(R u127 Z3249 127),Z7076,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4754 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1644,(R Z5585 u90 90),Z1644,Z1644⟩,⟨(R u113 Z2533 113),Z6611,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,Z7201,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z7239,(R u65 Z20 65)⟩,⟨Z864,(R Z4799 u90 90),Z864,Z864⟩,⟨Z1765,Z5726,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6695 u118 118),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u102 Z277 102),Z3746,Z7433,(R u102 Z277 102)⟩,⟨Z1119,Z5087,Z1119,Z1119⟩,⟨Z2030,(R Z5999 u68 68),Z2030,Z2030⟩,⟨(R u113 Z2940 113),(R Z6825 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4172,(R Z7691 u98 98),(R (R Z483 u12 12) u42 42)⟩,⟨Z1302,Z5365,Z1302,Z1302⟩,⟨Z2217,Z6192,Z2217,Z2217⟩,⟨(R u63 Z3140 63),Z6975,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,Z4464,Z704,Z704⟩,⟨Z1504,Z5503,Z1504,Z1504⟩,⟨Z2390,(R Z6488 u118 118),Z2390,Z2390⟩,⟨(R u63 Z3270 63),(R Z7116 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,Z7259,(R u1 Z39 1)⟩,⟨Z969,(R Z4820 u90 90),Z969,Z969⟩,⟨Z1822,(R Z5774 u100 100),Z1822,Z1822⟩,⟨(R u116 (R (R Z2699 u84 84) u100 100) 116),(R Z6732 u68 68),(R u116 (R (R Z2699 u84 84) u100 100) 116),(R u116 (R (R Z2699 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3817,Z7573,(R u15 Z309 15)⟩,⟨(R u24 (R u20 Z1183 20) 24),Z5127,(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨(R u102 Z2060 102),Z6035,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2991 u42 42),(R (R Z6847 u68 68) u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4302,Z7717,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1369,Z5396,Z1369,Z1369⟩,⟨(R u106 Z2271 106),Z6231,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3196,Z7021,Z3196,Z3196⟩⟩,⟨⟨Z721,Z4552,Z721,Z721⟩,⟨Z1526,(R Z5531 u90 90),Z1526,Z1526⟩,⟨Z2476,(R Z6536 u98 98),Z2476,Z2476⟩,⟨Z3320,Z7146,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R Z7288 u118 118),(R u65 Z127 65)⟩,⟨Z1051,Z4857,Z1051,Z1051⟩,⟨(R u102 Z1899 102),Z5833,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2774 u38 38),(R Z6759 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u24 Z365 24),Z3868,Z7613,(R u24 Z365 24)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z5183,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨(R u106 Z2112 106),Z6099,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3049 127),Z6889,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4358,(R Z7758 u98 98),(R u76 (R Z615 u68 68) 76)⟩,⟨(R u20 Z1399 20),(R Z5423 u90 90),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2329,Z6290,Z2329,Z2329⟩,⟨(R Z3229 u118 118),Z7048,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1552 u90 90),(R Z5562 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2515 49),Z6579,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,Z7184,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3701,(R Z7351 u118 118),(R u65 Z226 65)⟩,⟨Z1082,Z4891,Z1082,Z1082⟩,⟨Z1981,(R Z5962 u68 68),Z1981,Z1981⟩,⟨(R u127 Z2846 127),(R Z6786 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3992,(R Z7647 u98 98),(R u1 Z421 1)⟩,⟨(R Z1285 u90 90),(R Z5332 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2181 106),Z6143,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3097 u52 52),(R Z6915 u118 118),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4400 u90 90),Z7807,(R u79 Z659 79)⟩,⟨Z1479,Z5458,Z1479,Z1479⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6412 u98 98),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3253 127),Z7096,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4764,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1655,(R Z5613 u100 100),Z1655,Z1655⟩,⟨(R u113 Z2538 113),Z6627,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,Z7218,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,Z7243,(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4803 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1787,Z5741,Z1787,Z1787⟩,⟨(R u113 Z2632 113),(R Z6712 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z284,Z3759,Z7454,Z284⟩,⟨(R (R Z1126 u88 88) u118 118),Z5101,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2038,(R Z6007 u68 68),Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R Z6830 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4254,(R Z7696 u98 98),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1306,Z5370,Z1306,Z1306⟩,⟨Z2237,Z6200,Z2237,Z2237⟩,⟨(R u127 Z3154 127),Z6981,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z709,Z4492,Z709,Z709⟩,⟨Z1509,Z5507,Z1509,Z1509⟩,⟨(R u102 Z2394 102),Z6497,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3291 127),Z7121,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,Z7265,(R u1 Z43 1)⟩,⟨(R u24 (R u20 Z975 20) 24),(R Z4825 u90 90),(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨Z1829,(R Z5782 u100 100),Z1829,Z1829⟩,⟨(R u49 Z2706 49),(R Z6737 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3842,Z7581,(R u15 Z320 15)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z5137,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨(R u102 Z2070 102),Z6056,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3002,(R Z6855 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),Z4318,(R Z7728 u118 118),(R u79 Z555 79)⟩,⟨Z1376,Z5408,Z1376,Z1376⟩,⟨(R u76 Z2278 76),Z6246,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3203,(R Z7032 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z728 15),(R Z4576 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1534,(R Z5537 u90 90),Z1534,Z1534⟩,⟨Z2491,(R Z6544 u98 98),Z2491,Z2491⟩,⟨Z3326,(R Z7161 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3670,Z7300,(R Z139 u68 68)⟩,⟨Z1064,(R Z4864 u100 100),Z1064,Z1064⟩,⟨Z1923,Z5855,Z1923,Z1923⟩,⟨(R Z2778 u38 38),(R Z6766 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z375,Z3876,Z7626,Z375⟩,⟨(R u24 Z1206 24),Z5314,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2121,Z6107,Z2121,Z2121⟩,⟨(R u127 Z3057 127),Z6895,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4366,(R (R Z7768 u98 98) u118 118),(R u15 Z619 15)⟩,⟨Z1407,(R Z5429 u90 90),Z1407,Z1407⟩,⟨Z2340,Z6308,Z2340,Z2340⟩,⟨(R u63 Z3235 63),Z7056,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4708,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5575 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6587,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,Z7191,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3719,(R Z7361 u98 98),(R u65 Z238 65)⟩,⟨(R u24 Z1088 24),Z4900,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2002,(R Z5967 u68 68),Z2002,Z2002⟩,⟨(R u127 Z2852 127),(R (R Z6808 u68 68) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4008,Z7655,(R u65 Z434 65)⟩,⟨Z1290,(R Z5338 u90 90),Z1290,Z1290⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6152,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u116 Z3108 116),Z6925,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z679,(R Z4413 u90 90),(R Z7848 u118 118),Z679⟩,⟨Z1490,Z5462,Z1490,Z1490⟩,⟨Z2377,Z6432,Z2377,Z2377⟩,⟨(R u127 Z3257 127),Z7101,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4785 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5660,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6639,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,Z7222,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,Z7231,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4791,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5698,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6667 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z268,Z3729,(R Z7397 u118 118),Z268⟩,⟨Z1093,Z5075,Z1093,Z1093⟩,⟨Z2015,(R Z5984 u68 68),Z2015,Z2015⟩,⟨(R u116 Z2891 116),(R Z6817 u68 68),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4044,Z7668,(R u65 Z447 65)⟩,⟨Z1295,Z5348,Z1295,Z1295⟩,⟨Z2193,Z6168,Z2193,Z2193⟩,⟨(R u116 Z3115 116),Z6959,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z691,(R Z4420 u90 90),Z691,Z691⟩,⟨Z1495,(R Z5471 u100 100),Z1495,Z1495⟩,⟨(R u102 Z2383 102),(R Z6455 u98 98),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3263 127),(R Z7108 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z7250 u98 98),(R u65 Z31 65)⟩,⟨Z960,Z4810,Z960,Z960⟩,⟨(R Z1812 u100 100),Z5752,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 Z2678 116),(R Z6720 u68 68),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z290,Z3764,(R Z7481 u118 118),Z290⟩,⟨Z1167,(R Z5109 u90 90),Z1167,Z1167⟩,⟨Z2049,(R Z6016 u68 68),Z2049,Z2049⟩,⟨Z2961,(R Z6835 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u106 Z503 106),Z4270,Z7701,(R u106 Z503 106)⟩,⟨Z1311,(R Z5378 u100 100),Z1311,Z1311⟩,⟨Z2247,Z6212,Z2247,Z2247⟩,⟨(R u127 Z3166 127),(R Z6992 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z714,(R Z4516 u100 100),Z714,Z714⟩,⟨Z1514,(R Z5519 u90 90),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6516,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7130 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7274,(R u65 Z69 65)⟩,⟨(R u20 Z984 20),Z4848,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1844 u52 52),Z5823,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2738 113),(R Z6749 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3859,(R Z7590 u98 98),(R u79 Z340 79)⟩,⟨(R u24 Z1192 24),Z5147,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2083,Z6071,Z2083,Z2083⟩,⟨Z3018,(R Z6868 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z603 76),(R Z4332 u100 100),(R Z7736 u98 98),(R u76 Z603 76)⟩,⟨Z1390,Z5414,Z1390,Z1390⟩,⟨Z2300,Z6264,Z2300,Z2300⟩,⟨Z3216,Z7041,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z741 15),Z4634,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1542,(R (R Z5543 u90 90) u100 100),Z1542,Z1542⟩,⟨Z2503,(R Z6555 u98 98),Z2503,Z2503⟩,⟨Z3372,Z7173,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3689,Z7331,(R u1 Z195 1)⟩,⟨Z1075,Z4878,Z1075,Z1075⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z5886,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R u63 Z2820 63),(R Z6772 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3882,Z7636,(R (R Z402 u68 68) u88 88)⟩,⟨Z1260,Z5323,Z1260,Z1260⟩,⟨(R u106 Z2166 106),Z6128,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3071,Z6905,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),(R Z4380 u90 90),Z7781,(R u79 Z645 79)⟩,⟨(R u76 Z1430 76),Z5442,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2347,Z6335,Z2347,Z2347⟩,⟨(R u63 Z3244 63),Z7070,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4732,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1606,(R Z5582 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6600,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3454,Z7196,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R Z7236 u118 118),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4796,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1735 u38 38),(R Z5714 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2606 49),(R Z6683 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3741,Z7425,(R Z272 u38 38)⟩,⟨Z1107,Z5084,Z1107,Z1107⟩,⟨Z2027,(R (R Z5992 u68 68) u98 98),Z2027,Z2027⟩,⟨(R u49 Z2920 49),(R Z6821 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,Z4148,Z7681,Z459⟩,⟨Z1299,Z5360,Z1299,Z1299⟩,⟨Z2204,Z6186,Z2204,Z2204⟩,⟨(R u63 Z3127 63),(R Z6969 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z697,Z4452,Z697,Z697⟩,⟨Z1500,Z5487,Z1500,Z1500⟩,⟨(R u106 Z2387 106),Z6474,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3267 63),Z7112,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7256 u98 98),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),(R Z4815 u90 90),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1817,(R Z5765 u100 100),Z1817,Z1817⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),(R (R Z6729 u68 68) u118 118),(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩⟩,⟨⟨Z294,Z3813,Z7569,Z294⟩,⟨(R Z1177 u88 88),(R Z5113 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2053 u38 38),(R Z6027 u68 68),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2986 u42 42),(R (R Z6841 u68 68) u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),Z4292,Z7708,(R u15 Z531 15)⟩,⟨Z1363,Z5393,Z1363,Z1363⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6226 u118 118),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3188,(R Z7007 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z718,Z4540,Z718,Z718⟩,⟨Z1518,(R Z5526 u90 90),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6531,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),Z7137,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3654,Z7282,(R u1 Z92 1)⟩,⟨Z1045,Z4854,Z1045,Z1045⟩,⟨(R Z1894 u38 38),Z5828,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z6754 u68 68) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3863,Z7599,(R u79 Z346 79)⟩,⟨(R u24 Z1196 24),(R Z5155 u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2108 u42 42),Z6087,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3036 63),(R (R Z6879 u68 68) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4350,(R Z7749 u98 98),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1395,(R Z5419 u90 90),Z1395,Z1395⟩,⟨Z2319,(R Z6286 u118 118),Z2319,Z2319⟩,⟨(R Z3225 u118 118),Z7045,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4680,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1549 u90 90),(R (R Z5548 u90 90) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2510 49),(R Z6567 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R Z7178 u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3696,Z7338,(R u1 Z213 1)⟩,⟨(R u24 Z1079 24),Z4882,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1977,(R Z5956 u68 68),Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R Z6781 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3958,(R Z7643 u98 98),Z406⟩,⟨Z1280,(R Z5327 u90 90),Z1280,Z1280⟩,⟨(R u106 Z2174 106),Z6136,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3094,Z6910,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z656 79),(R Z4392 u90 90),Z7790,(R u79 Z656 79)⟩,⟨Z1470,Z5453,Z1470,Z1470⟩,⟨Z2358,Z6404,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z7080 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4756,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1645,(R Z5586 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2534 113),Z6612,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,Z7215,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7240,(R u65 Z21 65)⟩,⟨(R u20 Z875 20),Z4800,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1770,Z5727,Z1770,Z1770⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6696 u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z281,Z3749,(R Z7442 u118 118),Z281⟩,⟨(R Z1123 u88 88),(R Z5088 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2035,(R Z6000 u68 68),Z2035,Z2035⟩,⟨(R u113 Z2943 113),(R (R Z6827 u68 68) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z484 u42 42),Z4176,(R Z7692 u98 98),(R Z484 u42 42)⟩,⟨Z1303,Z5367,Z1303,Z1303⟩,⟨Z2223,(R Z6195 u98 98),Z2223,Z2223⟩,⟨(R u127 Z3151 127),Z6976,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z705,Z4468,Z705,Z705⟩,⟨Z1505,Z5504,Z1505,Z1505⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6492,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3271 63),Z7117,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7260,(R u1 Z40 1)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z4822 u90 90),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨Z1823,(R Z5775 u100 100),Z1823,Z1823⟩,⟨Z2700,(R Z6733 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z314 15),Z3823,(R Z7576 u118 118),(R u15 Z314 15)⟩,⟨(R u24 Z1184 24),(R Z5128 u100 100),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2064,Z6036,Z2064,Z2064⟩,⟨Z2992,(R Z6849 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4306,(R Z7721 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1370,Z5403,Z1370,Z1370⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6232,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3197,Z7026,Z3197,Z3197⟩⟩,⟨⟨Z722,(R Z4560 u100 100),Z722,Z722⟩,⟨Z1528,(R (R Z5532 u90 90) u100 100),Z1528,Z1528⟩,⟨Z2477,(R Z6539 u98 98),Z2477,Z2477⟩,⟨Z3322,(R Z7150 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,Z7289,(R u65 Z128 65)⟩,⟨Z1052,Z4858,Z1052,Z1052⟩,⟨(R u102 Z1900 102),Z5834,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2775,(R Z6760 u68 68),Z2775,Z2775⟩⟩,⟨⟨Z366,Z3873,Z7617,Z366⟩,⟨(R u24 (R u20 Z1200 20) 24),Z5189,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨(R u106 Z2113 106),Z6100,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3050 127),Z6890,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z4360,(R (R Z7761 u98 98) u118 118),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1401,(R Z5425 u90 90),Z1401,Z1401⟩,⟨Z2330,Z6291,Z2330,Z2330⟩,⟨(R u63 Z3232 63),(R Z7051 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4694,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5563 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z6580,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3403,(R Z7186 u118 118),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3703,Z7352,(R u65 Z227 65)⟩,⟨Z1083,Z4894,Z1083,Z1083⟩,⟨Z1989,(R Z5963 u68 68),Z1989,Z1989⟩,⟨(R u127 Z2847 127),(R (R Z6791 u68 68) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3993 u90 90),(R (R Z7650 u98 98) u118 118),(R u1 Z424 1)⟩,⟨(R Z1286 u90 90),(R Z5334 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z6147,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R u116 Z3099 116),Z6916,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4405 u90 90),(R Z7825 u118 118),(R u79 Z660 79)⟩,⟨Z1480,Z5459,Z1480,Z1480⟩,⟨(R Z2372 u38 38),Z6416,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3254 127),(R Z7097 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4765,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1656 u88 88),(R Z5615 u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2539 113),Z6628,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3488,Z7219,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,Z7244,(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4805,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1789,Z5745,Z1789,Z1789⟩,⟨(R u113 Z2633 113),(R Z6713 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3760,Z7460,(R u102 Z286 102)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5102 u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2039,(R Z6008 u68 68),Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R Z6831 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4256,Z7697,(R u106 Z492 106)⟩,⟨Z1307,Z5371,Z1307,Z1307⟩,⟨Z2238,Z6204,Z2238,Z2238⟩,⟨(R u127 Z3162 127),Z6983,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z710,Z4500,Z710,Z710⟩,⟨Z1510,(R Z5509 u90 90),Z1510,Z1510⟩,⟨Z2401,Z6499,Z2401,Z2401⟩,⟨(R u127 Z3292 127),Z7123,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7266,(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z976 20) 24),Z4827,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨Z1831,(R Z5783 u100 100),Z1831,Z1831⟩,⟨(R u49 Z2707 49),(R Z6741 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3847,Z7583,(R u79 Z328 79)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R Z5138 u100 100),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨(R u102 Z2071 102),Z6060,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u106 Z3003 106),(R Z6858 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4322,(R Z7732 u118 118),(R u79 Z556 79)⟩,⟨Z1381,Z5409,Z1381,Z1381⟩,⟨(R u106 Z2280 106),Z6248,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3209,(R Z7036 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z731 15),(R Z4580 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1535,(R Z5538 u90 90),Z1535,Z1535⟩,⟨Z2492,(R Z6545 u98 98),Z2492,Z2492⟩,⟨Z3352,(R Z7165 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3680,(R Z7305 u118 118),(R u20 Z151 20)⟩,⟨Z1070,(R Z4865 u100 100),Z1070,Z1070⟩,⟨(R u102 Z1952 102),Z5857,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2779 u38 38),(R Z6767 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z383,Z3878,(R Z7628 u118 118),Z383⟩,⟨Z1235,Z5316,Z1235,Z1235⟩,⟨Z2125,Z6108,Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R Z6899 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4369 u90 90),Z7771,(R u15 Z620 15)⟩,⟨(R u20 Z1409 20),(R Z5430 u90 90),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2342,(R Z6311 u98 98),Z2342,Z2342⟩,⟨(R u63 Z3237 63),Z7057,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4712,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5576 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6588,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R Z7192 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3721,Z7378,(R u65 Z239 65)⟩,⟨(R u24 Z1089 24),Z4901,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2004,(R Z5968 u68 68),Z2004,Z2004⟩,⟨Z2855,(R Z6809 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),(R Z4012 u100 100),(R Z7658 u118 118),(R u65 Z437 65)⟩,⟨Z1291,(R Z5339 u90 90),Z1291,Z1291⟩,⟨(R u106 (R Z2188 u98 98) 106),Z6155,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨(R u116 Z3111 116),(R Z6930 u118 118),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z682,(R Z4414 u90 90),Z682,Z682⟩,⟨Z1491,Z5463,Z1491,Z1491⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6435,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3258 127),Z7102,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4786,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5662,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6640,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,Z7223,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,Z7232,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4793,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5706,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6669,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R Z269 u38 38),Z3733,Z7411,(R Z269 u38 38)⟩,⟨Z1094,Z5077,Z1094,Z1094⟩,⟨Z2016,(R Z5985 u68 68),Z2016,Z2016⟩,⟨(R u116 Z2902 116),(R Z6818 u68 68),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4130,Z7672,(R u65 Z449 65)⟩,⟨Z1296,Z5350,Z1296,Z1296⟩,⟨Z2197,Z6170,Z2197,Z2197⟩,⟨(R u116 Z3117 116),Z6962,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z692,Z4428,Z692,Z692⟩,⟨Z1496,(R Z5472 u100 100),Z1496,Z1496⟩,⟨Z2384,(R Z6456 u98 98),Z2384,Z2384⟩,⟨Z3264,Z7109,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R Z7251 u98 98),(R u65 Z32 65)⟩,⟨Z961,Z4811,Z961,Z961⟩,⟨(R Z1813 u100 100),(R Z5762 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2684 116),(R (R Z6721 u68 68) u98 98),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u102 Z291 102),Z3765,(R Z7488 u118 118),(R u102 Z291 102)⟩,⟨Z1168,(R Z5110 u90 90),Z1168,Z1168⟩,⟨Z2050,(R (R Z6022 u68 68) u118 118),Z2050,Z2050⟩,⟨Z2965,(R (R Z6837 u68 68) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z512,Z4272,(R Z7703 u118 118),Z512⟩,⟨Z1341,(R Z5379 u100 100),Z1341,Z1341⟩,⟨Z2248,Z6216,Z2248,Z2248⟩,⟨Z3175,(R Z6994 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z715,Z4524,Z715,Z715⟩,⟨Z1515,(R Z5520 u90 90),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6519,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7131 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3644,(R Z7276 u118 118),(R (R Z87 u68 68) u98 98)⟩,⟨(R u24 (R u20 Z987 20) 24),(R Z4849 u100 100),(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R Z6751 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3860,(R Z7591 u98 98),(R u79 Z341 79)⟩,⟨(R u24 (R u20 Z1193 20) 24),(R Z5149 u100 100),(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨(R Z2104 u42 42),Z6075,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3024 63),(R (R Z6872 u68 68) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z604 76),Z4338,(R (R Z7739 u98 98) u118 118),(R u76 Z604 76)⟩,⟨Z1392,Z5416,Z1392,Z1392⟩,⟨Z2312,Z6270,Z2312,Z2312⟩,⟨Z3219,Z7042,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z742 79),Z4636,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1546,(R (R Z5545 u90 90) u100 100),Z1546,Z1546⟩,⟨Z2504,(R Z6556 u98 98),Z2504,Z2504⟩,⟨Z3373,Z7175,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3690,Z7332,(R u1 Z199 1)⟩,⟨Z1076,Z4879,Z1076,Z1076⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z5902,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u63 Z2824 63),(R Z6774 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z403 u88 88),Z3883,Z7638,(R Z403 u88 88)⟩,⟨Z1261,Z5324,Z1261,Z1261⟩,⟨(R u106 Z2168 106),(R Z6131 u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3083,Z6906,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4381 u90 90) u100 100),Z7786,(R u79 Z646 79)⟩,⟨(R u76 Z1439 76),Z5443,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2348,Z6336,Z2348,Z2348⟩,⟨(R u63 Z3247 63),Z7071,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4752,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u24 Z1617 24),(R Z5583 u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2531 113),Z6603,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,Z7197,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,Z7237,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4797,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1736 u42 42),(R Z5715 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2608 49),Z6687,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3742,Z7428,(R Z273 u38 38)⟩,⟨Z1108,Z5085,Z1108,Z1108⟩,⟨Z2028,(R Z5995 u68 68),Z2028,Z2028⟩,⟨(R u49 Z2921 49),(R Z6822 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4152 u100 100),(R Z7688 u98 98),(R (R Z481 u12 12) u42 42)⟩,⟨Z1300,Z5362,Z1300,Z1300⟩,⟨Z2205,Z6188,Z2205,Z2205⟩,⟨(R u63 Z3128 63),Z6970,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z702,Z4456,Z702,Z702⟩,⟨Z1501,Z5496,Z1501,Z1501⟩,⟨(R u102 Z2388 102),Z6476,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3268 63),Z7113,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z7257,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z4816 u90 90) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1819,(R Z5766 u100 100),Z1819,Z1819⟩,⟨(R u116 (R (R Z2697 u84 84) u100 100) 116),(R Z6730 u68 68),(R u116 (R (R Z2697 u84 84) u100 100) 116),(R u116 (R (R Z2697 u84 84) u100 100) 116)⟩⟩,⟨⟨Z300,Z3814,Z7571,Z300⟩,⟨(R Z1179 u88 88),(R Z5114 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2058 102),(R Z6028 u68 68),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2989 u42 42),(R (R Z6843 u68 68) u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4298,(R Z7710 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1364,Z5394,Z1364,Z1364⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6227 u118 118),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3194,Z7008,Z3194,Z3194⟩⟩,⟨⟨Z719,Z4544,Z719,Z719⟩,⟨Z1519,(R Z5528 u90 90),Z1519,Z1519⟩,⟨Z2454,Z6532,Z2454,Z2454⟩,⟨Z3317,(R Z7143 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,(R Z7285 u118 118),(R u1 Z104 1)⟩,⟨Z1046,Z4855,Z1046,Z1046⟩,⟨(R Z1896 u38 38),Z5829,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2750 u118 118),(R Z6755 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z349,Z3864,(R Z7603 u118 118),Z349⟩,⟨(R u24 Z1197 24),(R Z5156 u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2109,Z6088,Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R (R Z6883 u68 68) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4354,(R (R Z7752 u98 98) u118 118),(R u76 (R Z613 u68 68) 76)⟩,⟨(R u20 Z1396 20),(R Z5420 u90 90),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2326,(R Z6287 u118 118),Z2326,Z2326⟩,⟨(R Z3227 u118 118),Z7046,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z746 79),Z4684,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1550,(R (R Z5549 u90 90) u100 100),Z1550,Z1550⟩,⟨(R u49 Z2511 49),(R Z6568 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,Z7181,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3697,(R Z7341 u118 118),(R u65 Z221 65)⟩,⟨(R u24 Z1080 24),Z4889,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1978,(R Z5959 u68 68),Z1978,Z1978⟩,⟨(R u127 Z2840 127),(R Z6782 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3986,(R Z7645 u98 98),(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),(R Z5329 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2175 106),Z6139,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3095 u52 52),Z6911,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4397 u90 90),(R Z7792 u118 118),(R u79 Z657 79)⟩,⟨Z1471,(R Z5454 u100 100),Z1471,Z1471⟩,⟨Z2364,Z6408,Z2364,Z2364⟩,⟨(R u127 Z3251 127),Z7081,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4757,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1653 u88 88),(R Z5598 u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2535 113),Z6615,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,Z7216,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7241,(R u65 Z22 65)⟩,⟨Z889,Z4801,Z889,Z889⟩,⟨Z1783,Z5728,Z1783,Z1783⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6699,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u102 Z282 102),Z3756,(R Z7446 u98 98),(R u102 Z282 102)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5091,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2036,(R Z6003 u68 68),Z2036,Z2036⟩,⟨(R u113 Z2946 113),(R Z6828 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4184,(R Z7693 u98 98),(R (R Z485 u12 12) u42 42)⟩,⟨Z1304,Z5368,Z1304,Z1304⟩,⟨Z2224,(R Z6196 u98 98),Z2224,Z2224⟩,⟨(R u127 Z3152 127),Z6977,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z707,Z4472,Z707,Z707⟩,⟨Z1506,Z5505,Z1506,Z1506⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6495 u98 98),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3272 63),(R Z7118 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R Z7263 u118 118),(R u1 Z41 1)⟩,⟨(R u20 Z972 20),(R Z4823 u90 90),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1825,(R Z5778 u100 100),Z1825,Z1825⟩,⟨(R u49 Z2701 49),(R Z6735 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3829,Z7577,(R u15 Z315 15)⟩,⟨(R u24 Z1185 24),Z5134,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2065,Z6038,Z2065,Z2065⟩,⟨(R u106 Z2994 106),(R Z6851 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4310,(R Z7725 u118 118),(R u79 Z550 79)⟩,⟨Z1371,Z5404,Z1371,Z1371⟩,⟨Z2274,Z6234,Z2274,Z2274⟩,⟨Z3200,(R Z7029 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z723,(R Z4568 u100 100),Z723,Z723⟩,⟨Z1529,(R Z5534 u90 90),Z1529,Z1529⟩,⟨Z2478,(R Z6540 u98 98),Z2478,Z2478⟩,⟨Z3324,Z7151,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R Z7292 u118 118),(R u65 Z129 65)⟩,⟨Z1053,(R Z4860 u100 100),Z1053,Z1053⟩,⟨(R u102 Z1901 102),Z5853,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2776 u38 38),(R (R Z6762 u68 68) u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u24 Z369 24),Z3874,Z7622,(R u24 Z369 24)⟩,⟨(R u24 (R u20 Z1201 20) 24),Z5191,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨(R u106 Z2115 106),Z6104,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3051 127),Z6892,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z4362,(R Z7762 u98 98),(R u76 (R Z617 u68 68) 76)⟩,⟨(R u20 Z1403 20),(R Z5427 u90 90),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2338,Z6300,Z2338,Z2338⟩,⟨(R u63 Z3233 63),Z7052,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4696,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5564 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2520 49),Z6583,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3412,Z7187,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3706,(R Z7355 u98 98),(R u65 Z232 65)⟩,⟨Z1086,Z4898,Z1086,Z1086⟩,⟨Z1990,(R Z5964 u68 68),Z1990,Z1990⟩,⟨(R u127 Z2849 127),(R Z6806 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3996 u90 90),(R Z7651 u98 98),(R u1 Z426 1)⟩,⟨Z1287,(R Z5336 u90 90),Z1287,Z1287⟩,⟨(R u106 (R Z2184 u98 98) 106),Z6148,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R u116 Z3105 116),Z6919,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z669,(R Z4407 u90 90),Z7826,Z669⟩,⟨Z1481,Z5460,Z1481,Z1481⟩,⟨(R u106 Z2375 106),Z6420,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3255 127),Z7098,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4767,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1657 u88 88),(R Z5653 u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2540 113),Z6631,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,Z7220,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R Z7246 u118 118),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),Z4807,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1791,Z5748,Z1791,Z1791⟩,⟨(R u113 Z2634 113),(R Z6714 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z287,Z3761,(R Z7472 u118 118),Z287⟩,⟨Z1129,(R Z5103 u90 90),Z1129,Z1129⟩,⟨Z2040,(R Z6011 u68 68),Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R Z6832 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4258 u90 90),Z7698,(R u76 Z496 76)⟩,⟨Z1308,Z5372,Z1308,Z1308⟩,⟨Z2240,Z6207,Z2240,Z2240⟩,⟨(R u127 Z3163 127),Z6985,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z711,Z4508,Z711,Z711⟩,⟨Z1511,(R Z5510 u90 90),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6500,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7126 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R Z7270 u118 118),(R u1 Z45 1)⟩,⟨(R u20 Z978 20),Z4835,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1833,(R Z5784 u100 100),Z1833,Z1833⟩,⟨(R u49 Z2712 49),(R (R Z6746 u68 68) u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3848,(R Z7586 u118 118),(R u79 Z331 79)⟩,⟨(R u24 (R u20 Z1189 20) 24),Z5144,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨(R u102 Z2072 102),(R Z6063 u98 98),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u106 Z3005 106),(R (R Z6861 u68 68) u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4326,(R Z7733 u98 98),(R u79 Z557 79)⟩,⟨Z1382,Z5410,Z1382,Z1382⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6254 u98 98),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3210,Z7037,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z732 15),(R Z4584 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1536,(R Z5539 u90 90),Z1536,Z1536⟩,⟨Z2498,(R Z6547 u98 98),Z2498,Z2498⟩,⟨Z3353,Z7166,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3684,Z7306,(R u20 Z157 20)⟩,⟨Z1071,(R Z4866 u100 100),Z1071,Z1071⟩,⟨(R u102 Z1954 102),Z5863,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2806,(R Z6768 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z394,Z3879,(R Z7632 u118 118),Z394⟩,⟨Z1236,(R Z5317 u100 100),Z1236,Z1236⟩,⟨Z2135,Z6112,Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z6900,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4374 u90 90),Z7775,(R u15 Z621 15)⟩,⟨(R u20 Z1412 20),Z5432,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2343,(R Z6312 u98 98),Z2343,Z2343⟩,⟨(R u63 Z3239 63),(R Z7066 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4716,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5577 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6595 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,Z7193,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z247,Z3722,Z7382,Z247⟩,⟨(R u24 Z1090 24),Z4902,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2006,(R Z5972 u68 68),Z2006,Z2006⟩,⟨Z2859,(R Z6811 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z4028,Z7659,(R u65 Z440 65)⟩,⟨Z1292,Z5341,Z1292,Z1292⟩,⟨Z2189,(R Z6162 u118 118),Z2189,Z2189⟩,⟨(R u116 Z3112 116),Z6937,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z688,(R Z4415 u90 90),Z688,Z688⟩,⟨Z1492,(R Z5467 u100 100),Z1492,Z1492⟩,⟨(R u106 Z2380 106),(R Z6444 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3259 127),(R Z7105 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4787,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5668 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6647 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,(R Z7225 u118 118),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3560,Z7233,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4794,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5709 u100 100),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6672,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3735,(R Z7421 u118 118),(R Z270 u38 38)⟩,⟨Z1095,(R Z5078 u100 100),Z1095,Z1095⟩,⟨Z2024,(R Z5988 u68 68),Z2024,Z2024⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6819 u68 68) u98 98),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4136 u90 90),Z7678,(R u65 Z450 65)⟩,⟨Z1297,Z5351,Z1297,Z1297⟩,⟨Z2198,Z6172,Z2198,Z2198⟩,⟨Z3120,Z6964,Z3120,Z3120⟩⟩,⟨⟨Z694,(R Z4432 u100 100),Z694,Z694⟩,⟨Z1497,Z5484,Z1497,Z1497⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6460,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3265 63),Z7110,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3601,(R Z7252 u98 98),(R u65 Z34 65)⟩,⟨Z962,Z4812,Z962,Z962⟩,⟨(R Z1814 u100 100),(R Z5763 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6722 u68 68),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u102 Z292 102),Z3810,Z7567,(R u102 Z292 102)⟩,⟨Z1174,(R Z5111 u90 90),Z1174,Z1174⟩,⟨(R Z2051 u38 38),(R (R Z6023 u68 68) u118 118),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2978,(R Z6838 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z524 15),(R Z4274 u100 100),Z7704,(R u15 Z524 15)⟩,⟨Z1357,(R Z5380 u100 100),Z1357,Z1357⟩,⟨Z2250,Z6219,Z2250,Z2250⟩,⟨Z3177,(R Z6995 u98 98),Z3177,Z3177⟩⟩,⟨⟨Z716,Z4532,Z716,Z716⟩,⟨Z1516,(R Z5521 u90 90),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6526 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R (R Z7135 u98 98) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z7277,Z88⟩,⟨Z1023,Z4851,Z1023,Z1023⟩,⟨(R Z1892 u38 38),Z5825,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6752 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3861,(R (R Z7595 u98 98) u118 118),(R u79 Z343 79)⟩,⟨(R u24 (R u20 Z1194 20) 24),(R Z5152 u100 100),(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨(R Z2105 u42 42),Z6079,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3025 63),(R (R Z6876 u68 68) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z607 76),Z4346,(R Z7740 u98 98),(R u76 Z607 76)⟩,⟨Z1393,Z5417,Z1393,Z1393⟩,⟨Z2317,Z6271,Z2317,Z2317⟩,⟨Z3222,(R Z7043 u98 98),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z743 79),Z4676,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1547 u90 90),(R (R Z5546 u90 90) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2505,(R (R Z6563 u98 98) u118 118),Z2505,Z2505⟩,⟨Z3375,Z7176,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3691,(R Z7333 u98 98),(R u1 Z200 1)⟩,⟨(R u24 Z1077 24),Z4880,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R Z5915 u98 98),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u63 Z2826 63),(R Z6775 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3885,(R Z7641 u118 118),(R (R Z404 u68 68) u88 88)⟩,⟨Z1273,Z5325,Z1273,Z1273⟩,⟨(R u106 Z2169 106),(R Z6132 u98 98),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3092 u52 52),(R Z6907 u98 98),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4383 u90 90) u100 100),Z7787,(R u79 Z647 79)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5450,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2351,(R Z6343 u118 118),Z2351,Z2351⟩,⟨(R u127 Z3248 127),Z7073,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4753,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1629,(R Z5584 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2532 113),Z6607,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R Z7200 u118 118),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R Z7238 u98 98),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4798,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5716 u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2610 49),Z6688,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z275,Z3745,Z7429,Z275⟩,⟨Z1110,Z5086,Z1110,Z1110⟩,⟨Z2029,(R Z5996 u68 68),Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6824 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4168,(R Z7690 u98 98),(R (R Z482 u12 12) u42 42)⟩,⟨Z1301,(R Z5363 u100 100),Z1301,Z1301⟩,⟨Z2214,Z6190,Z2214,Z2214⟩,⟨(R u63 Z3138 63),Z6973,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z703,Z4458,Z703,Z703⟩,⟨Z1503,Z5499,Z1503,Z1503⟩,⟨(R u102 Z2389 102),(R Z6487 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3269 63),Z7114,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,Z7258,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z4818 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1820,(R Z5767 u100 100),Z1820,Z1820⟩,⟨(R u116 (R (R Z2698 u84 84) u100 100) 116),(R Z6731 u68 68),(R u116 (R (R Z2698 u84 84) u100 100) 116),(R u116 (R (R Z2698 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3816,Z7572,(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R Z5117 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2059 102),Z6031,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2990 u42 42),(R (R (R Z6846 u68 68) u98 98) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4300,(R Z7716 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1366,Z5395,Z1366,Z1366⟩,⟨(R u106 Z2269 106),(R Z6228 u118 118),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3195,(R Z7020 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z720,Z4548,Z720,Z720⟩,⟨Z1520,(R Z5530 u90 90),Z1520,Z1520⟩,⟨Z2475,(R Z6535 u98 98),Z2475,Z2475⟩,⟨Z3318,Z7144,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,Z7286,(R u65 Z126 65)⟩,⟨Z1048,Z4856,Z1048,Z1048⟩,⟨Z1897,Z5832,Z1897,Z1897⟩,⟨Z2768,(R Z6757 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z353,Z3866,Z7604,Z353⟩,⟨(R u24 Z1198 24),Z5168,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u106 Z2110 106),(R Z6095 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3045 127),Z6884,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z614 76),Z4356,(R Z7753 u98 98),(R u76 Z614 76)⟩,⟨Z1398,(R (R Z5421 u90 90) u100 100),Z1398,Z1398⟩,⟨Z2327,(R Z6288 u118 118),Z2327,Z2327⟩,⟨(R Z3228 u118 118),Z7047,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4688,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1551 u90 90),(R (R Z5550 u90 90) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2514 49),Z6575,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,Z7183,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3699,Z7346,(R u65 Z225 65)⟩,⟨Z1081,Z4890,Z1081,Z1081⟩,⟨Z1980,(R Z5960 u68 68),Z1980,Z1980⟩,⟨(R u127 Z2841 127),(R Z6785 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3990,(R Z7646 u98 98),(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),(R (R Z5330 u90 90) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2178 106),Z6140,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3096 u52 52),Z6912,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4399 u90 90),(R Z7796 u118 118),(R u79 Z658 79)⟩,⟨Z1478,Z5456,Z1478,Z1478⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6411 u98 98),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3252 127),Z7095,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4758 u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1654 u88 88),Z5606,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2537 113),(R Z6623 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R Z7217 u98 98),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7242,(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4802,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1786,Z5738,Z1786,Z1786⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6711 u118 118),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u102 Z283 102),Z3758,(R (R Z7451 u98 98) u118 118),(R u102 Z283 102)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5099,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2037,(R Z6004 u68 68),Z2037,Z2037⟩,⟨(R u113 Z2947 113),(R (R Z6829 u68 68) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4188,(R (R Z7695 u98 98) u118 118),(R u76 Z486 76)⟩,⟨Z1305,Z5369,Z1305,Z1305⟩,⟨Z2236,Z6199,Z2236,Z2236⟩,⟨(R u127 Z3153 127),(R Z6980 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z708,(R Z4476 u100 100),Z708,Z708⟩,⟨Z1507,Z5506,Z1507,Z1507⟩,⟨(R u106 Z2393 106),(R Z6496 u98 98),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3274 63),Z7119,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z7264,(R u1 Z42 1)⟩,⟨(R u20 Z973 20),(R Z4824 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1827,(R Z5779 u100 100),Z1827,Z1827⟩,⟨(R u49 Z2705 49),(R Z6736 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3830,(R Z7578 u98 98),(R u15 Z318 15)⟩,⟨(R u24 Z1186 24),Z5135,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2066,Z6052,Z2066,Z2066⟩,⟨(R u106 Z2997 106),(R (R Z6854 u68 68) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4314 u90 90),Z7726,(R u79 Z551 79)⟩,⟨Z1375,Z5406,Z1375,Z1375⟩,⟨(R u76 Z2275 76),Z6242,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3201,Z7030,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z727 15),(R Z4572 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1530,(R Z5536 u90 90),Z1530,Z1530⟩,⟨Z2479,(R Z6543 u98 98),Z2479,Z2479⟩,⟨Z3325,Z7157,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,Z7295,(R u65 Z130 65)⟩,⟨Z1057,(R Z4862 u100 100),Z1057,Z1057⟩,⟨(R u102 Z1905 102),Z5854,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2777 u38 38),(R Z6763 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u24 Z372 24),Z3875,(R Z7625 u118 118),(R u24 Z372 24)⟩,⟨(R u24 Z1202 24),(R Z5313 u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2116 106),Z6106,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3056 127),Z6894,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,Z4364,(R (R Z7764 u98 98) u118 118),Z618⟩,⟨(R u20 Z1405 20),(R Z5428 u90 90),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2339,Z6304,Z2339,Z2339⟩,⟨(R u63 Z3234 63),Z7055,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4704,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5573 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6584,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3415,Z7189,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3716,(R (R Z7360 u98 98) u118 118),(R u65 Z237 65)⟩,⟨(R u24 Z1087 24),Z4899,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2001,(R Z5966 u68 68),Z2001,Z2001⟩,⟨(R u127 Z2850 127),(R Z6807 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z429,Z4006,Z7652,Z429⟩,⟨Z1289,(R Z5337 u90 90),Z1289,Z1289⟩,⟨(R u106 (R Z2186 u98 98) 106),Z6151,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u116 Z3106 116),Z6920,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z671,(R Z4408 u90 90),(R Z7844 u118 118),Z671⟩,⟨Z1482,Z5461,Z1482,Z1482⟩,⟨(R u102 Z2376 102),Z6428,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3256 127),Z7100,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4784,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1659,Z5659,Z1659,Z1659⟩,⟨Z2541,Z6635,Z2541,Z2541⟩,⟨Z3493,Z7221,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,Z7247,(R u65 Z28 65)⟩,⟨Z917,Z4808,Z917,Z917⟩,⟨Z1808,Z5749,Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z6718 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3762,Z7473,(R u102 Z288 102)⟩,⟨(R u24 Z1130 24),(R Z5104 u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2047,(R Z6012 u68 68),Z2047,Z2047⟩,⟨(R u113 Z2956 113),(R Z6833 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4262,Z7699,(R u106 (R u76 Z498 76) 106)⟩,⟨Z1309,(R Z5374 u100 100),Z1309,Z1309⟩,⟨Z2241,Z6208,Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6986,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z712,Z4510,Z712,Z712⟩,⟨Z1512,(R Z5515 u90 90),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6504,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),Z7127,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7271,(R u65 Z66 65)⟩,⟨(R u24 (R u20 Z981 20) 24),Z4838,(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨Z1836,(R Z5785 u100 100),Z1836,Z1836⟩,⟨(R u49 Z2717 49),(R Z6747 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3854,Z7587,(R u79 Z334 79)⟩,⟨(R u24 Z1190 24),Z5145,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2076,(R Z6064 u98 98),Z2076,Z2076⟩,⟨(R u106 Z3008 106),(R Z6864 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u76 Z594 76),Z4328,(R Z7734 u98 98),(R u76 Z594 76)⟩,⟨Z1388,Z5412,Z1388,Z1388⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6255 u98 98),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3213,Z7038,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z734 15),(R Z4588 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1540,(R Z5540 u90 90),Z1540,Z1540⟩,⟨Z2501,(R Z6551 u98 98),Z2501,Z2501⟩,⟨Z3355,(R Z7168 u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3686,Z7321,(R u20 Z160 20)⟩,⟨Z1072,(R Z4867 u100 100),Z1072,Z1072⟩,⟨(R u102 Z1959 102),Z5864,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2814 63),(R (R Z6769 u68 68) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3880,(R Z7633 u98 98),(R (R Z400 u68 68) u88 88)⟩,⟨Z1256,Z5319,Z1256,Z1256⟩,⟨(R u106 Z2163 106),Z6120,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u127 Z3063 127),Z6902,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4377 u90 90),Z7777,(R u15 Z622 15)⟩,⟨(R u76 Z1426 76),Z5439,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2344,Z6316,Z2344,Z2344⟩,⟨(R u63 Z3240 63),Z7067,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4720,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5579 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6596 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,Z7194,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z249,Z3725,(R Z7390 u118 118),Z249⟩,⟨(R u24 Z1091 24),Z5073,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2007,(R Z5980 u68 68),Z2007,Z2007⟩,⟨(R u24 Z2875 24),(R Z6813 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4036,Z7661,(R u65 Z441 65)⟩,⟨Z1293,(R Z5342 u100 100),Z1293,Z1293⟩,⟨Z2191,(R Z6163 u118 118),Z2191,Z2191⟩,⟨Z3113,Z6940,Z3113,Z3113⟩⟩,⟨⟨Z689,(R Z4416 u90 90),Z689,Z689⟩,⟨Z1493,(R Z5469 u100 100),Z1493,Z1493⟩,⟨(R u106 Z2381 106),Z6448,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3260 127),Z7106,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4788,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5670 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z6651,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,Z7226,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30687 ok30687)
