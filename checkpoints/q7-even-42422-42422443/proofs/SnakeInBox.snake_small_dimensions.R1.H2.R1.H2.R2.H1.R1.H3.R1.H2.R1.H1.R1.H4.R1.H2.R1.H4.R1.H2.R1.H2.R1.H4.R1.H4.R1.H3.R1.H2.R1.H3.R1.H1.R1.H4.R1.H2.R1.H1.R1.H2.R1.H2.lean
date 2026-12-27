import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s25555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771570872336) (lf 57349) (lf 57349)) (node (lf 1581231) (lf 1135024767532761174) (lf 1581231) (lf 1581231)) (node (lf 1549304248956297300) (lf 1004421478253002834) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 16846315739)) (node (node (lf 9887580933094851559428) (lf 1008918477186793500) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339772813353) (lf 860278797419986952) (lf 31339772813353) (lf 31339772813353)) (node (lf 141302345474265) (lf 7231925392399170682888) (lf 141302345474265) (lf 141302345474265)) (lf 17248952513)) (node (node (lf 1515681) (lf 864786791604420654) (lf 1515681) (lf 1515681)) (node (lf 614467) (lf 122608834625572) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 1098969576328445988) (lf 136905372803301) (lf 136905372803301)) (lf 3195205)) (node (node (lf 6509830161) (lf 119859653066816) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998051014) (lf 1004423675128807474) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434528969722038816768052) (lf 828760195219259442) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3424633))) (node (node (node (lf 1204363) (lf 8265006115321614434320) (lf 1204363) (lf 1204363)) (node (lf 92487031301390908245950482) (lf 8265105228598277226574) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139035) (lf 122610042896472) (lf 138003542139035) (lf 138003542139035)) (lf 16980599029)) (node (node (lf 13892968591) (lf 112162266054696) (lf 13892968591) (lf 13892968591)) (node (lf 16711688377) (lf 1004423672310235144) (lf 16711688377) (lf 16711688377)) (node (lf 1876163) (lf 9002893888271801679880) (lf 1876163) (lf 1876163)) (lf 3178765)) (node (node (lf 10537361547) (lf 131953475846196) (lf 10537361547) (lf 10537361547)) (node (lf 1026932878448541828) (lf 134148203995172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727060930667) (lf 1098979471933243428) (lf 68727060930667) (lf 68727060930667)) (lf 3342673)) (node (node (lf 29139809902597) (lf 1671252) (lf 29139809902597) (lf 29139809902597)) (node (lf 63227757748243) (lf 1044940129259290680) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986667575) (lf 7969885253729721565240) (lf 7986667575) (lf 7986667575)) (lf 3506559))) (node (node (node (lf 2617319431) (lf 1008885487811330064) (lf 2617319431) (lf 2617319431)) (node (lf 1387139475112869924) (lf 1080987063388209236) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 53332555767837) (lf 134155384815724) (lf 53332555767837) (lf 53332555767837)) (lf 2105595)) (node (node (lf 1466515) (lf 12885426216) (lf 1466515) (lf 1466515)) (node (lf 16980074677) (lf 122607894986764) (lf 16980074677) (lf 16980074677)) (node (lf 7852564549) (lf 127550328438796) (lf 7852564549) (lf 7852564549)) (lf 3309861)) (node (node (lf 1319069) (lf 13691699254) (lf 1319069) (lf 1319069)) (node (lf 50033081278475) (lf 1004423674323501094) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 6789203551122010554406) (lf 16040943791) (lf 16040943791)) (lf 3277149)) (node (node (lf 819750800901554310) (lf 15033172052) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327135158341) (lf 990899676537126980) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950943320) (lf 1044936275868319800) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 1080962877555081268))) (node (node (node (lf 1188959098322862084) (lf 9150404801462079504412) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 93696104730989123407855638) (lf 9298240000213807661152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008927827197264028) (lf 74774038741000) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 8658067577)) (node (node (lf 1237139) (lf 123158993305640) (lf 1237139) (lf 1237139)) (node (lf 516151) (lf 12818677772) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 1098979471933243404) (lf 16577798375) (lf 16577798375)) (lf 3506485)) (node (node (lf 1826977) (lf 105565599039546) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 118760074313770) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 1044926380263669798) (lf 16846332147) (lf 16846332147)) (lf 3211625)) (node (node (lf 10920940896786378440712) (lf 136355548954736) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 135804250415303) (lf 1044957722384859206) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956185273) (lf 9003002018643323879512) (lf 141303956185273) (lf 141303956185273)) (lf 13825761358)))) (node (node (node (node (lf 155655) (lf 9664004112) (lf 155655) (lf 155655)) (node (lf 1581201) (lf 1080987069562355808) (lf 1581201) (lf 1581201)) (node (lf 16711950553) (lf 1044957723190165586) (lf 16711950553) (lf 16711950553)) (lf 16846119099)) (node (node (lf 1206980094371930116) (lf 1008892084881096732) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 66524279136297) (lf 860288693024784392) (lf 66524279136297) (lf 66524279136297)) (node (lf 9445746397716005191840) (lf 7305739390291907379208) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3187075)) (node (node (lf 1777849) (lf 123156980039726) (lf 1777849) (lf 1777849)) (node (lf 1663171) (lf 122609640030244) (lf 1663171) (lf 1663171)) (node (lf 136355080093924) (lf 828760191729549348) (lf 136355080093924) (lf 136355080093924)) (lf 3342661)) (node (node (lf 1319057) (lf 138551351017536) (lf 1319057) (lf 1319057)) (node (lf 8781650092016033906830) (lf 122607492759602) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 9002893911361545863218) (lf 139104933028021) (lf 139104933028021)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 117657408552976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816619585683) (lf 8855419053356566134862) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 1044956066809110620) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249050845)) (node (node (lf 1140957193) (lf 112162400288808) (lf 1140957193) (lf 1140957193)) (node (lf 67623924949035) (lf 105012488142856) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 8117513223126915891208) (lf 1892515) (lf 1892515)) (lf 3424531)) (node (node (lf 12550627467) (lf 1135019268364009524) (lf 12550627467) (lf 12550627467)) (node (lf 12027664488512300269574) (lf 1004400584578973734) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441600868458) (lf 1098986069003108388) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3424597)) (node (node (lf 10773348921001831055364) (lf 16107798640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605361377491) (lf 101162318291000) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 8560199078488010473528) (lf 16712130743) (lf 16712130743)) (lf 864780748316999696))) (node (node (node (lf 9597689991) (lf 9298140877041540218896) (lf 9597689991) (lf 9597689991)) (node (lf 12416622771) (lf 1135043453861691476) (lf 12416622771) (lf 12416622771)) (node (lf 12839366271999406669852) (lf 882780298318807048) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2105535)) (node (node (lf 12013756563) (lf 1008911876090232872) (lf 12013756563) (lf 12013756563)) (node (lf 1581237) (lf 108858027065356) (lf 1581237) (lf 1581237)) (node (lf 15638241477) (lf 1044926379994693644) (lf 15638241477) (lf 15638241477)) (lf 3424553)) (node (node (lf 270359) (lf 123157516910646) (lf 270359) (lf 270359)) (node (lf 12175328519691862294538) (lf 91266713640998) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8855513644349823500462) (lf 9002812839971183280166) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375457)) (node (node (lf 8486322024707295297670) (lf 119861129461846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045637) (lf 107764958199876) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445145505848) (lf 8117513256112264724548) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 12215148598))) (node (node (node (lf 9731907719) (lf 13691486236) (lf 9731907719) (lf 9731907719)) (node (lf 135802102669491) (lf 115461539487826) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 7231871349203642138632) (lf 1826911) (lf 1826911)) (lf 8658034801)) (node (node (lf 12282159251) (lf 136347495596072) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 134155384815628) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 1098997064119549964) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 1826971) (lf 119859250413626) (lf 1826971) (lf 1826971)) (node (lf 13758972100) (lf 14966161450) (lf 13758972100) (lf 13758972100)) (node (lf 16577880243) (lf 1098976173398310954) (lf 16577880243) (lf 16577880243)) (lf 3178861)) (node (node (lf 10994736874783047434250) (lf 1008919579919646798) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798002144061571270) (lf 1099000917913403462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 1099005860212736104) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 13690896419)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134986279256391696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 1135043459230433400) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1099000918718709842) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70926889558125)) (node (node (lf 9731956875) (lf 9298140883638609985564) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023593) (lf 1004411577682149384) (lf 66524816023593) (lf 66524816023593)) (node (lf 876647) (lf 8117396129536604045320) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 14564139145) (lf 7084369478396991160372) (lf 14564139145) (lf 14564139145)) (node (lf 1459212463387459588) (lf 120952655151140) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449976939) (lf 882806686598234148) (lf 7449976939) (lf 7449976939)) (lf 3342663)) (node (node (lf 15101075617) (lf 1080969471202066496) (lf 15101075617) (lf 15101075617)) (node (lf 7584096273) (lf 1004410481391730744) (lf 7584096273) (lf 7584096273)) (node (lf 1135043461982863540) (lf 1098976173398786098) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 136349106503696) (lf 4630585349) (lf 4630585349)) (node (lf 8929043885775664726162) (lf 9298167932724164952142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810525) (lf 1098999263142862940) (lf 1810525) (lf 1810525)) (lf 1056887)) (node (node (lf 87970662170760) (lf 1135007169977434152) (lf 87970662170760) (lf 87970662170760)) (node (lf 16845856947) (lf 1099000913752653832) (lf 16845856947) (lf 16845856947)) (node (lf 1876069) (lf 8560280116893024223240) (lf 1876069) (lf 1876069)) (lf 3490077)) (node (node (lf 1286173) (lf 8265123228703135580212) (lf 1286173) (lf 1286173)) (node (lf 118211393151111) (lf 1004410480183771174) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 1044956066809085988) (lf 7584210991) (lf 7584210991)) (lf 3277145)) (node (node (lf 30239724216359) (lf 117661569302606) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089988771729391762) (lf 891820484734795844) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781943) (lf 8117513249515194957880) (lf 16577781943) (lf 16577781943)) (lf 98960543219752))) (node (node (node (lf 11208351879) (lf 112160655343644) (lf 11208351879) (lf 11208351879)) (node (lf 1515701) (lf 9298140915524447191126) (lf 1515701) (lf 1515701)) (node (lf 123709890977949) (lf 74769609555976) (lf 123709890977949) (lf 123709890977949)) (lf 2056383)) (node (node (lf 1482899) (lf 13825065000) (lf 1482899) (lf 1482899)) (node (lf 2072769) (lf 122609640030220) (lf 2072769) (lf 2072769)) (node (lf 7047274567) (lf 972875381952888844) (lf 7047274567) (lf 7047274567)) (lf 3408175)) (node (node (lf 188431) (lf 963882482657837110) (lf 188431) (lf 188431)) (node (lf 129207314784459) (lf 105015306240042) (lf 129207314784459) (lf 129207314784459)) (node (lf 17248952553) (lf 8560118003799113007142) (lf 17248952553) (lf 17248952553)) (lf 3514795)) (node (node (lf 31338833174537) (lf 138552827412566) (lf 31338833174537) (lf 31338833174537)) (node (lf 48934106587207) (lf 1098986069003329604) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 9002983993249698086980) (lf 136905775554745) (lf 136905775554745)) (lf 864793393975787578))) (node (node (node (lf 2885787659) (lf 119857237147676) (lf 2885787659) (lf 2885787659)) (node (lf 135801968418983) (lf 127556167467103) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 747672312182259720) (lf 778319) (lf 778319)) (lf 8657838145)) (node (node (lf 14429905047) (lf 1008926169741606952) (lf 14429905047) (lf 14429905047)) (node (lf 1441222253865320504) (lf 14965620772) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 9076870068535266164902) (lf 828753594659684388) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3350935)) (node (node (lf 1564815) (lf 138550948364346) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 1004403883919212594) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 1044936275599491114) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3342701)) (node (node (lf 61026049810471) (lf 119860458373204) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 1004423676739420234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056315) (lf 117653516222499)))) (node (node (node (node (lf 1335429) (lf 102264245534736) (lf 1335429) (lf 1335429)) (node (lf 32439284424723) (lf 1080977167783460942) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 1044953867785855064) (lf 138003542139091) (lf 138003542139091)) (lf 14020102025499227553884)) (node (node (lf 11745222795) (lf 11677319208) (lf 11745222795) (lf 11745222795)) (node (lf 12953526455) (lf 1004418174752014344) (lf 12953526455) (lf 12953526455)) (node (lf 106994141370981130044981282) (lf 7453367386077380771848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 6107144219) (lf 12080283700) (lf 6107144219) (lf 6107144219)) (node (lf 125907840311429) (lf 127558314950692) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181262891) (lf 972878680487821348) (lf 7181262891) (lf 7181262891)) (lf 3211601)) (node (node (lf 352291) (lf 8265123235300205346880) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 1004418177973239864) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8560172056890246201400) (lf 2023543) (lf 2023543)) (lf 3359103))) (node (node (node (lf 1122437) (lf 1117004867438575632) (lf 1122437) (lf 1122437)) (node (lf 31339638579237) (lf 1008926169741606996) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718605909) (lf 1099005865245966440) (lf 68725718605909) (lf 68725718605909)) (lf 974959)) (node (node (lf 5570453523) (lf 102260219002920) (lf 5570453523) (lf 5570453523)) (node (lf 12953542837) (lf 105014500835340) (lf 12953542837) (lf 12953542837)) (node (lf 7047258149) (lf 97859890610188) (lf 7047258149) (lf 7047258149)) (lf 3178789)) (node (node (lf 1279072873855819788) (lf 864791189650931766) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1035945575395639430) (lf 1004418176765280294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 134148204101668) (lf 16175194343) (lf 16175194343)) (lf 3490139)) (node (node (lf 56628540203047) (lf 136353267253326) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933972369477) (lf 945863680263340100) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077785) (lf 972878681830260792) (lf 66528306077785) (lf 66528306077785)) (lf 819754092724666420))) (node (node (node (lf 13356032135) (lf 1116978477548240924) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 9150593986731289870426) (lf 1499191) (lf 1499191)) (node (lf 123709890863261) (lf 909801896485879816) (lf 123709890863261) (lf 123709890863261)) (lf 1958111)) (node (node (lf 98966516678788) (lf 15033172008) (lf 98966516678788) (lf 98966516678788)) (node (lf 1135012671697354908) (lf 120952655151116) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7986798631) (lf 972878680487821324) (lf 7986798631) (lf 7986798631)) (lf 3162419)) (node (node (lf 1319067) (lf 1135007169977679926) (lf 1319067) (lf 1319067)) (node (lf 8634058124478226456770) (lf 107758515421226) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679219) (lf 9002893904764476096550) (lf 7852679219) (lf 7852679219)) (lf 3342691)) (node (node (lf 57728185999397) (lf 138553095848026) (lf 57728185999397) (lf 57728185999397)) (node (lf 103366625961301253300994070) (lf 1004421477447696454) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641238745) (lf 1098986069003436100) (lf 136905641238745) (lf 136905641238745)) (lf 1116998271643877440))) (node (node (node (lf 80396297311661228071944203) (lf 138548935098396) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9076653869361651826838) (lf 122604673400840) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 909801896485928968) (lf 1827023) (lf 1827023)) (lf 17249018097)) (node (node (lf 12416376969) (lf 6715425586424339398702) (lf 12416376969) (lf 12416376969)) (node (lf 1581217) (lf 107764957872164) (lf 1581217) (lf 1581217)) (node (lf 13282160193960349040680) (lf 972868784883023908) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506497)) (node (node (lf 2214830097) (lf 13691781184) (lf 2214830097) (lf 2214830097)) (node (lf 131405532717255) (lf 1004413779524010034) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 7305739413381651562546) (lf 68727597867061) (lf 68727597867061)) (lf 3309941)) (node (node (lf 16040452263) (lf 138552156323924) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 1098989367538212938) (lf 66526963769431) (lf 66526963769431)) (lf 16980599027) (lf 1008926174237950042))))) (node (node (node (node (node (lf 90117) (lf 8264843985735028801552) (lf 90117) (lf 90117)) (node (lf 1433745) (lf 1008926176989413466) (lf 1433745) (lf 1433745)) (node (lf 136904298930391) (lf 990907373118521426) (lf 136904298930391) (lf 136904298930391)) (lf 16846315707)) (node (node (lf 1206973497100812292) (lf 1135019266753396764) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 66524279136309) (lf 1004393985495842824) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890961569) (lf 7969795155348894924808) (lf 123709890961569) (lf 123709890961569)) (lf 17248821441)) (node (node (lf 1777825) (lf 13691633710) (lf 1777825) (lf 1777825)) (node (lf 680003) (lf 111057050353700) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 101158828195876) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227973)) (node (node (lf 6510092321) (lf 123158187999296) (lf 6510092321) (lf 6510092321)) (node (lf 999912930287337614) (lf 1044932977064927282) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028083) (lf 9002839868166017318962) (lf 139104933028083) (lf 139104933028083)) (lf 3449251))) (node (node (node (lf 1335435) (lf 13691387920) (lf 1335435) (lf 1335435)) (node (lf 102816619602099) (lf 9150548944137946316878) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855819) (lf 1098997069152944216) (lf 138003407855819) (lf 138003407855819)) (lf 16980599005)) (node (node (lf 7600842263877932630150) (lf 837769590141796392) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1116998273120780468) (lf 1044940126038065160) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876131) (lf 8560199052099731406856) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 14698127515) (lf 136351522422836) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 134155384815652) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 972885277557686308) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162451)) (node (node (lf 55528894308389) (lf 14362968150) (lf 55528894308389) (lf 55528894308389)) (node (lf 102158438020456222141603906) (lf 1044936275599810616) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 8560181064089500958776) (lf 16712130803) (lf 16712130803)) (lf 136350381572163))) (node (node (node (lf 4764803079) (lf 1080943082922999824) (lf 4764803079) (lf 4764803079)) (node (lf 1387172460663054386) (lf 1117015860944044116) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 68725987057693) (lf 74769206706184) (lf 68725987057693) (lf 68725987057693)) (lf 2105591)) (node (node (lf 1728659) (lf 112163071459368) (lf 1728659) (lf 1728659)) (node (lf 1532061) (lf 107764957872140) (lf 1532061) (lf 1532061)) (node (lf 7852564517) (lf 7248052236) (lf 7852564517) (lf 7852564517)) (lf 3326245)) (node (node (lf 14832378013) (lf 113261912113206) (lf 14832378013) (lf 14832378013)) (node (lf 12175328519692063694914) (lf 1044940128051331110) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 8117369124431514189862) (lf 16040911055) (lf 16040911055)) (lf 3293533)) (node (node (lf 1035927981531652258) (lf 16107044948) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51133264076869) (lf 1004423676336767044) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445950943288) (lf 9003056044246666379320) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1135006073083625524))) (node (node (node (lf 9740061023700435124228) (lf 105563585773596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 93696104730989123407757334) (lf 9298276029010826690656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135030266232520860) (lf 1098953083654012936) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067569)) (node (node (lf 1237127) (lf 136353133035560) (lf 1237127) (lf 1237127)) (node (lf 516143) (lf 7248535564) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 1044942872669356044) (lf 15638257863) (lf 15638257863)) (lf 3359031)) (node (node (lf 1269911) (lf 13691732026) (lf 1269911) (lf 1269911)) (node (lf 121509793849541) (lf 122610311200810) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443662547) (lf 9003056034351061729318) (lf 16443662547) (lf 16443662547)) (lf 3228009)) (node (node (lf 32438747488267) (lf 138554572243056) (lf 32438747488267) (lf 32438747488267)) (node (lf 119311441649815) (lf 108858899685446) (lf 119311441649815) (lf 119311441649815)) (node (lf 136904835801273) (lf 1044953868054364248) (lf 136904835801273) (lf 136904835801273)) (lf 15033720928)))) (node (node (node (node (lf 548871) (lf 112159850037264) (lf 548871) (lf 548871)) (node (lf 1974465) (lf 1117015866581385312) (lf 1974465) (lf 1974465)) (node (lf 136354476007638) (lf 115455969452114) (lf 136354476007638) (lf 136354476007638)) (lf 9298289549712696230074)) (node (node (lf 1171471) (lf 1134992876326518812) (lf 1171471) (lf 1171471)) (node (lf 35737953542185) (lf 1004403881100640264) (lf 35737953542185) (lf 35737953542185)) (node (lf 1153045214564941984) (lf 7453313342881852227592) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3219847)) (node (node (lf 12416458889) (lf 136351119769646) (lf 12416458889) (lf 12416458889)) (node (lf 1728707) (lf 118760074313764) (lf 1728707) (lf 1728707)) (node (lf 136355549880550) (lf 882803388063301668) (lf 136355549880550) (lf 136355549880550)) (lf 3162439)) (node (node (lf 1581217) (lf 963882483328925760) (lf 1581217) (lf 1581217)) (node (lf 7584096335) (lf 1099000916571226162) (lf 7584096335) (lf 7584096335)) (node (lf 136905641205941) (lf 9002902918560800620594) (lf 136905641205941) (lf 136905641205941)) (lf 3219847))) (node (node (node (lf 1089541) (lf 119856431841296) (lf 1089541) (lf 1089541)) (node (lf 133603213631667) (lf 9150566958536455831630) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 1044957723861254236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980549853)) (node (node (lf 2214731789) (lf 100061195714600) (lf 2214731789) (lf 2214731789)) (node (lf 11585104751532957909018) (lf 74774039224328) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990891) (lf 9002956938666584981512) (lf 1990891) (lf 1990891)) (lf 3490067)) (node (node (lf 14698111115) (lf 8265069185507607035956) (lf 14698111115) (lf 14698111115)) (node (lf 12027736546106338197510) (lf 860288695038050342) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441399517284) (lf 1044946171204288548) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3408215)) (node (node (lf 88255274414891845003001860) (lf 16644669560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410953375891) (lf 122607895412792) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 909828287046959160) (lf 16577880279) (lf 16577880279)) (lf 10939924496))) (node (node (node (lf 10134560903) (lf 819740897712603164) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025331) (lf 8265123247394833252438) (lf 134702591025331) (lf 134702591025331)) (node (lf 12839492374438441861148) (lf 1044909887320064008) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2056439)) (node (node (lf 14161240211) (lf 1116998268757737512) (lf 14161240211) (lf 14161240211)) (node (lf 12953493661) (lf 122608834625548) (lf 12953493661) (lf 12953493661)) (node (lf 16443547845) (lf 1098969576328445964) (lf 16443547845) (lf 16443547845)) (lf 3162411)) (node (node (lf 778273) (lf 131953610063926) (lf 778273) (lf 778273)) (node (lf 120410416455883) (lf 122606687453222) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 7231952430489609371686) (lf 1974385) (lf 1974385)) (lf 3408225)) (node (node (lf 31338833174565) (lf 123159664394326) (lf 31338833174565) (lf 31338833174565)) (node (lf 12544308438262711230546) (lf 107759388057668) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 113643749955257345633878072) (lf 9002956971651933814852) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1080963977066709046))) (node (node (node (lf 9731907717) (lf 113260167282716) (lf 9731907717) (lf 9731907717)) (node (lf 101717107859607) (lf 118760074371160) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 7969741112153366380552) (lf 794719) (lf 794719)) (lf 8658034785)) (node (node (lf 14429642899) (lf 138546787287080) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 105014500835364) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 127550597431308) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 1237135) (lf 123157785346106) (lf 1237135) (lf 1237135)) (node (lf 14765629642) (lf 134153237332010) (lf 14765629642) (lf 14765629642)) (node (lf 16846315731) (lf 882806686598234154) (lf 16846315731) (lf 16846315731)) (lf 3195245)) (node (node (lf 10994736881380117200906) (lf 1117005970976735310) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8191327264458147414166) (lf 1004418179181199434) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9187586568371679461560) (lf 123158993854560)))) (node (node (node (node (lf 1106053) (lf 95667175669776) (lf 1106053) (lf 1106053)) (node (lf 32439284441139) (lf 963883575726997582) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 990910671653404760) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727329366109)) (node (node (lf 9731956871) (lf 9150593952646429409308) (lf 9731956871) (lf 9731956871)) (node (lf 11511056563710617616424) (lf 909801897895477256) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 942183) (lf 8560117987306438590472) (lf 942183) (lf 942183)) (lf 3318163)) (node (node (lf 972878685320429704) (lf 105565196386356) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1459221259480481796) (lf 122610311200804) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255283307) (lf 891813885987192868) (lf 8255283307) (lf 8255283307)) (lf 3162443)) (node (node (lf 1335331) (lf 1116998268757901376) (lf 1335331) (lf 1335331)) (node (lf 184725470445646) (lf 1004411580903374904) (lf 184725470445646) (lf 184725470445646)) (node (lf 1117027414004498612) (lf 7748515317645549535288) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3441021))) (node (node (node (lf 2483134469) (lf 138548129792016) (lf 2483134469) (lf 2483134469)) (node (lf 8929061900174174208146) (lf 981902372551442516) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332555817045) (lf 1099000919389798492) (lf 53332555817045) (lf 53332555817045)) (lf 1056863)) (node (node (lf 1204243) (lf 864793387331960872) (lf 1204243) (lf 1204243)) (node (lf 16845856923) (lf 12818087948) (lf 16845856923) (lf 16845856923)) (node (lf 7315726437) (lf 9003001974662858768392) (lf 7315726437) (lf 7315726437)) (lf 3522845)) (node (node (lf 1279072873855819802) (lf 9298167918430513791028) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 1035945575865442498) (lf 1004411579695415334) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927727) (lf 1098999263142838308) (lf 7449927727) (lf 7449927727)) (lf 3359067)) (node (node (lf 25841275035655) (lf 119860592590926) (lf 25841275035655) (lf 25841275035655)) (node (lf 1089990970752647314) (lf 1004411581708681284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577650871) (lf 9002956965054864048184) (lf 16577650871) (lf 16577650871)) (lf 1335336))) (node (node (node (lf 13355835527) (lf 85767544438812) (lf 13355835527) (lf 13355835527)) (node (lf 16443187381) (lf 8855446079352376918102) (lf 16443187381) (lf 16443187381)) (node (lf 139103053766861) (lf 801715503818375176) (lf 139103053766861) (lf 139103053766861)) (lf 2023663)) (node (node (lf 1286277) (lf 688168) (lf 1286277) (lf 1286277)) (node (lf 1482909) (lf 118760074313740) (lf 1482909) (lf 1482909)) (node (lf 7047274535) (lf 1098976173398310924) (lf 7047274535) (lf 7047274535)) (lf 3440943)) (node (node (lf 778263) (lf 1117004869988712502) (lf 778263) (lf 778263)) (node (lf 120410282221707) (lf 105015708942378) (lf 120410282221707) (lf 120410282221707)) (node (lf 140753663541480) (lf 828753598149492774) (lf 140753663541480) (lf 140753663541480)) (lf 3539297)) (node (node (lf 57728185999399) (lf 123159932829786) (lf 57728185999399) (lf 57728185999399)) (node (lf 65426915254343) (lf 1099000917779185732) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775456473) (lf 9003002007648207601732) (lf 136905775456473) (lf 136905775456473)) (lf 1008908582051905594))) (node (node (node (lf 5033271307) (lf 123155772080156) (lf 5033271307) (lf 5033271307)) (node (lf 7010591510958326464662) (lf 12818677855) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 9002758780282980319240) (lf 1843423) (lf 1843423)) (lf 17249050873)) (node (node (lf 1237129) (lf 1117015860944044072) (lf 1237129) (lf 1237129)) (node (lf 11806492703664705568800) (lf 122607492284452) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 882796790993436708) (lf 1908841) (lf 1908841)) (lf 3375425)) (node (node (lf 1826959) (lf 1008908577555513402) (lf 1826959) (lf 1826959)) (node (lf 5302214727) (lf 882810542271004722) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 1098979471933243434) (lf 2007157) (lf 2007157)) (lf 3285391)) (node (node (lf 11142328850567594852366) (lf 123158993305684) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1777753) (lf 1044946171204460618) (lf 1777753) (lf 1777753)) (lf 8389615707) (lf 123156241842260)))) (node (node (node (node (lf 1138823) (lf 105562780467216) (lf 1138823) (lf 1138823)) (node (lf 63225878470707) (lf 1117005965339295822) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 1044957723592818776) (lf 121510733439131) (lf 121510733439131)) (lf 14020088513050675347548)) (node (node (lf 13892706443) (lf 819754091852234792) (lf 13892706443) (lf 13892706443)) (node (lf 136902151184567) (lf 972852292678778888) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892581) (lf 8117450172732132589576) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 3959644179) (lf 117659824472116) (lf 3959644179) (lf 3959644179)) (node (lf 125358017388738) (lf 12818677796) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040943819) (lf 990893079265738788) (lf 16040943819) (lf 16040943819)) (lf 3244369)) (node (node (lf 417827) (lf 9150593972437638709312) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 972882535221231672) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147495) (lf 882806689282687032) (lf 8121147495) (lf 8121147495)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 927820693713305616) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864371) (lf 1080983764853276756) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398294557) (lf 1099005860212703327) (lf 51133398294557) (lf 51133398294557)) (lf 974943)) (node (node (lf 10109185075051814371347) (lf 1008908577555300392) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1581243) (lf 122606686879756) (lf 1581243) (lf 1581243)) (node (lf 7852630117) (lf 101158828146700) (lf 7852630117) (lf 7852630117)) (lf 3195173)) (node (node (lf 1286299) (lf 8265006136212335362102) (lf 1286299) (lf 1286299)) (node (lf 8486466157489704943750) (lf 972882534013272102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 828753594659717158) (lf 16175194319) (lf 16175194319)) (lf 3539291)) (node (node (lf 56628003266567) (lf 138552290541646) (lf 56628003266567) (lf 56628003266567)) (node (lf 64327403610195) (lf 1004418178778546244) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306077753) (lf 9002983986652628320312) (lf 66528306077753) (lf 66528306077753)) (lf 864790095440904244))) (node (node (node (lf 1122313) (lf 95667980976156) (lf 1122313) (lf 1122313)) (node (lf 31339772796967) (lf 9298167939321234718810) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218653) (lf 972852292208590856) (lf 139103322218653) (lf 139103322218653)) (lf 1958079)) (node (node (lf 1237015) (lf 16107044904) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 122610311200780) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 990893079265738764) (lf 6912794663) (lf 6912794663)) (lf 3309875)) (node (node (lf 1319063) (lf 8043744286519220420662) (lf 1319063) (lf 1319063)) (node (lf 8043708269824413548682) (lf 122608700391466) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986896947) (lf 7969885243834116915238) (lf 7986896947) (lf 7986896947)) (lf 3424615)) (node (node (lf 57727112224777) (lf 131956428636256) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215151126) (lf 990900776048754758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238713) (lf 8117540285406610391122) (lf 136905641238713) (lf 136905641238713)) (lf 1135012670153392192))) (node (node (node (lf 13624270987) (lf 112160655704092) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 105012487553032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1044909887320309768) (lf 1843297) (lf 1843297)) (lf 17249018081)) (node (node (lf 14563860617) (lf 100067235512366) (lf 14563860617) (lf 14563860617)) (node (lf 2105537) (lf 107758515421220) (lf 2105537) (lf 2105537)) (node (lf 13282196222757368004648) (lf 990883183660941348) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522881)) (node (node (lf 4362346525) (lf 113262583201856) (lf 4362346525) (lf 4362346525)) (node (lf 113813078204559) (lf 1004418177570586674) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 7969822200036403380274) (lf 66528305913909) (lf 66528305913909)) (lf 3342709)) (node (node (lf 16040452239) (lf 981902380201885782) (lf 16040452239) (lf 16040452239)) (node (lf 66526963769429) (lf 1099000918181838922) (lf 66526963769429) (lf 66526963769429)) (lf 16980599019) (lf 1135030262339436640))))) (node (node (node (node (node (lf 548869) (lf 8855139796094808195088) (lf 548869) (lf 548869)) (node (lf 1974447) (lf 1080983771027472474) (lf 1974447) (lf 1974447)) (node (lf 15101272279) (lf 1004423677276291154) (lf 15101272279) (lf 15101272279)) (lf 16846250203)) (node (node (lf 1206980094371930122) (lf 963856087936303132) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35737953558569) (lf 122604673646600) (lf 35737953558569) (lf 35737953558569)) (node (lf 1153045214564942040) (lf 9002812823478508863496) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 9482761497348356702400)) (node (node (lf 1515657) (lf 113261375242286) (lf 1515657) (lf 1515657)) (node (lf 1614019) (lf 122609103093796) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465828) (lf 127550328487972) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260741)) (node (node (lf 1319069) (lf 131954281152576) (lf 1319069) (lf 1319069)) (node (lf 1071978770998050958) (lf 1044957721042681906) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641320629) (lf 7969876243231931924530) (lf 136905641320629) (lf 136905641320629)) (lf 3506553))) (node (node (node (lf 1597579) (lf 113259361976336) (lf 1597579) (lf 1597579)) (node (lf 100617462112403) (lf 9298122896727891165262) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410684874907) (lf 1098997064119607384) (lf 120410684874907) (lf 120410684874907)) (lf 141304224719069)) (node (node (lf 1187857) (lf 864791188308672552) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 1044909887320743944) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 909801898767892488) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 12550627475) (lf 138550545711156) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 105014500868134) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408036) (lf 1044942872669356068) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227987)) (node (node (lf 10773132748219717271556) (lf 14631403610) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 102158438002440724053245970) (lf 1044957721445335096) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 9002902921859335503928) (lf 16712130791) (lf 16712130791)) (lf 810737552788455440))) (node (node (node (lf 2617434119) (lf 1116971880478834704) (lf 2617434119) (lf 2617434119)) (node (lf 1387172460663054372) (lf 1135030259721961556) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 68725718556701) (lf 747672307484426248) (lf 68725718556701) (lf 68725718556701)) (lf 2105583)) (node (node (lf 12013723795) (lf 105558753935400) (lf 12013723795) (lf 12013723795)) (node (lf 2072763) (lf 107758515421196) (lf 2072763) (lf 2072763)) (node (lf 6778560549) (lf 134148203511820) (lf 6778560549) (lf 6778560549)) (lf 3162407)) (node (node (lf 1810589) (lf 12214501430) (lf 1810589) (lf 1810589)) (node (lf 12175256455500754599946) (lf 1044957720237375526) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 8560090982201348735014) (lf 16040911023) (lf 16040911023)) (lf 3342685)) (node (node (lf 1035923583015338118) (lf 16643981396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327672078421) (lf 1044942872669577284) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950812216) (lf 1098979471933669432) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 837769597188259894))) (node (node (node (lf 1188972292462395396) (lf 8265006121918684200988) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 101717107957927) (lf 105012488036360) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135028616763637916) (lf 747672307753074696) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 8658067553)) (node (node (lf 1499287) (lf 138552156323880) (lf 1499287) (lf 1499287)) (node (lf 1581247) (lf 14966161420) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 1098993765584617484) (lf 15638257831) (lf 15638257831)) (lf 3424567)) (node (node (lf 1269903) (lf 113262180548666) (lf 1269903) (lf 1269903)) (node (lf 120960038027460) (lf 127550328922154) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662515) (lf 1098969576329019430) (lf 16443662515) (lf 16443662515)) (lf 3309929)) (node (node (lf 58827831894059) (lf 138555109113976) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804116164807) (lf 122608834936902) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360920) (lf 9003056061838852423768) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 16107462768)))) (node (node (node (node (lf 155659) (lf 79170474672144) (lf 155659) (lf 155659)) (node (lf 1974417) (lf 1135030265090900064) (lf 1974417) (lf 1974417)) (node (lf 1794139) (lf 122609640243282) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 3154255887) (lf 8265123215508996046876) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023605) (lf 882780300131205128) (lf 66524816023605) (lf 66524816023605)) (node (lf 1153045214564909216) (lf 7748461248061741924360) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227907)) (node (node (lf 14563942537) (lf 138550143057966) (lf 14563942537) (lf 14563942537)) (node (lf 1613893) (lf 118753631862820) (lf 1613893) (lf 1613893)) (node (lf 136355549880548) (lf 990889780730806308) (lf 136355549880548) (lf 136355549880548)) (lf 3211591)) (node (node (lf 1843361) (lf 1117004870659801152) (lf 1843361) (lf 1843361)) (node (lf 6510206993) (lf 882810542673657912) (lf 6510206993) (lf 6510206993)) (node (lf 1135043461982863588) (lf 8560262125584258891826) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3375485))) (node (node (node (lf 872488965) (lf 123154966773776) (lf 872488965) (lf 872488965)) (node (lf 6863008549520194945170) (lf 9298140911126400680014) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029609626) (lf 120953527591004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153060609606975708)) (node (node (lf 9731956873) (lf 1008906378532012072) (lf 9731956873) (lf 9731956873)) (node (lf 11585104751532957843482) (lf 122604674187272) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990819) (lf 8560262102494514708488) (lf 1990819) (lf 1990819)) (lf 3375389)) (node (node (lf 14698373275) (lf 1008905279020630068) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504384708614) (lf 1004403883113906214) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639378441600868452) (lf 1044953867785797668) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3424599)) (node (node (lf 10773348927598900822020) (lf 16913105020) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1089990970954113218) (lf 1098983324787834936) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880247) (lf 9002920936257845018680) (lf 16577880247) (lf 16577880247)) (lf 1116982327450206224))) (node (node (node (lf 11208302727) (lf 864776894657396764) (lf 11208302727) (lf 11208302727)) (node (lf 1482931) (lf 8855419057754612645974) (lf 1482931) (lf 1482931)) (node (lf 123709890977997) (lf 74774038544392) (lf 123709890977997) (lf 123709890977997)) (lf 2056431)) (node (node (lf 14161436819) (lf 1135012667535654952) (lf 14161436819) (lf 14161436819)) (node (lf 16980123829) (lf 111057050353676) (lf 16980123829) (lf 16980123829)) (node (lf 134155989721284) (lf 101158828195852) (lf 134155989721284) (lf 134155989721284)) (lf 3309867)) (node (node (lf 221207) (lf 136351656640566) (lf 221207) (lf 221207)) (node (lf 129206509478091) (lf 1098983323579875366) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194665) (lf 7969822193439333613606) (lf 7584194665) (lf 7584194665)) (lf 3440993)) (node (node (lf 22542605918217) (lf 131955757547606) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544308436063486623812) (lf 122608700719172) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905775554793) (lf 8117540277710028996676) (lf 136905775554793) (lf 136905775554793)) (lf 1116992774085738550))) (node (node (node (lf 79174032212100) (lf 10469670940) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802102669479) (lf 122610311200831) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 8117315064743311228936) (lf 778331) (lf 778331)) (lf 8658034753)) (node (node (lf 12282159239) (lf 981902372551442472) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 122606686879780) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 1099005860212703244) (lf 16577781927) (lf 16577781927)) (lf 3440955)) (node (node (lf 1564823) (lf 131953878499386) (lf 1564823) (lf 1564823)) (node (lf 120960038027460) (lf 134155384815658) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846315699) (lf 909828284765110314) (lf 16846315699) (lf 16846315699)) (lf 3244397)) (node (node (lf 1433647) (lf 1135020369486250062) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 972888576562495562) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445854497302006923448) (lf 1008919577168183374)))) (node (node (node (node (lf 1138821) (lf 98965710602256) (lf 1138821) (lf 1138821)) (node (lf 32439150206995) (lf 981897974504915022) (lf 32439150206995) (lf 32439150206995)) (node (lf 104576584825607806998102042) (lf 1004423677678944344) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 114852675792889672658419804)) (node (node (lf 11745239183) (lf 9298167905236374257692) (lf 11745239183) (lf 11745239183)) (node (lf 94300641436780481776877608) (lf 1004413776705437704) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 942187) (lf 828737105475076104) (lf 942187) (lf 942187)) (lf 3326211)) (node (node (lf 1269787) (lf 13691682868) (lf 1269787) (lf 1269787)) (node (lf 11953940565910645915652) (lf 127556167467044) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 909828284765110308) (lf 7315742795) (lf 7315742795)) (lf 3195211)) (node (node (lf 303139) (lf 1135012667535818816) (lf 303139) (lf 303139)) (node (lf 184724396556304) (lf 1004413779926663224) (lf 184724396556304) (lf 184724396556304)) (node (lf 1135041812513980596) (lf 7969876246530466807864) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3506557))) (node (node (node (lf 4630618117) (lf 112159850397712) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273685835922) (lf 1008923970718318676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 127550597431391) (lf 68725987057755) (lf 68725987057755)) (lf 1007735)) (node (node (lf 3422740499) (lf 12482723880) (lf 3422740499) (lf 3422740499)) (node (lf 138001260109979) (lf 6375637004) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852597349) (lf 1044909887589253128) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 10478164982626875817996) (lf 105565330604086) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 963883583311200390) (lf 909832139229970470) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 127550597431332) (lf 7449731119) (lf 7449731119)) (lf 3391835)) (node (node (lf 56628003282983) (lf 123159127523406) (lf 56628003282983) (lf 56628003282983)) (node (lf 8929206034056095482002) (lf 909834883244310596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 8117540271112959230008) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 11678277678))) (node (node (node (lf 11208417415) (lf 981870486713860124) (lf 11208417415) (lf 11208417415)) (node (lf 16443187381) (lf 9298167937122211463254) (lf 16443187381) (lf 16443187381)) (node (lf 121510733389981) (lf 828737101985251336) (lf 121510733389981) (lf 121510733389981)) (lf 2023647)) (node (node (lf 1482909) (lf 14362001448) (lf 1482909) (lf 1482909)) (node (lf 2072757) (lf 118753631862796) (lf 2072757) (lf 2072757)) (node (lf 7449927719) (lf 882806686598234124) (lf 7449927719) (lf 7449927719)) (lf 3457327)) (node (node (lf 778255) (lf 1008906378532257846) (lf 778255) (lf 778255)) (node (lf 129207314800843) (lf 122607894986794) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 9002839861568947552294) (lf 1990771) (lf 1990771)) (lf 3162467)) (node (node (lf 57727112241161) (lf 131956025983066) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426781003847) (lf 1004413780866187334) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775456441) (lf 1044942872938086468) (lf 136905775456441) (lf 136905775456441)) (lf 12886237248))) (node (node (node (lf 2885902347) (lf 131951865233436) (lf 2885902347) (lf 2885902347)) (node (lf 9076653869361651925158) (lf 134153237332063) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 828737101985300488) (lf 1827035) (lf 1827035)) (lf 17249050865)) (node (node (lf 1515671) (lf 1135030259721961512) (lf 1515671) (lf 1515671)) (node (lf 1441222253865320480) (lf 105015708942372) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528037642281) (lf 891803990382395428) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)) (node (node (lf 8191210140627507527822) (lf 1135009369000935482) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7449731147) (lf 1004410480989077554) (lf 7449731147) (lf 7449731147)) (node (lf 68727329415221) (lf 1044942872669356074) (lf 68727329415221) (lf 68727329415221)) (lf 3482023)) (node (node (lf 11142328850567594819598) (lf 131955086458964) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332287348821) (lf 1044957722653294666) (lf 53332287348821) (lf 53332287348821)) (lf 8389615675) (lf 131948912214051)))) (node (node (node (node (lf 1204359) (lf 918839886764048400) (lf 1204359) (lf 1204359)) (node (lf 63225878437907) (lf 1135020364117213262) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139083) (lf 118760074477656) (lf 138003542139083) (lf 138003542139083)) (lf 14020102025498824900700)) (node (node (lf 11745222791) (lf 864790088797028392) (lf 11745222791) (lf 11745222791)) (node (lf 16711622839) (lf 1004421473286946824) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 8560172030501967134728) (lf 1925349) (lf 1925349)) (lf 3326217)) (node (node (lf 6107389979) (lf 119858847760436) (lf 6107389979) (lf 6107389979)) (node (lf 112163408068740) (lf 7248535588) (lf 112163408068740) (lf 112163408068740)) (node (lf 16846250187) (lf 1044936275599491108) (lf 16846250187) (lf 16846250187)) (lf 3260753)) (node (node (lf 1368227) (lf 9298167925027583557696) (lf 1368227) (lf 1368227)) (node (lf 63228026216531) (lf 1004421476508172344) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 9002893914660080746552) (lf 8121147479) (lf 8121147479)) (lf 3408255))) (node (node (node (lf 1613957) (lf 963849490866536464) (lf 1613957) (lf 1613957)) (node (lf 64324987412517) (lf 1117012562409111636) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605853) (lf 1099005867393450088) (lf 68725718605853) (lf 68725718605853)) (lf 909407)) (node (node (lf 1237139) (lf 1116994970222805032) (lf 1237139) (lf 1237139)) (node (lf 16980123835) (lf 97862910623756) (lf 16980123835) (lf 16980123835)) (node (lf 7315693637) (lf 107756703219724) (lf 7315693637) (lf 7315693637)) (lf 3227941)) (node (node (lf 14832345243) (lf 9150449851752004452406) (lf 14832345243) (lf 14832345243)) (node (lf 1663051) (lf 1004421475300212774) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 1044926379994726438) (lf 16175194287) (lf 16175194287)) (lf 3178845)) (node (node (lf 88859811120682653817520134) (lf 14362001492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132995625029) (lf 972885278027612228) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305946681) (lf 8560280143281303289912) (lf 66528305946681) (lf 66528305946681)) (lf 927840490224205876))) (node (node (node (lf 22541129293831) (lf 98966515908636) (lf 22541129293831) (lf 22541129293831)) (node (lf 65424633258023) (lf 9298239996915272777818) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053652125) (lf 990866690986508296) (lf 139103053652125) (lf 139103053652125)) (lf 9445859000902036996286)) (node (node (lf 5838659603) (lf 16643981352) (lf 5838659603) (lf 5838659603)) (node (lf 532543) (lf 127550328922124) (lf 532543) (lf 532543)) (node (lf 108203214782563847118569510) (lf 1044936275599491084) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3375413)) (node (node (lf 1319055) (lf 8265123229802647207990) (lf 1319055) (lf 1319055)) (node (lf 8634004080183119200394) (lf 122609103093802) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7718199347) (lf 8560262118987189125158) (lf 7718199347) (lf 7718199347)) (lf 3506535)) (node (node (lf 57728185999369) (lf 136354475212896) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311441748167) (lf 1004423676470984774) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641107641) (lf 9002984000946279481426) (lf 136905641107641) (lf 136905641107641)) (lf 1671331))) (node (node (node (lf 13624369291) (lf 963882480913006620) (lf 13624369291) (lf 13624369291)) (node (lf 1515577) (lf 74773166325768) (lf 1515577) (lf 1515577)) (node (lf 6510321753) (lf 74774038790152) (lf 6510321753) (lf 6510321753)) (lf 17249018049)) (node (node (lf 14564139159) (lf 102266258800686) (lf 14564139159) (lf 14564139159)) (node (lf 565315) (lf 122608700391460) (lf 565315) (lf 565315)) (node (lf 13282196226605860028456) (lf 1044926379994693668) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3547567)) (node (node (lf 6509830173) (lf 12885590080) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717199) (lf 972882534818578482) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329169461) (lf 8117396152626348228658) (lf 68727329169461) (lf 68727329169461)) (lf 3252619)) (node (node (lf 131403384938639) (lf 1080981572004216918) (lf 131403384938639) (lf 131403384938639)) (node (lf 12691900407449987498068) (lf 972892981051457618) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 16980599003) (lf 702640709391581200))))) (node (node (node (node (node (lf 90119) (lf 864770297587630096) (lf 90119) (lf 90119)) (node (lf 16174817455) (lf 1135026966556016730) (lf 16174817455) (lf 16174817455)) (node (lf 16711885015) (lf 1044950569250971730) (lf 16711885015) (lf 16711885015)) (lf 16846250171)) (node (node (lf 1206980094170578948) (lf 981870486714220572) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 66524816023607) (lf 1004400582565707784) (lf 66524816023607) (lf 66524816023607)) (node (lf 1013431976714764448) (lf 7231952413996934955016) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162371)) (node (node (lf 1777801) (lf 11677630510) (lf 1777801) (lf 1777801)) (node (lf 1630403) (lf 115455096930340) (lf 1630403) (lf 1630403)) (node (lf 131957033582820) (lf 134148203560996) (lf 131957033582820) (lf 131957033582820)) (lf 3293509)) (node (node (lf 15100813469) (lf 136352327729216) (lf 15100813469) (lf 15100813469)) (node (lf 1071978770998018190) (lf 97863783407666) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028069) (lf 8560172053591711318066) (lf 139104933028069) (lf 139104933028069)) (lf 3539321))) (node (node (node (lf 1335443) (lf 9664364560) (lf 1335443) (lf 1335443)) (node (lf 133602945179827) (lf 8265123242996786741326) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029675210) (lf 1099000919121363032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050869)) (node (node (lf 18143082815497) (lf 12214255656) (lf 18143082815497) (lf 18143082815497)) (node (lf 32439015923739) (lf 1044957718224109576) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 7969939270536971042824) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 14698111123) (lf 112162266316852) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504854511682) (lf 860285396503117862) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639371844329750628) (lf 107759387836452) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3277139)) (node (node (lf 10773348927599102173218) (lf 15034056800) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 102158438020455122562727954) (lf 105015709368376) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 7969903268128231079992) (lf 16712130775) (lf 16712130775)) (lf 819744752043212816))) (node (node (node (lf 4765048839) (lf 1134986279256752144) (lf 4765048839) (lf 4765048839)) (node (lf 12416622771) (lf 1117024657037197396) (lf 12416622771) (lf 12416622771)) (node (lf 12839492374438441861204) (lf 828737101985054728) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2105567)) (node (node (lf 14161207443) (lf 981890277923356712) (lf 14161207443) (lf 14161207443)) (node (lf 16980074653) (lf 122608700391436) (lf 16980074653) (lf 16980074653)) (node (lf 16443580645) (lf 828753594659684364) (lf 16443580645) (lf 16443580645)) (lf 3326247)) (node (node (lf 270363) (lf 117659958689846) (lf 270363) (lf 270363)) (node (lf 12175328513094792527882) (lf 105014501408806) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 801732000385220646) (lf 16040714415) (lf 16040714415)) (lf 3318163)) (node (node (lf 1035927981061849222) (lf 16912449620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327403610181) (lf 1044957722250641476) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643491687329514818043960) (lf 7969939303522319876164) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 864791194952532022))) (node (node (node (lf 1188972292932182020) (lf 9150449837458353291292) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 101717107957911) (lf 107764958093380) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232406172) (lf 6789149491433807593480) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 8658067521)) (node (node (lf 1761431) (lf 123151745450024) (lf 1761431) (lf 1761431)) (node (lf 1564859) (lf 134148203995148) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 1044953867785797644) (lf 16040911047) (lf 16040911047)) (lf 3277113)) (node (node (lf 1564827) (lf 117660227125306) (lf 1564827) (lf 1564827)) (node (lf 120960038027460) (lf 127558314950698) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880275) (lf 828760191729549354) (lf 16577880275) (lf 16577880275)) (lf 3342697)) (node (node (lf 10994736881380318601250) (lf 113263388557390) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 118211661586583) (lf 1098987168514957382) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 1098997064119713880) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 16644333688)))) (node (node (node (node (lf 548883) (lf 1008885487810969616) (lf 548883) (lf 548883)) (node (lf 131954281660560) (lf 1117024662674407536) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398278219) (lf 1098993765584724050) (lf 51133398278219) (lf 51133398278219)) (lf 68727732084845)) (node (node (lf 5301985295) (lf 9150566931048665137180) (lf 5301985295) (lf 5301985295)) (node (lf 66524279119913) (lf 1004410478170505224) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 7969822176946659196936) (lf 876645) (lf 876645)) (lf 3252619)) (node (node (lf 14564139169) (lf 6863008549512073887796) (lf 14564139169) (lf 14564139169)) (node (lf 1459221260487139394) (lf 122610042732580) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925227) (lf 1098976173398310948) (lf 1925227) (lf 1925227)) (lf 3293511)) (node (node (lf 15100813457) (lf 1008911876090396736) (lf 15100813457) (lf 15100813457)) (node (lf 7583948817) (lf 882806688410271800) (lf 7583948817) (lf 7583948817)) (node (lf 9298276040563618513076) (lf 9003056040948131495986) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3391869))) (node (node (node (lf 2483101701) (lf 131951059927056) (lf 2483101701) (lf 2483101701)) (node (lf 8929061901273753084066) (lf 9150593980134220103758) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956382669815962) (lf 122610311331932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056891)) (node (node (lf 10805715081) (lf 1116992771199516712) (lf 10805715081) (lf 10805715081)) (node (lf 12550824091) (lf 1098953083654496264) (lf 12550824091) (lf 12550824091)) (node (lf 8929278100447367282850) (lf 9002983960264349253640) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391773)) (node (node (lf 8043618171440365453450) (lf 1135006070466052148) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 882810541465698342) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 1098997064119549988) (lf 1957999) (lf 1957999)) (lf 3211609)) (node (node (lf 1368103) (lf 13825114190) (lf 1368103) (lf 1368103)) (node (lf 981902380672499858) (lf 1099000916973879352) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 7969939296925250109496) (lf 16577781975) (lf 16577781975)) (lf 819744752848519196))) (node (node (node (lf 13355786375) (lf 10469310492) (lf 13355786375) (lf 13355786375)) (node (lf 16443154611) (lf 9150566962934502342742) (lf 16443154611) (lf 16443154611)) (node (lf 139103322218715) (lf 747672307484622856) (lf 139103322218715) (lf 139103322218715)) (lf 2056415)) (node (node (lf 1286291) (lf 1671208) (lf 1286291) (lf 1286291)) (node (lf 1581213) (lf 115455096930316) (lf 1581213) (lf 1581213)) (node (lf 1892455) (lf 828760191729549324) (lf 1892455) (lf 1892455)) (lf 3359023)) (node (node (lf 778267) (lf 138550679928886) (lf 778267) (lf 778267)) (node (lf 113813212455051) (lf 1099000915765919782) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194345) (lf 8117396146029278461990) (lf 16175194345) (lf 16175194345)) (lf 3490145)) (node (node (lf 57727112241189) (lf 136353804124246) (lf 57727112241189) (lf 57727112241189)) (node (lf 12544308438262509879364) (lf 1098986074036666436) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775554777) (lf 8560262135479863541828) (lf 136905775554777) (lf 136905775554777)) (lf 1135007172595253302))) (node (node (node (lf 1138699) (lf 117658213859356) (lf 1138699) (lf 1138699)) (node (lf 100617327796375) (lf 120959097626716) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 8560036922513145774088) (lf 778327) (lf 778327)) (lf 8657969217)) (node (node (lf 14429642887) (lf 1008923970718318632) (lf 14429642887) (lf 14429642887)) (node (lf 1441187619047669792) (lf 12818137124) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15503777959) (lf 91262283989028) (lf 15503777959) (lf 15503777959)) (lf 3506491)) (node (node (lf 1826967) (lf 136351925076026) (lf 1826967) (lf 1826967)) (node (lf 14765629636) (lf 860288695843356722) (lf 14765629636) (lf 14765629636)) (node (lf 16309182643) (lf 972878680487821354) (lf 16309182643) (lf 16309182643)) (lf 3309933)) (node (node (lf 25841409253391) (lf 117661435084884) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061472918) (lf 1004421477716131914) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445854496202495295672) (lf 1135020366734786638)))) (node (node (node (node (lf 1204357) (lf 100065222246416) (lf 1204357) (lf 1204357)) (node (lf 63225878454323) (lf 1008919572671791182) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510733439179) (lf 1044953873624399960) (lf 121510733439179) (lf 121510733439179)) (lf 14020102025499227619420)) (node (node (lf 13892722831) (lf 9298275991627431346204) (lf 13892722831) (lf 13892722831)) (node (lf 12416639157) (lf 945830694914506760) (lf 12416639157) (lf 12416639157)) (node (lf 942115) (lf 9002839845076273135624) (lf 942115) (lf 942115)) (lf 3350935)) (node (node (lf 3959660571) (lf 113261777895476) (lf 3959660571) (lf 3959660571)) (node (lf 11953940565910645915652) (lf 127550328922148) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 945857082320945188) (lf 7315742763) (lf 7315742763)) (lf 3178833)) (node (node (lf 319523) (lf 8043744292016778559552) (lf 319523) (lf 319523)) (node (lf 184725470445584) (lf 945860937456959544) (lf 184725470445584) (lf 184725470445584)) (node (lf 1135043461982748852) (lf 8117450199120411656248) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3539325))) (node (node (node (lf 4630814725) (lf 1008918476381487120) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 1135024762163740756) (lf 1482805) (lf 1482805)) (node (lf 53332555816989) (lf 127558314983528) (lf 53332555816989) (lf 53332555816989)) (lf 1007711)) (node (node (lf 3422773267) (lf 112162668757032) (lf 3422773267) (lf 3422773267)) (node (lf 1126004372998078618) (lf 14965571596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258181) (lf 91262015537164) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 1279072873654468620) (lf 918839889314185270) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1035941177349128326) (lf 1004413778718703654) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 1099005860212703268) (lf 16175194347) (lf 16175194347)) (lf 3440987)) (node (node (lf 30239724199943) (lf 131955220676686) (lf 30239724199943) (lf 30239724199943)) (node (lf 51133264076883) (lf 1004413780731969604) (lf 51133264076883) (lf 51133264076883)) (node (lf 2039929) (lf 8560262128882793775160) (lf 2039929) (lf 2039929)) (lf 819754099167117364))) (node (node (node (lf 13355901063) (lf 1008892084880736284) (lf 13355901063) (lf 13355901063)) (node (lf 2007221) (lf 8855446081551400173658) (lf 2007221) (lf 2007221)) (node (lf 139103322218701) (lf 882780298319003656) (lf 139103322218701) (lf 139103322218701)) (lf 2023615)) (node (node (lf 1482885) (lf 14630469672) (lf 1482885) (lf 1482885)) (node (lf 2072733) (lf 122610042732556) (lf 2072733) (lf 2072733)) (node (lf 7986798663) (lf 891813885987192844) (lf 7986798663) (lf 7986798663)) (lf 3506479)) (node (node (lf 86441664369572614215221262) (lf 1116992771199762486) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410416439435) (lf 107764957872170) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 8560172046994641551398) (lf 7852679251) (lf 7852679251)) (lf 3309923)) (node (node (lf 31338833158153) (lf 136354072559706) (lf 31338833158153) (lf 31338833158153)) (node (lf 103367511432038939215151174) (lf 1004418178912763974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956283625) (lf 9003056050843736145988) (lf 141303956283625) (lf 141303956283625)) (lf 105564055699520))) (node (node (node (lf 5033517067) (lf 136349911810076) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651925142) (lf 74773166129160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 882780298319052808) (lf 1827031) (lf 1827031)) (lf 17249050849)) (node (node (lf 1777815) (lf 1135043453861691432) (lf 1777815) (lf 1777815)) (node (lf 1581241) (lf 122607894986788) (lf 1581241) (lf 1581241)) (node (lf 13282196226605860044900) (lf 909818389160312868) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440961)) (node (node (lf 1318945) (lf 8265123232001670463546) (lf 1318945) (lf 1318945)) (node (lf 7449731143) (lf 1004411580500721714) (lf 7449731143) (lf 7449731143)) (node (lf 68727597867093) (lf 7231952437086679138354) (lf 68727597867093) (lf 68727597867093)) (lf 3277173)) (node (node (lf 11745419407) (lf 136353133035604) (lf 11745419407) (lf 11745419407)) (node (lf 66526426882133) (lf 111057922941002) (lf 66526426882133) (lf 66526426882133)) (lf 8255135803) (lf 1135024764781297750)))) (node (node (node (node (lf 1335431) (lf 864770298930003984) (lf 1335431) (lf 1335431)) (node (lf 92487031319406406334308386) (lf 8043744299713359953998) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121510733373595) (lf 118754504335448) (lf 121510733373595) (lf 121510733373595)) (lf 139105067245789)) (node (node (lf 13892706439) (lf 12080021544) (lf 13892706439) (lf 13892706439)) (node (lf 16711622837) (lf 990866691188293640) (lf 16711622837) (lf 16711622837)) (node (lf 1990885) (lf 882780301003620360) (lf 1990885) (lf 1990885)) (lf 3440907)) (node (node (lf 10537361555) (lf 123157382692916) (lf 10537361555) (lf 10537361555)) (node (lf 125357547602052) (lf 14966161444) (lf 125357547602052) (lf 125357547602052)) (node (lf 137454927306954) (lf 101162317971492) (lf 137454927306954) (lf 137454927306954)) (lf 3293521)) (node (node (lf 1466531) (lf 13826097230) (lf 1466531) (lf 1466531)) (node (lf 50033618214931) (lf 1004423675531460664) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 7453376419664914595896) (lf 8121147447) (lf 8121147447)) (lf 3473791))) (node (node (node (lf 1105927) (lf 981863889644453904) (lf 1105927) (lf 1105927)) (node (lf 64325255864357) (lf 1135026961187029076) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057749) (lf 134148204101727) (lf 68725987057749) (lf 68725987057749)) (lf 115457138689183988937637950)) (node (node (lf 1269907) (lf 1135009369000722472) (lf 1269907) (lf 1269907)) (node (lf 1532085) (lf 122607492284428) (lf 1532085) (lf 1532085)) (node (lf 7315693605) (lf 118753161674764) (lf 7315693605) (lf 7315693605)) (lf 3260709)) (node (node (lf 14832345243) (lf 9298023804341949300790) (lf 14832345243) (lf 14832345243)) (node (lf 58829979639883) (lf 990896932522786854) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 1098969576328478758) (lf 16040943823) (lf 16040943823)) (lf 3244381)) (node (node (lf 100617059360903) (lf 14630469716) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045651) (lf 1004421477313478724) (lf 64327672045651) (lf 64327672045651)) (node (lf 66527500640313) (lf 9003002001051137835064) (lf 66527500640313) (lf 66527500640313)) (lf 963869287243235380))) (node (node (node (lf 9740061023700435124228) (lf 7084369465202851627036) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 65424633258007) (lf 9298276025712291807322) (lf 65424633258007) (lf 65424633258007)) (node (lf 1135030266232520908) (lf 1044909887320260616) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 2105473)) (node (node (lf 5838921751) (lf 16912449576) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 127558314950668) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 101162317971468) (lf 16040927463) (lf 16040927463)) (lf 3424565)) (node (node (lf 1564833) (lf 9150593966940080570422) (lf 1564833) (lf 1564833)) (node (lf 8634058123378647646346) (lf 122609640030250) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577896691) (lf 8560280133385698639910) (lf 16577896691) (lf 16577896691)) (lf 3178857)) (node (node (lf 10920940896786378440740) (lf 138553498501216) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 135804250415315) (lf 1044943972181205062) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956185305) (lf 9003002015344788996178) (lf 141303956185305) (lf 141303956185305)) (lf 1671363))) (node (node (node (lf 15944059559941) (lf 981896879422521372) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737953558581) (lf 122604673597448) (lf 35737953558581) (lf 35737953558581)) (node (lf 106390194929471084095537184) (lf 6789203534629336137736) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 17248952545)) (node (node (lf 1319049) (lf 105564793733166) (lf 1319049) (lf 1319049)) (node (lf 581699) (lf 108858027065380) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 91266713174052) (lf 136905372803303) (lf 136905372803303)) (lf 3178821)) (node (node (lf 4362346513) (lf 117660629778496) (lf 4362346513) (lf 4362346513)) (node (lf 131405532684431) (lf 1004421476105519154) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434676557187077582389332) (lf 8560118010396182773810) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3375481)) (node (node (lf 1071961176664227982) (lf 1117010369023246422) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549291054346977364) (lf 972892974609006674) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 16980598971) (lf 7084252365015470014480))))))
set_option maxRecDepth 524288 in
private def p25555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39c1f64e8d806a0c5e25e83169d1712f428b82fd033201c401a81eb1c0e0c5a383c7470e0d3a260ac816302253a1e2a8854f0cb93a160cf80e3018a071c2538230996718ac2c84ca9995232cc1e08c9a9d071294253860a927b13bc49e4e8187f611fa73fc683091539f633382f29cf70bf425e8312906f02a441b4e7980e20f9a73bc4bf0a2e066403881ad03d2386c35c4e758bf219cc32e4e73860e11e423b833a9cdf1a0c73745e18baa178432e4e7180ee07a236cc7890db139be2398191091939b60c48e6b812e02c2734ce6903ae07446794e699a9607346884dd99cd2130c25f8dd89cd3349c25d8d289ccf03341da426185c20982732c03106260184206c40d0e0137ae16e8dea9cc700c418941c5833a01640fc81c49cc31bcc367c79b0d9d397e0af8e5d82e202c2357c7910d5d396e073811282a3167c0a845f98bf617e42574e59833a071249ec19d1279008e28e835d06b2008c30084ae9caf14c40d881f4870b11e405083849cab1be43a7c7510e9d394e17082851bd5054617081b10a6207d40a882629ca303940c582990225393e2fb811d0555393617386071c8f14dc32e4e35893238d42954db5897206aa3b6c4db008e0cb23b0c1cd0d3337c4031868b8d7610363c58698804b00946db84c91b2a131c6dc840d19b117be0218064804b009464787610d1517ae2f786430bd51d860178d188d1f19d4316468b804a323c2588d191b72076c6f8854d09621aec35e868b0d1e1d843b684f90e27124429346cb9c761af2362c5fd0c591a4e0ed8df08d131af434786a307cd125e309852a87cf00b40d4c0a9010500966da8dbb0946128424f849b173606a400d802100de00942498495092e155c2ac8daf1af6391c6ca8d191b7235bc66c80330e261ae434486c50d9607ac34982a51a9a08d40e78259037a011c6d0833907ce0f9413c4e47861a391a725c7031c931534347876d0a4d391e6da831d89e61332012cdb91a3206a46da84f3099a009418e4e41893238d63b487890ea9009628a8024863b13cc6da84cd1b7612c46d38cd900660c746a686930d961a2435c8713035a08f46bd4693835235bc28b819500de006c251849b03d207b40e2431d835233640198d6f0a2e13cc6da84cd032a006c00a84b10942126c26981cf1be21ae4344875509320bfc6d08337069e0c720d4cd6f1a3206546da8dbb0352128c2508e410d26365401d8029018235ec2ac80b3096236e471a81a70d721a2436c822104b2030c6d787550606126c28b849909a6071c6a641a7832a069a71acd190352128c24d8b9b173a073c71a8d4c835b065401981ac9c8b1534721c5150a4d390625184a1047a35ec01c80c100511a4e01c8e431a3200dc0d484a3094200a436086930e0e0bf46da8dbb09623902721cd19006e065425881ac9c830c5c1e080c31b5d38e628b8526835306a468c803319b106a671c81a91a3138fe189852b1c7b1c0c71dc77d0ed906a60268d4d032e12c40e781a89c7334646dc804d1a9a073c25886bb0d161d840278da11c6f134470ac54d09f136d66da8e151a32132c6ca80370962128c24d8b9b173a37c40e781db1a9a323c0268e35838a07dc71a4e079c0e1b2a71ac4a3094200e401480ff0179385668c84cb1b2a00dc17e84b1062634646dc806f0036132c6ca8037032a12c4251849b0dfe1c1c34486930d961b046f881cf1a9a07140f68e151add36d636086930e0e34642658d95006e0bf425883128e2713246db81950962128c250849f09362e6c5ce8df1035a076c0e78237007a03046478d4d046608c4026826f038a0abc014809901fe05d2206cd19006636ec0ca84b10946127c17e830d099a103471a81ad1af608dc0608233054a35bc038851703d61b2c34486ff0ed20c5c2be852a881b0bf425884a1093e1ae436086890d261c4c383831707920f046da8daf01860ecc20684171b4e01cc28a83489c6b066c25884c71a3236ec11e81ac9c6716cc07882769c6306540d64e078f121bfa012cdb9099236dc258849b00de0c042a680250a4e381c1a34025804a006c1b88373066e3682717c01b002a01b2716c0ff01e605d2715c5b301e20fb2714c7130f121a82713c5cd0bae1972296c473091914a62e985df0cb9123e296848f0a5138960808e2381ea05d2710c5150a55387e24884f8817b02fc05e8174870b151c1c24e0f860a0c726fbc19f049e37da002c0050006383a363c47907091a5e34b86c68e1f1d1c3874e1d8f121c4a190c30506411c2e344870a9c0b0c147024e1b8f121b2a70cc23701b1385e38687149c17145c7054e158a2e07a2393c0e702e91a463488726800300140008e1389a20caa708c68b0ec11c36345870c9c1f14541a34e0d860a0c7a705c7690a5538262958e078e261e243b44e0589960c82701c0c101b138063c486c49bff030c06c4dfd8afe0ffc2e44dfb81d603bc01440e981da03a401440e181c60384014493d80b2071a465c47506960e1217ac2dd05e9165e12480c1046116462cb849f0b2122be465828d04fe0a2c45748cb9bf624f414088ca9bf70a0c14788a49bf337e41db83c31b2537e66ca83bd1b5d37de0608565046137d60c280e5022537ce1e483bd1b6537c60ca81a884570674253822b039137be4d38391104537b66f683fb07ee292a6f6ca5907ea293a6f5c18305e5) (q (ReplayFast.packedGroup 6 0x115c2454f29830e116478a4f2785ea04d4792c6b10df13bae33b8eea9e47152c10742ad81ce0fc2090c1170559047e08f812100513c862958f1f8d4e1dc278ec5ab0cb93c6e2b4865c89f713ec78cce110d753c5e01a8086855b17d41564f158cfe122a789c4cb1c191c9e23b87269e23199c17a86191e1f1d6c37a4f0381a63c0a786c4051cb53a0633b84571d013c2e36187089e1318242174753822e110c3a94f0781ca09da359c6b30f2d3c1608e84129e07033c0144f0189ca3bfe0268e589dfb14f42a94efb89ca396277cc66705e93bde27783389deb05940584ef3831a121a778c119087a3bbe2f984129ddb0d2c2164eeb88ae3b92774c4bf1dcf3b84365852a9dcb06342454ee3830e11642454ed786963b56096860908593b1633782f49d5f19c417a4ea38e9e1b5a742c4c70a113a060c7848a9cff012c0364e7d823217cc1cd84109ce314d40fa4e6589ca3aba731c4e30a111a4634887049ca717cc2084e4782d6044a71fc75b0e95384e0c6852c8d531c1c3544db586de0da41a584628097012402581748f43055c3aa479f8a760e1a3cec4c11dad1e6e29d85528f331994221847e8f2303342b782328f1f004c00e80d883fb0bac0fe478b85fa38fa0a4c59d02911e261748ea284bb065c12e478385fa39920a8c28902a11d8601787608efb067476a47778cd63a0224bc4bb092d1cae23a872a8eeb11b476245fb8bf6391a34bc2e30d2d1dce2398e7e8ebb0394742475185ba39f218bc2fd062d1d1e17e8e628e73146473846fd85fe384a1a3c1951b690cb63388e5280470c2401141a5832a06920f9c2e303e5079e0cc81e683d706640f541e9833207a2193c2ff064d0b8617f832c84c70b8413141bd832e06f20fac2e303e9087e1808346835706540d5419b8336087a179c2dd05e50bc616e82f085df0b74177431385fa0c4a187c2fd061d0e9618183a486530bfc194432b85fe0caa1d1c3030745104e23684128df71bf437d41578ea2055a05dc75101751ac63a886b08de31d4439c40118de20042361c6f10d851a9e37886a68d3b1bc434e47438e8e1d0a38fc7470e3d1a963a386a48dab1dd436a44dd8f06137234ac7830d291ca63c187288dbf1e0c36f472d8f061cb23adc7910f1d1cd63c887348dd71e4437546b78f361ada34fc79b0d3d1cce3cd87328dd31e6c37446e38f361b8a3acc7730eed1d063b987408e631dcc39846e78ee61b9a39fc77d0e7d1c6e3be871a8d471df4351472f8f161cba38cc78b0e3112663c484988d0f1e2434347238f121c8a31fc79f0c7d1d5e3ce863e8eab1e8431f46b78f3218fa26ec75b09b91ad63ae84dc89331d5424c46ab8eb21262354c7570931055e35b81568d3f1ad40ab40bb8d5602ea34ac6a9017501e634f807880231a54008468d8d1a0042343c68700210aae16f82aa855b0b7c156441588da1052208c46d08210f5e23783d687b711bc1ed43d988de0f621a2c30106890d26180834886870c041a143a786060e9a23fc46b08fd3b360c18ecc863f0c1418f448d88e61232757c19d1d5d3a3e23b8e8e9d670c2c7594deb8ce237aa733c56f1ccd3b8625f81ac9c9f0b7c727476d85fe1db276fc4c91c1907fe17581fe871311e41c4442788ea109a18dc30506350d86184836086b70c241ad435986120d622cbc19f0b2d0e0e23c8382870311e41c0438788f20e1a13ac2e904e909e6174827884f70ba413d43ad86160eb215bc2e7056d071e0ce81c6838706740e141c9833a0722116c19f045908c60cf8230876b0c2c1da43af86160eba0e0c19d03810ce6183833887e311dc1f843ef88ee0fba1f6c47707d909ce174827284ef0ba413b4235833e08d2117c19f045d08ce0cf823286770c1c19d4337860e0cda199c30706650cd6183833486bb0c241ae435f86120d7a1d9c30b07650fa623b83e887d711dc1f5448988e6122276ec53b119510be23a842e885711d4215442988ea10a2216c4750859121e2398486890b11cc242448b88e6122a768c3071da13b3e14e8ece9d5b0c2c7564e2b88ee38aa719c2e91c65381601e8e04838b13bc0e24edb827605d276cc4a70b1d1b263c186c88dcb1e0c3724ed78b020c543bcc7070ef13b56028809d1cb13b4e27684e50bcd07f632e81fd02e93b4602c84ef0675027604e809900510c5617e83149d9f0ba42d480e504ed3b36235867108fd0ec618583b09d97110475a4ec982f63b1e08b81328e5704ac0488174829319ac2378ec507361ccc39a879b0f221d243958e8102920f6a3a9c17d0ea604cc359c6fd0d653ad60c18eb49d8b04742fb839b082123be1fd83f711dd0c7e01d831e9d8711dc239840a9d8313942844ebf8a7214dc2574ebd85d203941394ebb8e9a1e063c187809d7311ac0be844108fd3ade321864b0c590ec62b780cd07613ad6235867108fe395417a4eb381860eca758cb1316120edc5874eaf809a071a756c47508ee0eb2755c4ed09d21972110c19b04413aa618580c30761391e33a8e469d4f0c2c1d8469b8e8e1a6a752c18902253a8e07282789d43067427281c28d2f02340fa425d89b2156c12e8499037a1a5c3ac4e9f8cc215e430b4e9d9d2a3a6274dc5450a8212ba188c2fd06213a660cc807103d5123633f848c9d2f145c0cc80711cf207ac74ace1b0d413a4e32586410bd93a4633186169d1f) (ReplayFast.packedGroup 6 0x13c19a445b8cee116c7bb4887886a221a7efc4bd1fbd3bde02c8ef6a02311ac21f85770eee3aec2e24f699ed221aa807c6790bd93cd679a84f89deb056477a500d89ca3fe2805c7570dd60aaa7e3c0730a2a3f1a804c4e3066d20ee1b9883aa00f19e42f290058ca6154a801ce411f4540061cc8431084e103c4f84fff815202227fec073010503f608780fd02e93ede360869b1f6d3fee0398515043d3fe613281c69fef09941184ff581ce0faa7b3c5b31ecd3fce00d835c9c1301cc28a8e09043d3fc6019802f18913d561278f549547019c17482e5039e073415181050bb62a8a7f7c5631fdb105c7594b35806e131459a4f6d806e3db27f5c4c5006e38c2793c17b1e4d3fa62ed82a2874f02e42ae83a69fcf145c29547878df61e1a7f2c66d1fc717143c386fb05e53f8633682f29fbf0c5471e85269f1301040e68f889f43127c7d0476180821d827eec2eb05ca083a710c517092d1b2e36585269c2f021c21e8e208d1301c434440058d4a0f9a000c373000a385c0004f9b89a213e255cce17043d019e0338ab91f36196c32482eb05ca397c2a9820e9fb7004c7064fd98d9a1a945404fd78ac63a9a7eac07116ad3f4e11f81aa9f9f07740188fce9fa300c41898fcf8e121a740324fcd9c0e0c4a4abc28512ad3f2e01b8fbf03552d1e5a38df09f9308bc11684a7003a07227d8c0d905ae165278cc07101053c2e37f831298733c2c1894b4780622d1a5a6c02f1be22d1e02186c10d36019259fcf1909f12cbe28b849895732ae403344fb8a32087a1a3c4b909f60d1a345c68b1be12c96277805903912bae5758b25184616ec60b4b258b7e16f461c4aeb97362e842dc8bac95730ba41758ea080cf2d1c55c8b2515d62cbc59f8067046e3b8435e8e3b092e2d3259ac3151f621c22597caeb00ce08dc59a8fc3165d2d3612b8b4c966b2cd47e2c03d1c1d2cd65758067046e3f145978363168e2cd455c84bf164a00cc77080731f8f1ae436086bd1c3a1a9471d821f01060e3c2934fc595d6019c11b8fc3898a00dc7e0ce311f7f1b0438383129f7b3c940994fbb8d4a021a7dcc4d1064d3ede05480629f6b0f747d9c04f06713ebe03b851906913ea603980869f4715342934fa1894e14227cfc4c906353e7617382e9046b03342b782349e4700ec1904b438d621b5a592c51716492cee45c808296573c7c0434a8180e2021a487c5171d3122e635186bc8ef70f7475443a589c60ce20f1c55d01720e92033c2e705d23e7457588b90c920ba432b82e500ce2d3411e89111136078c59581d705222a0449181070bd1078e17488b905ca2bac0338b4d047a226c2ac8f230546078c2f18105167616dc540802f0ef5078e3248657168617940ed81111501019e5758f2305d20b940f1823916560a8c08285b70bb62a045a1802f1f4237c417582e500cd078e17488b905d623e4173890f15d63c8c55c8b47164a00cc77081e503c61b0435e86a51c760b9c172852b010e183409882d89e472bac25f8b4691733e8c08288b8964f132c18f48b99f522cec1748fa315d63e7c2db88b905ce2a040178f4b164e3c8c5a185db169a130c2ac877b9f5e16062c0877b1f631b0c7184faf878e2cbc7d6c4c91f5700f47064f2395d600bc1728f9f0b6e22e417584b903b60d1c033c6c10d761a6c708806709fa02947914fa982123e8a7d3c4c9063d3e8e59588b905ca3e8c14289129f4b158c7594fa39172227a7cfc8b905d20b9449182a316560a1c144889c917f3e942f348b99f3e3e8c59382e705d20b945758239047a2cac5a682a30bba04145408fa111722cec173864902be22fc3158489167e11f445d48bf85ce192417288bf05b205147bb8b3f087e22ea7d2c1090bc93e8e17382e91e953e860ed823d1686176c5a64f9f85ce0ba41098f9d9e962c9a7cdc2e905d63e6602681c09f2f0b7c2fa86b6936f26dc7cacf95136a0e3c4164f9587220e2c41249b7905e26dc1c689da9f2700dc1878f0b9e1637c278dc56d1e353e460c680e70912190c1f74f8f82c610ba7c6c07b06d13e2e01781d7098608fc7c4c0651f0f1a2c0d54f85808200c40328311881a0c427c1c12d0c1210aa71fc6651c7d3e0633d85e89eff024404980289efb01ac03480289e5719dc7954f7b822e17d4155477383221dca7bcc5b104f53dde0c384889eeb063c29642638b42037c1314f738dca1bb27b8c6eb0ead3dbe22188ea9edb131418a4f6b93c20e2c4dc4f69871621d26f4cf691b8216f46f44f698b7216fc6e24f6781e20fc27b2c59d0b89031e06580c702e93d8e2f984391d213d8641889e11ebf0e3c4dc4f5d94360e344224f5b8a8e02841c3477989820c4c3bc857e9e8b037c7a24f59872227727abc6eb0de907ce73081f29d5f060c7574f058bee3c12507c9dd141720c41c689b8907320e45058391141d3d562b285928a1b046421d81328a17142c24d850c8c3317cc30c4f538dde04ca7a8c21104f53d3e13985ad04653d361098e4e9e9703041164f4981e20fba7a3c0e707dd38fe23f8e3f0c2d3d162d082609e870d2c79f4f41824e05d279fc6410c8a3cf62168f3b82ca1b1a09ac6b302691bbe35886ee81b70b7c374869f0556036c10882769e73020c79bc6a70e113cd670887009e67061c78a4f318072012c0144f2f8076383a776c5fd1dd93cb626385929e57))) (q (q (ReplayFast.packedGroup 6 0xcc3498a85820a2a12529cb3f1be1103e53f8b27081d0d261b9832a864b11cc23a8c0880032e541928be1152a1454039830100020d042599015166e0d246f881d9039e294c5f58c1b16ba04145cc4c1b89661fa47228bf586e61da470e8ffa96bb06542ab8b5c97d713445c2810517252d76259900294a71a4c0ca84b3202a11cc23b847508f22a645588a830aae3b44548814509a2118c3068e3486930c9454a800117c240541a084b30cb2191c2a98e4514a60d243b48e1d1ff60dcc5ae4b9593ea0c925aecb8516012cde23984750d821af43528bf4952b00045f08b0513ea0d0459b84b316ba2a540ed86930d76384470a4b5da02a2fac5fd8557032a0c0c1a08b37096604145ca81d91be22d7459786b898131c2438186a717eb38ec043852b026240c2529c073096639141f3cf1f07cd0d26259847308ee2a5454c80730a2a153472287690ede38743528ffb06923ff41c68a410736294a000c033160a00cc0168be10682000453f4be197c200cc58f469389721a4a5f0cbe1155a0d0458f81db097237c4360869b178e01925f0c341020a2eac3238655020e17b461085bf0cb2191c23984790aa63daa5e3c47708f2010c0208a3f97ca3b445a54a3d81aa118a4fac14508e611d48194001970a000458048bf84b62cc22eecaed1da22c021cec1830ce20bcc72a8ecc86cf3cdc1894325864a0d9c2ee88bf073a103e3238655147d0e7680a86470caa11d42f2839d13ea103c1db8a3c93eb11cc60883c508fa290a1cec475184e30041df839c917f0d9c19285dd202a22fc239847708ea2f1c6138c11076e27d25e3c3410b7230041df8bc6917f16dc76145dd86822fec45f85dd0b7616e45ca810917dd22fe3238655117d17765fd901517d60efc0b9847302c211e42ee8bef1486041c0588f5c8bbb40541f985dc966f11dc23c84d309a22cdc7688bd4968b042457b4aa788ee11e426984d116623b445d94a05a02a2eea4fac40f14720fe451947e988ee11e45a78ed117d10e762078a3c86db0304119436786d6405460283410cb2191c23b8475185e154c2a68a0513fa0e6c4fa433f96823b445ee4325868230ac1b68aa717860d9c01a8341096e404c6028073060211dc23a847917c227bc4f889e70fd20c541ce839f067e1bfc3438499007e0c945a24be1806a0d048098c0500e619643238477185e2f841cd854d0aa627f25f0c515096e0d245dbce1d1e152a9e1b680730c9e0d9c5db84b7006a2f8455383130e121a9c0438bf188e611d421d844114052a9e8098aa718192f861de9000976f404c327847308ea2eec2079001140610fc2208a0705ae21fa1b6d01317d62fc45db83bd08e611d41b689f113e610d421b89f905ae21ea5e3c40f02e611cc0b0847508f2285451c847d06e60e345ec9035107d17760b9847308ee05845f58bef17e20edc23e8a3507a22f545c280b10bba2a525d2c4b903592a9e01a83150dfe1c243818e1d0d4e38ec5534b45899e39cc5ee4b198aca03041278232954f01cc28a834900e6385a421ca811e6e0c5a420c47308ee272c1c589cc8bbb02a4420432b808e136c1954341963240841a085dd202a30222eecc3710862f1c25e9023073e0e745d28aa70bba1bfc18745dd986e210c5e384bd0bba2fd428a830108ee11e470e821f06e62f84768804f168a39cc0cb84cf09312e9661b8843178e12f42ee8bf50a2a0c0423b847900621d1c37f8e1d043e0dcc5f08ed1168a065c020868686832c642ee8bf508f20d044d74b19986e210c5e384bd0bba2fd428a9023203e2e9480a8c0907360ee460d8107154e00c43a38b190dfe1c2470e869d0692001c03248438cb2191c2a990151812408c61e839b0bba2fd40b9847302c211e44218a1714820dcc1c78be1206a2102421c6590c8e154c80a8c09204630f41cd85dd17ea05cc0b0902d06e60e2c1c68be1108640d65c280b0a05b11e44d74c3da02a30246158c3d0c8e195481083bb147e306a810c47908ea28542398a390cb2191c2a98ade9633075c58c4c2b89963eaa5c2c47708f23dda56fc38b147528fe08485e71d85177623b84750bba302423c8a3f06c200841d74a3f8bba30242558eac8bbb177456f488b88e611d44458a3f086e29125b3c2a505b1177658c8033186e12fc5b380710a2e408c23b8479170a04c406a8145010e30ac35386a50ee21b0429584971be2183461e8591205a17740828c1b154e0f44810502d8c8e19545d285ed03ae041c5534b85986e12fc5b38517205a1a8435386a51c361dc4360890f0a563b841528b84a05b00cc78c902d01522a9a816d023020e40b25c2c2370c1a0b6417b8ba5047e08e461e8b8501821594119432186c60c82816cc1b07a240b45f050338c56118a818c60d08c53dae7b589dc864311d423c835b06b2005424e8320a05f11dc23a8acaa05b11dc23a847906660cd4252801b06c13e160e68f84a03f042480a901f183540ae23b8475086a10fc519502988ee11d451b843314a11cbe3978700a047408c813c47308f211dc414902593960e344d85023841a4072810cbe1039a3b445a2501f8772302280ed01d08ee273280ed01f08ee11e480e501f88e611dc4e5501d871626c280dc66f05e140667878616a02f0ee4568901588ee11d473350138ac63ab2733c0c3075d2b2e1858e6695772b2c7688aba9eef) (ReplayFast.packedGroup 6 0x4c06c507b81920abc116507980a60cda83bceab039141d606880288d6717cc21e81190d6541ce0ad8276a0e30604815506f8362098a26fc4df0a0d41b60bd82f2844f0a5c113506b887e0e722e2c17b0ea21e1c2e25069894e12ac2a446b382661acc74f40ed84ee09d40768e58a0af111482b505b8cc205f482d50679d76171a82dc4430af2416c23f47578f1a185a39ac7350ead3d4e7bd81171ea5419626f850297cb150c5f245c58cc215dc2e2506387da0fa407783369d4b0c2c18383e88c63039414e8ea4844f089c78345cb8bee047420845c78b9618c42e3506184a632ca82fc5f520bb15dc30b47ff82fa1ffa82dc74d0e961e043ad85c50c6a3a7a075c3ef01d60fa2508c9e5138e15ec4924929942215ec49450598be6046482bc6170d6604ca82ac57d1245414e1cc83f0a0a3008400e80a2a09f088c719504d81e209ea0c8c1911e55412e332843f08fd4126221839c81d703ac1d94f879d663a3a02fcf8700bd411e0968125076541160788278987300dc61c50238192408a821c17b0ea1410639a86f4828f00cc78c88b91be104e62f1850a826f04dc0a38138a07f10c41b7503d80aa071a81dc2a10a1540e63c8827aa06f114c3165035825a0ada819c0591cb140c6020840ca05b0bcc3c385c8a057167c72a502980ae0f8c19c5023855e08ca810c5791c11379e2028f4685c31c2c1704089818208c2042c5bb1bcd000e044800301091036018840ca013013c804440d80c610343a3501f809e0cda79acf3506251e2e25e878a986f05fc61b4e1589663852808c035062539563308e549fff00b47ff4fa389663e8a0a4c3f902913d061e38f40a00712f41874b3f89722cfa551c0331be1095612a8aa2a00340ac8144e458966391273ec43b1cf91dde23587769caf0b8c72b4fb7898a3eda7f8c0371fe13e462028f909df305ec77c4eed88a63bb2786c18d1e193a3617e8e8c8e73066439c4fb7806e0c4a7aec4b70e8d3d26038851703d13d0626083149e6f02f406c4f23869e026c1c14f0b8b663d22758c4df09c21972125c5650496164a739c4c91e4539561fd90109c97167c1304e4993a620ac1c689b29c6f048c2154e21830e121a70bc057066930f60298174986f0bbc73086969837019c0e781cb1741302678d82328e7f11e404b81748e4b1cfc3924beb8426090a5f2c53f095d2f86226834b1e862f5e245815902ba10b432686c6972b01f420f835e970b1914326862c96d319cc2f2472b83121cac7be84751e812b960be813294f31564110440f89e629e4207800115ad103e80984f3170a2aec27983d1081d078e1e881e294f32e5453c84f300022b1a53cc4f300022b94279800114f22da42598abb1c6e1d9c3618ab7005e37c253ccb2714f12da65ca8bd702122da25ebc1d903ba2bf45938a7e972b2e545eb810714f12f5e55d84b709e600c40008b47156d29e6279800114f12e565ca81d916b52e562798109172700045604b5b96b62ada5c2c00115a12da657b81db020e2a2a5afc2f70545177623b84790bb92d767ed83348d2700bc3494b5b89e60002594c47708f22ca259fc1db03552ca65bb8ed116512cde23b847916723b445eb4b2f89a6134455dc4f315752cb623b847906652aee0008a40950b11dc23c8b931da22cb2520c47708f22aea345c02f00821a2c0324841839e076c5414711839e37c224bc69d0e2111f650a843f1459103e32c864708ee11e44d8855310810e9e385876c864b06642598b2e80032f8424b8001068219643238473064a2c4c80a83a7161e3ac42a9854d08fa29021d3c34115e20c9458983a715fa145c2598fa30ede1a9473c840e874f145c03884b305fa00d451f8b23202a2c241de8e8d1d161bfc3848703054a1c8c3538e3b1632021c2958af3087a0e9a530c43d088628e2192caf106422bf401a84b30626145c0388035064928fe17e83c91c4238f474644978682125c5308a3f150a40546064a3f88ee11e426984d1147d2a160198a85155a2f1c0ed8fb70d252a1623a847909722cdc385803308e62a146f886c10d761a947088f1909f22e145f2838f07220c9c513839b142d2a160ec8a84966f00cc25c86b91be21a4c0ec8aad150b04145d54a61892e00045308a84954f1c243538f18950b11d423c8359094a0d6c00d83410a2e12e45428e490d792a1628b8033097237c434981d9039e3e8c03887691c3607a40f68e59150604145964a61892e145c01983410972298454086a70ee23e8a530c001092e0d04542851700e200cc1a084b90cb2191c23984750aa615347d187690ede1dc470d86a50d8607a478c8df103da02940ec820f05a20bdc5cf8b3f14ba10dc5304a858a2e00cc25c8195202a27d41b18a85152b392c1894a8597762f4c55383030aae400a24bc00100662da41a08497166e2d8c54a84b90cb2191c2a9854d167e123c3b886c31be21a4c0ec8a84967f11cc23a843d0886295a59bc341097240544fa8b5f16da2cdc1b18b5b07823e4c0ec81db150b2a145aa4b3788e611d42304a95806612e423a8479166e00cc25c8df103b22a545aa4497806612e423a84790262125c5aa81d91be22cde36086bd0d4a38ec043806f06c2143c7d14497826200cc25c847508f205141288b63152a1b0435e86a51c76021c03783610a1e1274255852b092e18342ca8b6c952b)) (q (ReplayFast.packedGroup 6 0x10144d843cd879a3bcc1e6847108da11bc3fc8405143d1fe661f8aaf17a23eb461d854d079a11b4237840517ce29321e6cc3f18622abc5e8803d060a29d4238846d08d2052c319846f08d6292c51387f914720d3c6fd8c0f07e63eb461d854d14ae14ec2a986430cea1a0452d8999088a0bd444686f7027605043948175079a0dec8294c0f807a30941db8c0f226a3aca8b4c9a9133e269c5f3c67f0f352c86021832895cf11c42359168955f2c845f38aaf08e211ac7db87010e320e540548ae697cf00e4590847108d63edc37f87010e161c641ca80a500da11c4237803f009e0ca45f351699f6e1c6c1ca515588e211ac8aa468b839a42b208dc1cd0d1501d670d807503d6046c343455d8aba08828b3c41b07660ebc2d58f46a2cb03fc79851638d861a4a7e7c0411f9d45862039146a2bf208c4d3838d133d457617485a90cb9456602c9158a2b7140427f84aea2b313bc19b51578b5e0fba82ac4a5093a1422508cf1b045d27de508856b123215e44e24581898616022b5c57720a9159e2b585670cb9249e4fc89270af227da8aacfb70e360e4a848c4e5038d1bbe10986ee872f0e5c38dc71b0e0515862b0855f0cb939c60bf866d21220bca30ac5f3087218525cec08f1ce12e6e5ce8b9b02e9454e29a81b10d2d454635786f505dd453e2d285a3095d36be6d78dbb078236528a6c29d0f1138a67fe8e291ff5452e339862ca293019c58581cf182d451e2d383ee81d7126c24f906301d60ecc00e8336a28b15ec2bb8924a2870ccc842914189d6197289fcaf5175a08f45b7513b8cf610242445133833a07fa0c3d13b030e44cc06980f7019e0bac239913f060a3834251809d1db544fe22c836ea27b0e3c48b5127a24e237a89dc4591c4144ce0c384592266121a89cc053066944ce22c81872266033c069810701620dbc1828e0d09463dfa89bc17f05e944d624f8e0ca2673ca4167820ea26305fc2e3512fa24a0e02896c4a70a0544ae4d78827071e270a893d127113d44a60368049009e0e1a893c8d511ba20243a888c0a24b0ce402986c6a133013c03642618dee1bcc37286e92132098281cc64d0c82154a078c0f11e1638ac4c69038a247140427f85f8a243039413d440f881e0d0288fc18d0812447633d852ca237138c283510b91e223d421e885690ab110442a50e1a1f624dc6db8db9215215341ce89daa19312f4808414988660522822c4c521c13d060188f40967f00bc59f5033897e2a8a113c5ad044d3ec62d99044931b13bc819495384ae3ec249bd10b219227741fa89ce915322a44a989371319254e142829112a524de1448936a22f1e2487dd0fb222e0a241488934a23336dc68c81cf1a99445e4a68285130d445688a81d903a633e288acd2d03963572889c66b08fd444671e830e954f2a9c189510f83a6076467d510d9aaa073c6904d4f9a9e36f40e78d1aa193442c1fd90c8a21727044e283f9137944260f091078d921bda882c51b06b1440e1c587e4a203139c1bc901ea1ff013486e4fcb80fa109409743a7874e1bfa4afc4c51f9522ae14388aa927724ec142829112bd43f627481c2a1f7230446e8287114d43e675a88d8a1ef312c0e98c449153238c4618287115143d687b8d1f21ea318287bd0f721ea072c63850f7992a07346a950f583ae074467f50e9995a31ac0e78c5a9d2b39e474a8f489337266c6b08d35039a32d24cdc99b18c2073c638499b83b643a249dc99b051224ea456c8c9115a0a1c47950f3830605f442650aba15626a227dc07709f543c666081cd199121562198854a1df075c0e68d54a1db074468050eb988a073c6254d2b9982075465b4cf79a56075467b50e999fe075469a4cf58082010c67a50e587821e7286dd0e518de317c62781d318a931be86d81d9039631ba86dd0db1925439687281dd03a2075c67e50e781da070a872d0e319e2075468e50e383b607346a850e1897a12dc69a50df897212fc2628dd4a1bb13a472c50db839e319a86cc0310f39435e0218782a1ab349467981d518ad434e63d81cf18c943460bd859d219f0a4481650cd938626bc1c589c0a19713d44ee50c987ee272a863cc8f1a3207346a650c5855a102a861c29112f123be46e88ef11a543066a68db703aa323a85fc8db11a20e2c46c50bd91ba234c1fd88d8a17742ec0ea81db19dd42ee68281cd1a79373e25984bd1b9d017e017805ea1730384089456f87720f1c65540cd8ade033285bc37906d13c8628b80711e42020a85ac4bd1bb142ce21b89f0a163045c79349698232045c4b445c78cda171c1794ae5823210dc57250a9930642a44c250af8cde0bca856c4c5187142ae1c5899ea1530e2c4bd50a782b605ac05850a58b3a0f5a851c5f3023210f42084f519ea2090a850c18d0c8a427e202852c8ddf393c377850ca13b1b7c5f5509b8afa38fa725ce4b21330534155509788ae0dba84ac38d12f5171e3c385c68dd71bac7bd50938f223d9a3a8c5790cc205fc146875121231e1c7b240cd819a0eca847c44f0c5942362318364a11708a416c50898aca08c2816c66d20591a6601786989ab7010c0208d5a9b0b374411e8d84a10f10dc22089bea10b139c199454989361522841c97f130e0fdc4be508187f225fa2a4c49d0a9141de21e8a02881b12f420646598cb6193432c864520ed41fe28d835ca0fb) (ReplayFast.packedGroup 6 0x1c2c37f872506250e8e061846f08d60ebc22689ca82a712d45e58079183e11bc235830f0dfe1c2c3918bd107462f8c60583dd0942054c2268a34894311b42378a32892b0c7c54d445980063eaa05dc0bb02ab000c18d40bb879a12d4236846f17962b8c01a807900ba1a441898c1f17ee302c37f80bb0e1630b45e8841717c60f744fd40bb896a01e4236843107920c3c05d8155075227c202ec035176e0172225cacf0a422b2453b84a71f6a2b52224c6771ee9111e53a834287ff076c2a6847108d60e4c39087190e3e1b0c3b58765167e13f427c85790922148a1fec47108d60d0c1c987190e290ca62a6847108d6184c1c987190ed6123a18ec53b01c319e42a940118b4e1792001c003079a038400841ad8a7644a2070c49f09620ca41fe854d163a11b423580e1063a269c22889a481c32b8c0988c2d01c211b423586b90d821c2c3a18bd108922f8c1e283bf183e1dec60540e1806603840d68ba9046e08f45c380c1046209943888b4887fb3f141948131096211c4236846b07260c74390871d0d861d041ff83fd15c630b422584490afa06b21fec46d08d60aac1fe8ad887ff11b42358b1d16220ff6309844a8653132424f847108d60ca458e8ab50a9a0e4c38b871d0e1638743a08bd100ba2bfc581839506c62c442238a73160e0f14618439588e211ac8b443298992126c194803d15c61534238846d08d60e5470783930e2e1c843858e1d0d862f441a18b3f15922b3453b901f22020d2c4e989d50cfe154a1cac237047a03640608abc865312c4155847108d60ca435c86c10e161c7c5e8839517c602940548aab00764262194c4b1055612c40d68237047a0ca45c3431986f641e2155c47108d615341c987210e321c7c361876b0eca3b84293848f092215e427b4003802213241e68add0006132458b82ab186a0c647708237047a2e0c194c03d1c050c66264847108d61b0438f839501520c62155cc350556051461443199e5e2a92155c131006611b4235861308961d143538a8116c9000e2648b1715ba00cc61a84a30942127c258847108da11bc2358319055604c418e8c290c26112c39e87450e161a9c0438fff0006001c55280a5065242645ef431d88da11ac22a845913a50aae56e8033186a11c4155836317e63f1c7148ee1015208fc552810517450aae61a8c2906d6111c6038a7108e211a423580c31d523acc06c834b06a6109412889b522ca3c32070c1d91fa500460088bcb05560f34562831d06d2133457d83ff01522a3457d8033093e03842268eb3020e04145dc8bbd171e155c1fe823f0b7a1602070c46d08d6274c01c84a3094211c4237846b06960d4c20b90091442041c07083ea87ff00cc238846b072a1c843538f1916b10c76266846f08d6268c4d3831d080a06342a8852c87fb00cc24f84b108e20eec5dc8eb3082e2ed47e38e090afa3b82155c011079a11c42358bc105562f145e58ac506de0ff43b7871f0e860e5453980a9078a309454643fd9796184c247854b068b11ac18ec50b223e269a155c011079a2f0424f8bcb08e211ac2a6844707262ee438b871d0e161d045e88a7317620f143bd8bbc82ab1bfc380870b0e322f440a78c2d18162f8c1e48c1f07ba0eb40a9c47108de02ec1b2834b1425053e238846b0a9a0e4a05dc46f13dd01e6237846b078e16e4187872f07f9004618e801080bb11c42368aae80230f3424f834515ce1bfc38d8e1d00222aac53e8343006e2fe45498fed152d0046380871908e211ac1ff8395072602a455a84b10022017461c40118dfe00c438287310eb21c2434e84dd1f1601940e686c3002208f47f540118da6055431e81f50dda11bc385847106521b0c0ca8e1d068612c43488e1b05fa18dc0a781530556125405d801100f2145c0f344958c7a18ec3c286b5092913763c0846f0e1611c419480310d861a7431e863b1f1601940e684dd092914865678ac90ef62b5224ac1951c3a0d0c258869105fa127c7f58495093214842ba8bed159e1dec56445758c7618cc237846b1bf9125624a85750f15066e2ac823d03352b9e2588747155629f401b8e7a8e371c143a0871b15562a7c1e48a728e371bfc385849f096211c423780310d221c6c1e383c91826300c3bd8b2117b51c6e382874109620ffc539871b01522b621ffcb1d15ce02a45714345879a12c41a286ff1f6e0c3c1e3810716190d16391834507820e8a1a2c3451c3a0d0c24f84b1020e2fb418783ff0e092fb61e383c917d90ffe3a0873108de11ac1ff8a7317db304c5ff8fed17d929ce236846b181d0d162588b1d006e1a447db86ff1c3a1c2c6058c3f14e6128c250847108da11a401c80c3005201bc1a28c3b17ed30fe238846f007e013c1948be2987701f403d8e2c8d230f043484c318ef62c32348c3150d220e8e236846f0aae0e8a392c03716391c6e238846b072a1c6c187444788da11bc2ab83bf088e1c941d1444788da11ac30983bf088d30960838bbc97f311b423783c10aae2fe418b4c0f8c26111a5fcc69107450d0e238846d0a2a0d0a5e8c47108de3ee2557c07306890f365578bd1079a3eb461d43cd879a2fe4238846d187e14541a18a759c3a1da472243cd955e2f441e68a3986c63f121e6caaf17a20f347e247f9818600a21e6c47108d60f341a587f91369287e235847113691fe6238846f1de6)))) (q (q (ReplayFast.packedGroup 6 0x1740a78bb5088e2f120a7c14f06862fcc581854d22a9053e70e86ff0e2a1c640a78fb7162d017600184cb09622fdc5e5805d15c5054e329863d0ae102ee23587dd17c21f8a03cc2ab0cba1b1c2d58355095d000e18580bb1c260c2c05d8ef307be0c2c0018471089a279c1ef830b089a000c33b867b079a11c40a9400380060c2c33f83df17c20f3403c80bb06ae191433d89a107520e04197831b0a060d121abc30b07be11c423783570d6a19ec5118be113fd1ad605d8e1306150d5e18583df0176000c1e6847108de0d5c36985770d6a1214296844f02ba28941d486c68d6b0f34369857706160f7c238846f0cee28945f08a0087531ad41d446d388de26f21abc5b706160f7c05d83cd08de1914242844d089e0d5a362c2a1041d1ad61a5831a8c03049c01443a987520f1c1e283bb1782105c5dc43a9977a0f041e48bff082e304a1a2c34518310c2e238846b136a0f7c05d800308d61804185844b07521f8c5f286b5065e0aac25783550a3d1ad65f28381070e0d540b59157095d1a4629d84de8c0311bc23589cb07be02ec2b886010ca618f632683791f1e0fb2300c0e7017615c4197830707be000c23583ed0c9616ac2c086c706aa1f8c257458182ca0dec21745758a12154a2b8c3eb07d205ac32983868a47063424645219e4a0bca27ec6771c250f7e23683cd01760ff41ef8e12894314ec891865c87bf19ec33b83de868b0f1c5e240bb868a11b423580bb13a512560b583f08907059421740bb894202ec1a2849509fa0c2c001846b08961f8c24144fd88de11ac1c083dd1395125625080bb068a1254214846b13be114c4d34495868a11bc23589cb079a12542bb834508d6101c4ee4429884e10a43268f3a89bb3f1c770412d825a3c22250c345143d12561a2830e89070ea45f24345a23e1014237834507fe113c4de8495079a15dc241449588de273a241c46f13a10d5e4ff8a010aee27ba1a2c40508da11bc4e480bb068a3cfc5eb4345880a120a155c6010c0a12ba0aac53b0d8d02ee24a8405055602ec03c83cd08d60d146148155178a0f244f94155855605521a2c2ab00060c6c155846b01760f341a284a108e211ac15589e908da280c1ab87eb092a02ec1848003079a11a41ee83ab084a0ea44f98be507920e1c5378ad902ba025c41b8f31153d12864f983c10792300a1a2c3cd01760aac235846d14062f045e58613141a17f4316867506891256225846f137a02ec1e6846f092a11bc88f89ce892b15dc0c6848b0cee2742241c47108de26c2155c47108de0aac241834b01761284511846b14420f3424a8a250aee284a250c46f08d611c488f8a208557120c1a584710556128420189b8894311c42358483069626d2155c483069602ec03c8003079a1284202847108d60aac50b44a1890611ac238834b080a16dc05d83cd094228c42fe868f0a151286235834b08e215dc50b44958cee1b12241c3e307fd117e23689d288b3025c1c342ab98520f247d58bc481770f34236846f08d602ec15584591496115c5198a510aee447c527445988e211bc235844d06962882155c0bb08da11bc22582ab1391112e237846b13950aae05d847108de26c405d82ab082e000c18d844b079a1074240844f08b214ec88f906488b311a4237838702e219742e989bd13a215dc4e7444b80f20f342378c07178a0f044de42ab817611bc235844b1396107c20e8417017601e400183cd08d2120c240831b08b20dec1bc845f20523ecc0ba8a67055600c4532445f88d2138c2758a710cb9116623483332286138c538444b81760ffe236846f13910ff6236846b13a502ee05d83e388da11ac20289d287bf26fc4ec857713ad0ca61f1837b02e902ee20280ba855713043488a6881770f34001807901760aac19483a388d6269a194c41d082e0c24238846908d61134229834b0fda285c51883c10aee15f46038a69145e24ac19483a28557107420b80bb061201e400183cd08e211a423582ab06c61134229834b178a299c3f68a1714620ca42bb857d145e24ac1d1c24d0bbe15c475884ae8557101420f8417017601e400183cd06362f141558a67061211ac20381030e4e0dec86287e3065313842d584ae861f11ac4e040bb81760d441aa83cd055711c423589e9089e100c4f3815393da15dc4f540bb879a0aac28d851d094a000c05d831b02a50aae238846d08d60d34513840308ae285451585771459054e2a5807900060f34236846902a61204201850314e22f1432e83df13e20f04603415388da11ac50140bb88e211b423580bb144e0d3450140bb8176100c82a40bb8a36147403c8003079a11c4236846914e202ec24085530cba28ec51483df069a301c18d83c1178902ee28d847108da11ac52b8a270aa619d41a6845e80f30aac1e680bb00f22b141558153079a02ec03c854d08e211ac1c987210d4e041c5468e7916b10aae18780bb079a000c18f831b06c60ca42a684b507fa0aac5814329896a29dc1ff8ab4861f11641e680bb00f22f041e683290175054e1e680bb0a9a12d4238846b02a616e41c987190e3e1dac3b2871309ed054e1e680bb00f22ef40018495079a02ec25a83ff161901e625a814f00f21c5c38c870b0e022f441878e7b0e8e0f0401a844a81770f3425a80bb08b22f2c03c8c1f02a60f241e08c2d18160e8c1ee8be317a2) (q (ReplayFast.packedGroup 6 0x65c17487b90d0e06cc44d41e585d60ba40338af90616065c0078219043a23e45ab8ac31792079425f8ee10d7212640da889a86170b9c1748f4b16e50bfe2ad87a0858f12fc365903285070b9c1748249045906a62ec8e84832b00e479b813d1c59037643d89f9088627ca023c047162502ce78f8a80810f11dc23c805c81071394283407581061c0a023cadb00ea2a840238bc3035200cc04380a515b630bc74687090d4e3c645b1408788e611e41b7915e810738ec71c404780ea2a84059830b1ce60dac03a8aa115b600cc059830b007611e48048bdd05fe06542398475067a2d8c6178071097e145c1418ee1008e152c71c87690ede386c35281eb0106021c0528117204e01b4724803f0bee1a1c209821501ba0e7c34a8736808f2d8c6178517097e2b6c0388075154200cc059830b099211e48048bdd05fe0654239847708ea141c4db84a5094e133c27280a506c22d040418021008e1a841da901d0d0e12641d08c04850701c423984790d821af43528e3b010638e40528f9481672b6c0598bc31f5a0002059c07515422b6c01984c51be21b0438380b3035311cc32a8479035230cc8098c050772000460a90090bb243120d4c3c1061d02ce7468c2e80eb2b6c0598c33098601d40198df10d821a9473c8b6280eb2d8c038828309860b1c019819514da11dc2348479039a2d047688bdd05fe02a40d48083185e1a8428b8f210d123a5c74a8075093218443078ee1042a14cc26b900a816702cc163c47708f20104021833e81672b6c5b1807106862f0c2659013180a0c0c0d480b301722e0401e8b190aca093c06c82c70b2906a601981950d1a1a8c0d4434380661314194c7470e121a9c0d4430fa02a3012185c34103b2076c5cf810515410a0e2ac8557170240bc60242278506084c2fa8579044e1b745f542278dc61ba4725414f84263dec84e86ec8297110c0be8e3e826b0bac2a2865c80bb138c199400380ba04d4202846f08e2000c4d84135800611c423689b300ba063402e800308e2121c226899e825704ac3004079826a185a02eca1f0007052c03c846b068a01740a5846b0006132c1b489a680bb052c23589a700ba01e411380031e8618942ca82570005052e03c814b080a2f84185414b80f22f8423789a300f22f8402e867b1356053c001805d0cee01e45f086830ae618dc0a586331de610c44bc837f1359053e001805d0cee19ec03c864306863a94324846904fa06347798f0d1d1e0eac20d916501361c9a03cc05d07fa1a0c03c830f044e11b4237832906f101e6236846b13a60c3c237805d0cfe11b403c8a4d0d06265c0a78003072a131c61a84f511d901e602e867f08da2754202805d0d060c3c113800308da26041ca84cb029e01e44df414f800615cc31d814b0c6615340a7439580ba19dc18785b7044e163400143298c8610147c3430f88da0ff488f89d6844f017400185730aca089c187867b0d060ca41f984050c8618ec236814b0c6611bc4cb8a4f1fc611bc2368395132d0ca602e830f0d0619dc33d82270006159432185730c6e11b40a5863308de0ca45288997149e3bcc218837f072b09f41438f0712b50dfe30b8f0f1fc10ca602e80030ac6190c747430f88d6117c113c22700ba190432280030ac60df41a583a2844f017432086450006158c1be834b061e38dc21581590cf619dc34184870b220fcc202863b08de27bc50089ff10fa262c1ab822712a10c3e237846b061e0ca44e5437d870216043634329861e01740018625086211bc33f868317c228044fe80030ae618dc0a5863308de262c17a8f0f1d210c3e02e80030ac61914320864308d20ca42c086c7083e0d2c74786250c9212041878466865312541c3430f830a0ca202ec37d00ba0c3a1bec05d08da26fc5f089a086f3265c14888ec86af0a1c2e2430b88de268a02ec30b00ba11bc1ab8be113450d5e02e83fe825b0b640968f830696119a18dc7970df60bd2185c05d0895049e2718fb280bb049c236846b00ba274a183c4c70aa5017602e815d213d049e02e815d213e049a0a7c2f30f0e170a093c3a300ba05c42348003024e15840b5816506962f847768381060e0cbc0a784070b4e19741f6860508320c2c1b2414f800616442c68237098e154c0a741538ed238e20a7c003098e132c23589dd13b6053c5e58c35163a13d44af414f8006131c265854d029e2f12093c05d02d6194c1bf83ef080e194c02e816b06fe0fc4001856306fa05940938eed0b1a132c1b441278ca601740b5837f07de10141d1405d8636054c235805d068a1b1a02ec05d02a60c6c1ab833107ba000c2358395134e19341bc842f024e04ac214830708a616441a180d700510e56203805c86af11ac1c183458696269a1a1c4a3095a163218dc40500b90c2e2658e0d003212ba0a9c3e300b902ee263858c80bb0174236846b1c26274a03ccbcb183e0ee47598c0a80bb0174363834b01760e1c19786c706aa0d2c184800308d211ac0a987dd095e01e42af816d07d9054e1848563082e12bc24287ea8177000c23584cb098e154c05d8153178a153470989da82a7000c26580bb098e11ac1ca89a70a9a121460c84170772301a05dcbcb183e0ee41e18c0b082e30b202ec46b02a602ec02e834b082e12144d340bb8006054c2b186531d4a14fc2a180bb095d017600184cb098e) (ReplayFast.packedGroup 6 0x5c618e86bf02e11c7601d806c8db3199c80c82f082e314ec33c8553060a14ec04f817108f2178427f8339070214743ee915a8d7f0c1418e830f0a7619e42a984ff0a021b641a6915b003238340a2836e863b14ec33c817102d611e42d3834522c219741bd831d0032128c7598e0d08320d943ee431d860a0c3c04f809b1e050c3e29d867902e211e418e85a7068a159c35f830f004e0eca187c3050cf211e40b8853b0cba0a8414f85530c0e0c3c16c4607860a180c303915a863b0c1429d8679053e05c423c831d0aa6175438e830e863b14ec33c8553060a0c7429d82a1053e05c423c85e109fe1b641a682d90c06456c38ec019004e036238dc3c70776372238bc3c507860edc6e54713887611142208a5a863b1afc29d809f013605c423c831d0bc213fc19c83810a3a0d7a388c17d02f605e441046e7804e006436ec29f01b11b6629d809f0da70ce41c046bf8a7619e40b884790d7e17842a946bf85420a7c2fe860905b11ad6182816b0136027c14981128d57239c42988c5209223aa351cd1306e6345234ac4411d8d1a362d482788d13199423f46878af60a3473843db87360f6c0a68e52860b0c143ef463d89ea40b231dc59d0e6a1dd2184c74b0d5e3b1a182c30506120da231bc291209118ce140906e87530ea41e383b91b6518463588ae48c1f3ef489b460182f6046409945c58be6199c30b45819eae3dea13ac5a904e9054e70d81528ae335ec11e8dba8abf35740e68d2c8abb076c0ea8cf88ab73f347a44545897a149c71e87468a57192c32085e88a4b34ac0ed90f08a0b34cc686823b1a35140e2be905689bb063489d44d79bb637341e08de089ab14ec1c044cf8b5209d476980ec894317cc73e86610aee1ccc3ab445f88be238224ac4451101124e00b8015027e04ba246c8552215108e32e8423037911c62c585ea88df1014246446ba092213a22fc85120922392225c4eb0b663eca113c8b5044e237a223c38b11a110ae2028e6e885301f41b0418f831e447220bd0490ff9104e2628f9287ff19cc2f643fd882e118a1f1c43707390f7e03d851e879b194c32285ec876b437c8228d27096634921d5c5830b0e12ba042c0851bc5086633e821881330bac04c807d02e90ea66c983bb1b390e8e0a280d887433a3401a8f38873f169c1f64395806a12dc2698f3486ff34742dc8d2086f31e44719434581ce169c20383ec8687139417f433f85122442187c67309410c2e77b8f5a85ff039481e42db8b664132154c4170199096e7ec890e84ab084c7a68f731e8908560f68f4883d314048a741bd8ace0eca0ddc4a7093e140a0dcc41f027a11820dac4170765069e2d4914c83370fdc2e441678a760cc41c340b7a12638ca005c49d09561652004cad316c201c458580b7006600247dd86c080132c2c60e800900ce05b40b8815f02ce0ba4172800b2066308c0e591491fd22e6a05bcc1d15a62c2c25f8651016e002417282e702620b64324862d033618340b6817102be059c1748ee70a561dc47a586c316fa40cc11c82551735002e0058ee08337145c5b040b782622b4c00482e505ce0b643158c23183a12ec3068b0b16c2002c28b8ee68017002417382e905fd0026004824d16f90026585806702be059c0b6817104a22e6c0e5825b04ae308c261800b001e08dc0d386b91c021b6453c8009037a134c60b8fa70225002e60e82e70016308c05b8b1916f902de5b08517097a0bf40338ad3006a01c458580b702622a0435086a51c361b044878f49033638c205bcb6115a62c2c03880350a2e12f417e8067016e386c4878f4903363efc770419b832e085c10a849903761a1a05bc2e705ca1ae43b48e311fce08dc006c60d05b1002e5b08b0b006e0c2c1e08bfd1f3a2df41878559097a0bf4033819714d60b6c28b8e310d721b0435e8e1b0db212643528e3b09aa06e453c819b001a02dc15481e9036a2b4c540800b0a5506e603381b91e922b4a187c23d16150c2e58582e705d22cd411b82ff847a3d2c5be42a788ee3c7214dc1f71cb10a5605e80d901ee3b6a149c0390ff109761a584530a763cf2110c4310ee5087624d84a70b29086614d81f18b5217b20d2c4bf034907be493856b125107960668f66836f1b7c04040b9817215720d9c5771b7d069601984dc828f12a42518504816b3c2c4c68fb081030a342bc8242808b1324731400b8066069435c8e1b1e9207bc28b84bf0d7a38ec36c8e010d86065c0a38e3902f2198c04081bd0016011417f86aa8103124c26c82210eaa02d40ab400f85ca0ba416d806714ce2be40d9823705a60b545ab8ac317923f540f28bcf0102003c1288b8c801f145c77086b91c3607ac35e8e3b0d7e1b9c36086a50db239dc0f781f1097e00cc0e5800e810306cc1268b72801f145c15382a90ab2096c110800f001202d412e81b7010205ec1494081810205fc42f41e584ae06ca0dbc1570df21d540db893f1d8a14920dbc6670cc20a520d9c1b306162be45ab8ac31792243c70d86b91dc240cc11e8239179e09545c641b386162be417382e5158600cc0d9823d04722f3c5c6825516ae2f2425f90330d821af43528e3b036e0b643068fe6836f2d5c57c803302622a020d9c1e500ce2be40cb8b5715862f247ea8ee11cee1ae40d981b703621ec434341b395f22b0c5e48ee10d722d5c73b8fd500ce))) (q (q (ReplayFast.packedGroup 6 0x1e9e13c827b052e08ca3d2c57d088a185a3cac6530c8a150c29f87938b0a17a22c5cc1b0ff90f6e3ca86f10f261cb41ed45858b16161401347a3931a3c2a3d0ccbb19c208f466747978bfa40da3bec5a70bd118e621e86388e8700643d9472b9f5e387470546838d063b8a393c4c70b291bae48d891f07ea2462373c05718791b4604f80288d7b11d42298e271d6e1972350c5f50f7118e608c8e532082410a2fcc98d070a45622c7c5010c0e0aac09745758ca619142f343ab89ce4502182c305075507a618281e885270c1414942ab860a0aaa095c3050255047e182811e8a670c1489144af860a453a256c30522b5126618290b8865b0c1483a431d860a2f9213ac3050e55097e1828f7c84b70c147bf4259860a3c0a10dc3051d3506761828f3083270c143be4147860a3afa091c3051ce9048618285f881d30c1407440ab860a37ea014c3050051009e18284ae803302ac2568027094600644a940ab8242096405582f7028e048c37380aa82470484055857505ae0b4c0c9818505ee09f4033872f03da12b401387bb0f86199c17886f70de61b943678263173a1efc3de80e7068a0ecc091825b0e4d064e055812105ae0b0c17b8575033e06740a284dd04be086c0c98cff1a8e08f46b2421b833e06743ed87d104361f5a12fc19f033a1fcc3e987fb0437084c2be8d48832715d40a2813b0156048407a818505ae04c4033872f033e067419686f70de61b7c37286cf0c662e7410d819305ee1cbc0f684ad0c2640043fb87ef02ea096e39f831d041d086e09080ab04fa15d40ce8d0119962fac69f81a104b5048609080ab053a1f220c9cd43047a33ea090c7e701560bdc090814784a20a8a090c121028d055e73c8f1f0a4d051e05582f70e5e07b4107819d033e039413d86430ca6154c25184a90a1104860ce8575014a08340a381210f42055c42a8743133612fc0198517095a067c251819d1e423c6430686a70d4a163c3b886c11f463b846a2823d1ac5055e08280aa824308340a38575033a33f427a87e4815702ac2ba819d024233c431c815703260a4412f82c90f2e1eda0c9c9230f421f320abc0ab0aea06740908cf10c720a3c3cb87cc824302ac2ba84ad033e009c251819d003209d409086391a82055c2ba819d015609d409086391aa612fc69d8517198e067c6a0872f03da3b8435c86bd1c3638ec487821b0326126410781470592354427a87c0893306743758d3a83271cbc0c989230f5a1e8c16484990a661f6231cc28105120a1449182c90fb109d60558575033e0674052820d028e09d40ec8cc91a8a34f46b08033047212fc71888b91e3109d6052819d198e354c35086d082431e5c0558575095a067c251819d0f9a048410582c905a21f2c0a387b70b1e13d46a2823d051e370a090c72f0f4e02ac3e6857503da12b40cf84a3033a1f1c107829102fe0bbc3368d41198e354c61b86f7024218e42978781046e08f46aa85c30b1e13cc3b240ab833e067413a80ab0f91048625f80330f6e3b8416a82d305920afc36086bd0f9e1ebc3e387c50d4a38ec77c86f30dd204843d280a51e311e9639781ed041e1bae2a58e388d4306740cf8d4119e212b401384a300321a943608ee102af08f44a98d54815715d40cf819d0156055c6788d411a76331c6a980331e321a843528e1b0d821f8a368c19d19e200cc78c8d3a82af02ac140828502ae08243ea41578f4a0b243d440ab8fc202942ba801f033a00640558cb703ae01b462240ab8e5e023405280a901560a042ba801f033a0064368815700da31c2368c01f033a00640368c6482af000c2ba872f003e067400c815700da313a0abc51705c600cc25f8ee11dd21ae436086bd1c361a9471d890f1502149c2fa81170a62198c72b86d102ae1baa3f0c0a5003e006403687e08fc7243c1098ee08fc315d40ce8cc70152319a2bac72f03da21f417b88ed0fc21f8c107867f033e128c0ce84a901ca069c2ba827a8fc721f408487e111da06740cf80e504f6190c7ba47e191da21f43f082f70e5e07b4107819d033e128c25480e5034e09ec32185758ca615d23f0c8ed033a067c072827b0ca6083416d801f09520ce422c87e122061f8a47cc57d087e185a476c72f03621f2243ec72f03621e5c3e44855833a20de85d90d318a120860e98d0488ab11541b447fd80ce2c540e98af48ff334ec0e78d708fdb331c0e78cdc8d2b05f434a471b878a1c6a31fc63f18dd059e04f816685070304141409d860a07b4397809c8daf10f482c46d58cce417a31fc1d721c514360bd850c88ab0dbc22a8360812f025c363446f831a11ba12fc7970f8d055e36b86d502ae097c31f47eb9d5e39840fa45338a6630da3efc4a30952141a3eec03515011ee608b85028f6b11343b947b1a22a44623d5c1d119f11e8614b8797833e067475e478581ce45823bdc3fb20951d9633a85528eaf354c6e081cf1a3d1d566a681cf1b6d1cbe3da82030e5d1d160bf90ae8e5f1ed439782050fc21eac1c787e48e870674292c52521d6310a3a0ccc719760734623473d82d607fa397c0a10a8e44ca392c44d1dc9054e0a98f488c5f10f42e2461d86963cf22a0c54103fd186e30e862f0c351c8618291231d0d1c7e4ef8873087a274a35fcef708961e22278c6530c8a1792187c5a509e105c6182809f01360c3c0b884ad1e05) (ReplayFast.packedGroup 6 0xeec5094197823a011c0a290150f7201840cb847308ee11d45918b0904820eec1e886e1146628d4308888480cb1ee41ea806505c10f56323847308ee195418ac5e5126d0b8619184730f72018423b847917162dec3768b750f960eec26180430f06284c1c68a3480cb11d4239811d008e0514231860d062208dc06080d9002640343dc806100ca0f545568bcd062a2d2a032cff100ca0b8218ac1cd06290b865a78a8316722cc40218f4107a21e2c37f849105c1019626d8a8f1776019424b847c89b73edc85686ff039a1c2c2d04469882a0c440308237023a011c5bf8b0f028a030406c8ad7002600f4000900d08d1105608283108747458c3b343158772104a032c02f008207340324311832e08dc32a806116e205bc18a82791e960a941884315832e2d5408e80470f722ebc57b814500c22dc406084c3074611d423b8acb173208dc272841503da2b045d580331e921b343838fad17220f0418a4311832e2d540308b710f722ebc1d1847508ee2b2c5cc8fad17222eac1888ac0882b41f472c43a3832e2e4a0f1c0c1074501860cb868b082a2bdc08e804713ea1a2c20a8b2309b62adc80a8b090776041453f802d0c9e2bf47a086ff0e121c8c34e81e30bba010405480608c9f29fc55b811d008e05cc0b084791f3e0d8c04380b1160a2c04054883a882b08f408e804713ea08dc0a28197175e04246138211202a1f0408286ed15d2193c08e804713ea183462084151f3e1cd45e94415897e0474023873517a60d8c0438bfb082a2fa239ac3b91d1a3e1437f87350fd11a2e000811d008e27d410887c90d15136e0cb87bc882b0dcc704431187823a2a0cbc7b9046e10540608197007204741d18046832f10540608197051e08dc08e804709b6051408e804708e611d423180d90c1a00ac01e831089b708fc0eb8ab0862340545848b2315fa0f4c1e08778832f08dc08e8047032e1ee480a84150182136c5848b230bba05143b6810701b229fc015803d00862bf403283c106211db63dc811d008e051420a80c104fa08dc3b644db8f7210540608237047e136a3b6c16f02c21efa26dc11d008e051406c803d215a2f4a20ac76d0f5a2e2a0cbc27d0caa05bc0d78279032e08dc08e80470c8e11cc23a90150f721db43e285e7010e3eb43e3823f18222e2c5f48bd30606030426d84c5028a08c42318c410aaa2db430684148f8f1ee43b69015046e2c245918af315fa3d2c1e082a5156e2bc47458b1e8f8b3b0c13e86550f72191c2f4827d0caa05bc0d782790f721db411b87c515e61f1c7a547cd807203623e3c2bb115d1f1613e8237023a011c0b78161047e2e2c06081450f7f036401c81128f7304744fa804681732e440b7865504ee2dd473288bf01710cee23b847906751eb611f8af28edb08ec11c8b228e6b1c8c0f1433b89c60cea327c64f02d20bdc389c2b705b11bb6558823d150d1ba60d7840f098e176c760468b80022ada2d0ca9d15062a6423ec3d10ed911a65df8b3d0d162a721d3caed163e2c0457e8ab716122c3c74683d1074d105628b8e3487ab11dc23a8b89159630321e9c5550aae3ab458443c58522255a08ec11d207e16821dbc1af1082075453f411d985604721bbcb7906e62dda130c341081e3f3c7ae411d8c8e193c218862d023a0ddc130888a86ef11cc23a871306ee10cc21c889486ef11d42398713112210fc4464261823a11cc23a8261110e2222130c47308ea298212ac5d91d85047616982d7202a0474130843904aa11cc3dc8933059e2b44000837717320edc0848c00876f11dc2398a5507ee0f1453185db18210dde239899d051623d2130c255023a11cc23a82c305a60b3c16b89311332098414588f084c311d4239893114b615f480a826106ee0edc5cc8ad11822176c000437782e605bc0b0816906ee2b045cd8baf0bb200021bbc47508e624c44bb829d02123d2c4ae821316fd0986239847708ea37b42c88baf0212309a12ac2d7023a10cc23e820d0f59047623a811d137d023e04785350fd50476239811d04aa0b5c16182d3059e25d4497899504c20a2c4754261932a11dc51b892f0ce217dc0c1826112b205bc32a8deb0de61ba4727821104ee09ec76787bf07f2292212ac2d714890476239847708d211e430684350be6285c51a82c305a60b3c4b9892d131e405416f811d0cce1f1412a89550dda06bc76883d50f7e09943e58377148200042ee823d0f8e1fa21bbc3d106e60f4c1bb873508290f5616f816f08d219545cc8277150a08441bb83d51ee2393a3e5cb7b07a22dda376c16f08e6195413d82111c9e1bb436f8081034e290a3dfc1af04ca1efc2078001156e1f26574823d157d1efe0848b0f0f7e1f1e2ed85908f8b11cc14588e68f7311cc23b847514aa296c1cd8a4488fb11e423e8433086a28741c6884688fb11d423c87b9071a11f23dcc83f087e21223d6c47508f21eb421f8a5d071628b23d6c47508f22b7c50a45a18f5a0b5c3dc42618b4209fc109826105e51f0e0d781a68f83304411e8b7a8f7f1efc61347bd968a2c3a3dcc47308ea1ee43de8a028f7f08f45bf47bd941a10e44f947b98f7210fc2198a068f771edc441843510fd1ee64fc843513e11ede21b8443140d1eb623a87ad0f671ecc22090b28f6721fc219887a8f5f01040218aba8f5b11cc440847317e227ca3d4c3fb1d71)) (q (ReplayFast.packedGroup 6 0xd1e1a385968dcf15b430546e19382421c43646db81ee040c0ba469d8c9619042f3469b895e048a208c4b71e690f6608580f902e903ee07d810d02e9047e08f817487af0304014414d8e9a1d24396873307ae0f6431a814d082101e608c85f300f11a2e74e8f18824319cc090862c8cbb0aac30346558cae19242f44087810e248a327c97b071e2612323c3470461163e3c481a709c2142200fc01d003e006c27f858e8c23153c26f46078a3a0d82302c5db04a62d7a2fdc81912ca0e344b545ef8362199c142910905e51786404838d11a1177640b838d1285078614281b103c116861c689048aaf425440d442d855610b2180c515060212ec2ab8e411c85164e1738607042905be039816e8717248448b838b123d1636221843510e115fe09481250051159e2f485a30461158603e835e8a53096c058452185d203940ba448381a2035c04e4095831202540ba41e183c2441c6f5445988b244a2223c8db1012236422c844687130d5430284830711122633b844f0911136e22281aa898702740ff449780aa01440ba432980620ca21d8cfb10761019617582e900ca019a248c5a7080e17a223ec5f5029511e6896858c88ef22bc44d8923050e2272000c0010dcd0eae00083aa88eb000439044738002284204cc0010131108e0008422837b00040de429580020a52234c0010a5103f600080fc826b000409a41958002065220ac0011811103e0008566880700042b043d58002450a1e9c0011cfd0f46000915c8777000479b43b7800238b21d3c0011d610dde0008e86868f000478d40c78002031a0cec0010339012e000804a83fb00040fe4341800217ea19dc0011d550c8600085e08247000409143158002389a188c0011c9909860008e2484ab000471140bd800202f210ac0010cb905d600081748357198482e411d82f61484764406182f64544286404785220fec1ce4043895e17a2017c0010dce0cda008c67b08060042000c479005e010c1868061006a0004804811d04aa405402381ab1cf60e9c37f8f011c3608545784255963e047602184c500c200d41e84061808600bc0309017023906ae021841507722c3a030c061156d04760838ad68223153471c406186ee010a02fc8d911a20e2c1c688db041a2022023c107005d010e0888061023a011c0d583630086017c587404382220184021802f0c8e11cc23b86551f4e0c52088c061008600bc323847308ee19542058fa70222179a0d5c0611e5e00ba0cbcb3b174901860178061020e2efa0b9c20d22bd05be77080331675058648f891707160e34490820d102902e6253849f0a0d021e48f83f9123501964a481b112110186030804307e6191c23984770caa17a449b406180860eec188404380862b1c8098043177600bc030816f0caa11e40328bbf000240242638bb3010e3d5408280b904ee1b6c732870f08fa2cc2043c043177e018423984770dd60474023847308ea162451e406584aa0002021cb27005f0c842398477081616dc0178161202a2a6402185d91f5a2ac4547833b0aae065a021c5b7005e0584021827d00c2191c32a83410bce0edc5978c2b068e00dc547402f823a011c2398475005e0514230402f808605840eb806112be0194017826117a6130c0d586c10d3605cc1a080870bde2eca032c26102c2018408e804706c6019423481610086075c0178061098606ac360869b1f160f542f78bc7148206945ea4261808605840eb806107a630ac130895f177d09860b08043185609541a0826102e5017e030805f18410f4e1f9832082c3010c13e816f02c20f4c0894321808609f419043d3881e16dc53f8061082a2d6c1a085d91f5a2c8c57e83d307824362207c4730caa2d6c1a08087202a43120b4c0a90f05010e021810902d10f460308fc082e72cbc0308a8f03b62cfc35d8e111c2a2f32021c16907a2010a031c6bb1c223e6a021cb0f00c2010c3608ad71dc23082021cb0f153a00bc0b981610d361c1c02181cd167a1ba461384c30162018408e804708e611e48af831318422efc1b1805f95ae06945f7404380be0d040438bd9008600bc03180a915ad017e030847308f22cbc3d781db167e12e402f86bb014a38447ca84f8832f00dc0cb43b786820edc207446997f62ba40d28c40882b405458443bb87762f4c1dc901518210eee1e383bb14090f460b4806108e611dc49b829f0dd50c46030847308ee246414f893682d32bdc545817302de11cc23b816102d20c445cd83d108150f560178f8887a340545cc802f00c216dc1e885d91f5a2ebc5c8855721c90f46017806106822cbc0ed834686ef018459a433b95622a641e08a8e864305bc0b08112862305bc0b083f302250b862538592832f0184547879d15610186188810900c1019623b8479165a126c5ae4061823a011c20a814508d240543dc8311046e11cc23a84630c1a01940cb806101820364009833b06ee0f1c1708b0106422ada1bbcbe906422ba2170c2e10aae2a647c28b3686772b1c5d9832186760002170c4c31f6e1c143ac857f0b720d0419d900d15223e14599406188d2105480a87b900c22e2c5798b7b0dda2dd459483bb1f09065e08e8047028a018411b803d01b2030455f8b77010e0002032c11d008e10540a28469202a1ee4030823708ee11e4191819700ca0c8401e80d901822e2c5bd87cb06ee) (ReplayFast.packedGroup 6 0x279e00e89e6942b36a42dc8dac9427095c6594a11901223441c788da94170cec44a4333a2b20cca503c03d077522e63f287888bc30f3407043118bc223620b6c7430cf23b3c2d485e916321594188415f82be05b408945638e8619e40738e5b0b4e0e7c248815f0ac622e47d24a0591a20e3446c4a038c96168c1e24a0181aa0cfa4ffc15d1c8d262e3c986790a0213fc0f4898b0bd1157e2af8987051e244a4fcc9f9188d27f61b48fed06dd27ee0e58c6893f333740ed8cba93631c5c4d88ca893eb0e1c04f8efa86530ca462a49f3a1ea22144458b350a2e340a445d0f5111622124f7c7ab218d0cce7d883331c2e13ac13c41d1a18207444f78c6a93db151c4f649f18a560f420e8c1d303a232b24f7c1dd03a2357243fc0a9101121f643f847788ee076443e49ed814207fa4ccc99921ee07740e88cc893d702a462a484b909636624f4cfab06d1279e00d812f092d03b60768ea0937326c462e81cb18d926c60eb81d119f50ec60f68ea0846b0ec411a499d9ae231d40ea8d3a9333337462381d5198d265e1c0838521f91bb63768ce090fb075c65647ab90fa1eaa4cacc97132743bc690498b8bae17344c5498f8276125a1f4cef71c5624f41f483eb09da40f24c5c12308061c9a077c0b5038226340e180ef22ad1eae3d58c5a92ef0314119495d92ba27024bac2d90c12118a4a1cf831285181e1b78369083a181a4b9c98709ea26124b2c9a7073a25e20a1c143067125761ce897c8c730e6c31c495b8aa61e6c83f49599b0a348a133c267055e05d20a1ce83075504fe0a1813f02e9255e31083a692ab126c76c48a3846641a420a40c5818a228a4a9c6570c9217b24a8cdc3047a35fa113c8a7044e23720f8c67b03e11fa6157813f05b108be28e83588193032406287e9045d253628e835e928738dc16c493f8ce6179a28ec51b0a3924e6231836e812f3ddc7d98543012d24d61e887228b6316c477f493391be22d446c847d109d24c6252849d0a0d24be220843f10f1179632586410bc924b685589a6877b0ef46ee492b9ed221ca494c31d070d249e46789ab09ea26a248bc035154d2446741833a9217145444545938cf2164a088c4b302211e9e07287a68d0f0fdc34343db88720f6a47cc66511f11ad60ae86b4829f15f40a74905897e3f9a421c03510851e660be8798871314fc1c447a98cd61ea219dc1af067523de28590e08c1f05e430745458a2e1512250c43b094120d6065916681e316cc078451f93e6279c1c68834878b1d0c28f4289878a24e4144899286c30d841b448f58522282a3e2c7c50a1123a61ac835b094a22f600d8e58885f3aa421748ab91d222ac46248a3819205d2433cffd1e3e390a3c9c4ff0cf207a43c946eb8dd60a2c140893483e707cc179485f90ce0a2442f42879166228c14388bc88bf22a422f411d8cda0472476c6610af2170a032c06511b1147e0a3851e91d7230447f81b11269230e48581b11299066e2ce819a910711ec44140c7818e06f2441c0dd087e110444148bf8b4e0ffa45cc2ab028e0852153c2a7042922c62998320812b0bfc0c48497012a3962457c53d21f9226e03e835a912b125c72c4311862212b23c3c66b0af6419c3d4455f85160a44491455da1d215742af42f18b3a19b417887870335224633682f0911b031c1d94125824a097a443c067110e07440e58a7a911712f4888852691131dbc38387471f6e3152443c0671512073457a48859cd2321a43fcd191b6e076c64741978066065a43ec1d7039631aa43dc5370a7216142ba48598b66102a42bc1af03860cee033833a8db315dc36c48558af217cc36c48538cf2153c2ea85928f471e8c16d484b9a960754643484991be2364221884e908f3dbc4294561934e25e44d6904910d104ae09585609083110c436483f992220ee6de81db1a35206611187348f671ecc50189f30876220240bc8c911e622ec42b866d21611fae4d187eb13551ff601b8cba8ff7352c68881cf1b311fde0e981d919e51fce0e58d628fdb1fb465d47ef8a7a43fa3f5c3f9134d117e22f88c28fd30b9c0ba433f915e0cfa38fc85910960a1c426458d8e3e163484388788fcf192432d85528fcb190c8024397872e40423f1cb270bcd146667b8c5886c30d8420f836e898b01f40958360881b13140e6903080ef146403b837315720d22020c041039a103205ec0bd00511f8646787db92f20a140d389408fb326ac86188ce8faf227c460827f114d1f5646a88d307ea23623e9d1590666385c7bc47d185b6456478544779a5a077462d433f88ee248c148833e8f9f22c4466828711ed1f2e27085b48f931b1c8ac47c78b2e3c1a1f2c3e50429147e28f80268f8b3b047bc44c18982131485a8d388f83035c19647bf8ca619142f4460389c6455a210c2e7042a0c4430142b38566108424947bd9da6179c2d481c88c13182481a47b9881e3a9a3d7c34f0d8d1eb64c489130af2261a1bcc3791c5516ee67385bb19d11e7600083388f07125c0e047798c960ac413d43578b3e0d5a387c6230e1d1db632582b104ed1d9e02881c68eb3000419a446b91de230446f846b11b11d3633983d08e6b0a5c78347238676071a301c603004d0a9e15385af004d1c861828574810b37a4042470f8c520852376ccd90b723372374c46707fa0da22cbc5b10b5a009a28ec51d0429))))) (q (q (q (ReplayFast.packedGroup 6 0x8c227ccf5b127a27b21cac921123e0e4440a432993da26da14ac82703bb0e444e041d5877e371a0e8cc4303ba33020d4c1d50a4d057e24d84a5094e0db43e3407583ae0774698404182be082c0d480750082069c86d87d6835301044ca815f8082082c03a81a70352057c16a87d682bf06a4020815f08120fcc1058075034e1f5c06a8328835301040af85d30e861024105850109fe01d4443837708ea0aac3f0836f028a118a03ac07521b60e5203ac04102be101c204820b0206174c27f81a90a0219e40d3820d0e86153c2c981d11e9613e41bb80750556034c09d8145052a1e741b7915f0702026c4a644f9a27e262a0e8c54f0082057c204820b0ba60fcc28084ff0e8608dc06a898b06ee204415587b312c901d63a1854f08ea164c16c404183a201d410580d5008222e419f404180ea0b5c03a80d50b2201040e890db00ea3ca410581d109f1125624a871e85130a24455407583a222e410590fb00e9123e439838d10d501d6247820b00ea0744468909709f3057c1f988c4892b217c148828510c1123e0e890da80eb07440af83f30416152c3f2878921f601d41a9445f8b7a16fc676441d910612545064397a1b60c421abc957035100060008175005e026c01443539182237445388df109e0d5c46943299182212487c411d90d204744b141d1841a0744786832904160cb40e8823704160ca423d854b049a3af44548397119d0cb64bc89a1104626ac4d1868712290ca60e88fa11dd602ec105854b065210bc2a2432983a215447758fa120aa082c772844d1e1a08dc15f860b049a3af43e5837721f6262a0e8c15f07e6082c279854b1f420744194840b1e5a3ec419f80410c1a0b5c196848f1142238c470878710a10cb627c88ce865307440af83f30416152c11b840b1f62035416a82571152117c87a88850e82285c85a8035065107467d0815f07e6082c2a8820d0a960dbc1b48431067a102c7d8832d1e5a0cfc044814512ea0b143cb81d10c06203c879839d114a231c42688b30dde2272196c15f08163ec410590fb02be102c06a823706d20dbc82a85510a9e08343a1854b1316035c16a846306960d4c20e832d054e00fc258831121ea22143a08a17006a05a449c480f919222ec47888f3101e19b489b90411e0907be220839c83a343d450b851703a101060f78ce11b8a34846ce8c971aaa02a402049f38182105239ec3390f3a006c097468d8e7a1a322a2c9f70a890ca628b80710d960ca24f5c01d014603124d8c7430a6e14e4390499d937620cc1c689de9333169450149958e8621ec070498b801e3f0c57a49398a2e1b2c62a468983021a2247ac5170d952046280874309fe19e42e982150556048c49c4417900e203c20b8810909700d47ef435f80f60d7a2abc55713050e56106854b072a20220eace3d062501d60ea89991096267425e80752021231681f88c491a308342a5839510152316106854b072a1046403839d101d0e5646284110152321c1ca8c668823311c66a80310822331a462cc9301523372208c4d319ba104466a488b9c0e4042301c8c5073a239a2a2cdc51ae636742a28c9689f343d44458517142d11de21e8a5880ef344c6818cf100ee34520e8c88b091e15ac4ca415f83a2057c102820b09f223d446890fb01ca37d4089818d08ee180a494c8d31d96236247ac1d1040a26340af88d1191e36e46ca8da10062373c43e8b471a3123460af81d1040a13e407781af00ce3a244ff8937031a14843c145e19b32321c0ed8d1089f319e41e68e9307a2215a1d1c205131907460af85e10a46082c0e8815f0fca445a0e8c15f0a96074486d90bc83a307446db8c8f1b7235342698dcf09f20e8c68c41d5992a354c0ea8dc08fb714047d547b9840a39620afc52302bd0e5e44290f50e8212f47e189eb072d1d861d48dae8d9712fc3658e308dd7103c1d645639a1608ec69441e983d208fc11d8c5283d3321411c8c6282db35dc688823d1b39057e375816d03d2057c10587610fae234c46c88c101aa158a3b0c15f0dd605b427f8205038627ba375c1e902be153c1058205041a28044ff86eb035e26341c3876111ba234c46c8899109e23445ce8ea30f511d863b087ab93060a444ee476191ea155a375c7ab0c07234c46c88c10ac73b2c427442f8abe230444f81f3851a23720f4c15f03d23eb44c541e982be36e401289ff0e863e842848ec109c624a46a68c8f1a3227bc25f8a050ec1057e0f48205041607cc27f816d038614042b1815f13fe3a242a78551041a1d0c3ea86eb01a21e4c06a87b90fb612ac7d68743143e24a428886030a5626c416a846306a210ba301c5cd062a162428e82ab2119144641389c1071a26ba0f9d0fb016b02d449b41e99f5a07cc27f820502da070c28085630faa1d0c2a589f30b4617340f48ea90a1e0ea444541f39f5a082c10290bd126e039c72d80ef0c0605dc28484c7110a07cc1e3899483e7152c87a820d104e241c4be89c11116023433885170a2207ca4c5c0090a9e1d0c2a58d95191e36e425e80311cf61c0c71d85270a1e262a4f9c54b110a123c306888709fe14042a785510e8617a41bb84030e4e0aac11b89f31d663f0c1dc8d16943f0ce402e8053069a1b1a50ed12500b928066fa8a0082af145c0ab4889897e38e2247d0f5110a123c25e8888942f340c69d81cd18e9) (q (ReplayFast.packedGroup 6 0x2e449887df0a16063c03780d104be096c1a983b700fa150c10684c480df00ac0358189015a0eea017c9c1120e25140f0897c805700640c4802b001a0064106850b031e062473580b109be2324048860711a10036101802f06ca006400682570bd5003600c800d00d600bc1b2820d0412025411b806900b60624052811d1e5e0c7c24d849f09463bfc05e806f01e60edc13a888d022a01f41b5843105aa093423181251eea43ec0cf865f0c8600940b78e8f0f66025c84180771e4d0476006802f06ca03cc08e824d024b09cc2d88f06823b0d94006806900d6082404a83b701e6062487d8743017a09d4092807d06d225e44d5884d02390d960c4800d00d60eec056800c854f234c4be89070e7e27040f08944833f234c4be890710da1cfc4e3894502f617ba017c105001b00640c4800d0057429c089400d8312080c0158fab1cda126c77a802f112a00640c4803d1f8a3eac251852901a20824061860301823bd47368203041a15242588c2b04fa02940cf818f0bca42fc4cd90cd125642a41c580610e26003441b860d2296068439583630a31067e00c8189041a02943e586430a5a24dc2ae844680570624058802b01ae025606888e280573bd40c48e6b003208341018209014a00ac318818f0f0642fc1da8525001a3fc4472402b831200640158591142611241b788d08057082415181890162024477a8e6b00321d0c1da8203014a13341cf836f06d2181c1b28603012a27dc3898265033e00ac00688d3032e0a9a04ac0190406082413e8189089202543148937107e282c2ae436585520d921cfc019041a08241cf8603112e11244fb8927135626844d183f71bc90e7e266820905463bd400c8743076a062410180a50186239c015836504ca0034467436585461e8c75484a709562254423435381ce22341cf42f18bd60ffc2ca41bb8e4e187c18a419791aa0fdc46e412b9f2220d47fa412787560ce2006c8370a4a266c28b868b1e420a94006409383763cb2045c4bf09690066084808b0032397c035865b041a024c2038409119e24b422c81270b15024e2858197124e2e8200cc08b05e201ac03480930812101c10680ad01f604ac1b28019125a229c29f845885e3024c204808b112d024e1b28107041a022c0c480b104120d4c00c8091012610143e0842f135625e44d089a3124e0bc21b2c08b119d0d4e0c480b11cd60d92045c2030116041c72f419785d20b9487d409588a60dba045c107012a1024203820907e606241068e6d0162022c0488093215224ac0cb80190f820e2c0bd828b05de1bcc36786f70dca433476589db13962424319853103ea1f0c4a44197841a23da04ac107012901de0cb8076812b0834285820902120fcc0c480a51cda3bd405890a70122024c1b284051d02182c04a87430f82164421789f7192e370c6ce8da5096e435a04ac20d0a1600f47d583d70936025475e90db06a50d960498091041a08241f987430f8210bc86690a912563dac1c5817b0af60d942e3491183b2075c64e48f7925624a485448f3909e21dc27a8874912f062446843658e7e3b2c1b244c5898a0da4496473f8e7e234a446c18904ea22320f2c1e51c6520fe460884f11a6018446b44c18982376226fc54909bd1b8644b883e82df347466e8dc102de36a21f8cfb1034e102a170c49b05c108c6370895c844b08c41f8412b9f66025c25284a90255067e0cf825b044a422a468c20d11a10d961b288d891e3072c6ab48e78312238c05848e5806a4352471c74304b5238677b81ff13da4212305cef51cbe182a468ce6b125904a60948d4e896b12d469a84bb1a6d12d625c84b5096634e2464c3210a15231e6f2823d1b1904a669881cb1abd0496094812486cb432c4ed40cb81960d923d7c5771ce1191e3d78646915b035423348ab9b3a08f46bb4881995e320c11e8c5a8f7733a4668823d197d0ade32080d9017e0ada3dbc7b70f76220244bc0751962076462e4893943621141c78a468f6f1edc45543d7833e0f5a447c40b11ed1af633986bc80f310f403c4477927622b2042c27d010910de2d58eb2886b10dc4498897086a223a21bc477088610dc52f48c59be63672118c64304611ffe0c087fe9177325c64383c1191922e650a8da69167027410740c5818a08b2455d077141922a61c7897a8a871b1c1c1854306711c76026871c914f05940958382914324f44cb4381870a26341c04847908e0a8a44ecff7094e3fe2443c1410276012a441c26905620852430c6d1070d1ebe173822c8eb300a436887ae8e7f270c27a89c48c171cfc3ac448d891a182a42fcca1047a3202428ccaf0782329a23bc47714c5213643489a1087626921f2c40f07c921261328fc8908f165c3e5438187060e0404f90dc902306bc0e08067131e1e3a407c80911b60e4446c46d181361b423f0c051070d1f5e6f789a88f97448415147b390ee0fdc437479d98d2073c64e43e59d6610641f286568f0f26bc1c788268e3f3d6c4db42b582ea0ad44bb40e981d209ea38dc83313c60e3c4dd471792223962377c9c710da10f44df4657881e3aa226bc851088a23921dec4d703ab1c5c1de83c903a90ef638b83bd1ba1182e42388e68c070d1471582a289af135c38d8dd30772377a2a2cd29194207346ac42a79a5e42b46e840cb81963f2a118c64b0ca6195c15340c98192) (ReplayFast.packedGroup 6 0x18160fc90fe8bdf19fc39245e5801e19d42fe83a681773e8405d424f849e380a2e3c009101d008600788a3004227aa2dfc0391c05166e4b988c082e705cc49643ff801e03fc0ce437582f205ec004881c823f003c0c2811e86030c8c85242eb80760952173c37b06d10b9629d8f5b13e907ae25e81ea85c707e477d42759dd6271c13a8205031a09d478a844d137e09d417282e305ce063478a84310a46101433f854b223e002400182eb0aa614bc413817912fa271433085f31df23c4437c86f30dea1bc435b875b1de2428c2ce859b0c5e1fc418042eb85ce0b9413a8523080a0fcc88f800909e60bac422883d101a434440f42eba23e271413a8523080a0bac2ce89bc85d70b9c0bc84f305ca09d429183f311a6433c4be42e98a76159c26a42e7830e21b2172c20b04eb0b94100827485cb061c4368eeb138e0b9477c897c85cb09d417389c305ca2f844df42e78dea1d6c37c86f10de6447c0048003023217cc21e8eef21460cf41c288930cc20b943fa899114320b7431783750c321adc2cd830085cb00243c3427584ea05ba171c2dd05c6240213ad11f1dd6061c00489c7120e21b44e289c305c614c4330878717c21bbc4df81190be609d4307897c84eb447c4e28661000610ac4de859d0d6e1e341648e9f123105be0048826801f0ffc3f38fad001d019e25e816f1c71003e004800f0cb619242a98fdc801f0ffc00782e500ce0b9c5708275155242b40e58105174d0b9e17282e7001e019c17482eb0a2e2d448568fc3039608f45a9860516d50bae007854b05ca00dc0d442e5801e2acc01a82eb05ca0024107854b0b7d0b9e17382e9049a3d2a2dfcaef163616f628b81a88677187c312833a81db139407645b1846e08f40448cce8b5f19bc83644c38cf23bf2245c48b098516561fc911288db12cc236458b80120244291915e84d709ac3c141518d9e1b8c0a841f58a6207d22c0c0091246447c1ca435d8076116a1a3c07b0da20d72141c283068d04ae202812a856b194415a45298cee14a214dc051053501ae2d7806a8adf060c00487fe86af189c1ab456d8bfa1af2254c56f10a10ad62b682b482bf12a40af456789c6287203ac0751075152665d90ad19a9150e182914a8a7f009c1a883c486670ccc78545298bfa423a28cc5bd0c2d13ae3cc875312c1137e15d822689a700f46ff4227844e227a266c6690cc62792262c3ed07d613ac19b44c388620dac3db44b5896a19ac3368982896b277433889868947260c24bc391130911e64788d24883b447c3eb40dd883a0372236c54d06e63914193876a8893076c34986bb1c221122193c4d10e1a384438c832709ee0fe41c9445b809a01b222cc03b00d9112625c854d1c3e0b1a01fc239007d0f0677b89ed22722382055c0ab04490efe1df88c51b7d0efe1df8db10782365a1dfcdf3077e364a223c36d0f95103633c85e887ff0bac17283b287cf3eb402043b38012083a063c00900ed02be06383b3015e01da1f1c0090d8901ce721807316550ede6fb856687570874769439f8fee1fea1c5cc97047a31fa1bfc0331e310d9e2a68d1c80d3192c321833b00d105361fa839b0866053476642df85be10ec2fb846d0c750d9674983cd1269024e77b8f5b01250d4e2918936854f008400a84c283c3142c7608040807f00fc687803319a500fe01f8d4903c2363c2698d0f039e12e46c8854d14a509d6054840c83c300fc6a481e1190a343c0e68fad215a36220f0c1e1007e35246878275039604146c14275a15a343a12ac009213100fe13a8c85007e334a0f5c88b1e9100fe0f5803f1b1d07ae6878275190a095434986b91b22386c0f58cd284eb364412a82031ad207b4687871d1b12334c7db825f9c0e3d22031c4b903b6018c34942559a1e09546c7898d1b1609d46428eff1f3213b412f42758972076c5a6425f820a3c1a12dc5a9127d09566698f01190a00fe6878d91097e096c77d8255007e360c0eb80a90d31096e6c881ed1d2a35a212ac0091a1e364425f825505ee083c6b4854b07ce38e212ac0711ad107ae0f681ea80db002403641eb9e9235a20d4c4bd035107867d38d8883931e4416d419f892e42420c7c0090fad0626264808282df3c7c3ee41298d3a18b208ecd4f221e04a205ec37f0b7e16f469b40b19d4e0ef2056c64f1035029628b81ea814700d41b38f16812f160477c4095898e11e2049cb250fc20722048c9a910460e3c4cf4077802e0074036406f8092028a035c32f07dd01a613681c2805f235c469843b109d00ae46f88d30872235a00cc91f10ba244c1f1891c801b169c5b44009841a003401580d5019e01a400c805b020a041c5938009001e01ac27984c7012602e488d87270f0a116c7eb802e80d700244a9858b0b22116c85e406980560b9c174800d01aa3d2c172820d0032041408386550a160cfc5758b6f175a248c11e8af480cb04ec12a402b8032003409d80ad076d006600680d3019e239a006c189041a00640068649001214b403484f30056016c7d380b90a16003c0358655098e446c3c28ea9005f1f5403382e905d60b9403288eb005e0fd41dc8947050a2e5a034c18900320034324852d00120834015805b00d6254c034406b820a00aa034d0bd00ce0ba417582e500ca230c1fd82a68057062472e800d840600347d6800d00320834015806900d6))) (q (q (ReplayFast.packedGroup 6 0x14e02989fe801f058c0074637841a18da057c40f015d14fe3a1853e8c7b0a4431e44b7896e2a5230bc03f115516e634d875688f71d0c3e0435387e60d4a094c673025104960728124837706ec796406582020192139c22304e50d9e3938d0884e3191c13882b0866b0d2c1c041d38e5616e40ec81d286530ca4107430f861e101c19a430786ce347a013c0090c2e11ec0b984310e861f5c29d86c70bfa19d479e83550d1e100c18380270bca1d92363c9ad087e2682345cfb31dee010230bc9a508662682089c7a1007e044c66245b98fe634da12ec5fd04b916b61088608863715dc18d45a38be2185a1e2d0411df10e2610280ee86a3368c2dc8da486830c4c703890e86773af42d6836c84ef169419d893e847711143074195822e183a089c23b197100c6325876d04ee0934328401f8f1e03042df875d113a044a005c01f057e002401c9099020a041c005840d00ee03cc8a380ff003e3a9c28087430cf2010c71780d500da012c09783890062447c8af401f820a041c005840d001200c47d3803900da012484c80f3228e03fc03b819501622682005c03900da03fc025850109fe19e42e68351095614741a083c5003e0354005435189fe19e43a1854f0b4500c6018807d801201dc01c806d0d160362018c00900ee38bc082803900da03fc0258031020e1d0c06a879306a20afc09740319f4e0da2016c0311fe2315c0168cbc80531b44014807d0d8d1a46348838685e3126c25385a505e11f0e00491288f6f447c25c46c580121a7c3624791899615940a346db8a7a14e429d88bd20fd009601286da8f0f3bec86e85528f0705fc18d47739f1a01f603e81748eab1f5c26a915e8c6f14f429d9050837b005c0de431b8cce0c6c2e24505841a06b225cc009136d112610582a286570f3418742b5856a0dda0f5c1eb10610a4e400839110e90966073829307dd07ae7ac89e080cf15bc3888864804b09f401f8504800b34640128db7097235bc66c8033000a323c6dc854d0a2e0b1c54a875506ba3652012c005191e00947d38d94804b00942a58db9000a323c66c80351a3235bc47a8067046e04c43c78258804b00146478025223636840048d191f6e1bfc38581eb040239bc7808d4d06560dc44db41eb8012083c0f68db919b207ac6b743dfa23e26da002c3df1b6e016c00243df9b7234642248cd8800b0f7c66c8db9191e34640128005010627ba1efccd91b720f7c6d38c8f005a152c0548867097e34621efc20d191e009405488090e8627bc10285510a9e3b042728ea10d3227c21c5c4c91d810d6e1c58c54828304ec0a081748047008c44d835b220a0f7c0ba4633906220cc416881b0c6e200220ac2670c650ac610a82b108291dc61268088807f08fc01f40c984e203223b5c4e106ed1d6631881c68d83101c753462786d221a2059c0b31c71174631389548437174431385830b0e086a34cc5cd0a3a168a018c035006200dc6214005815212fc55186990d82001c00247539dee0b9239ec53308d11cbe5fa8e448e5744346e147279a82073c6bf41d383a63402149c0090e86396c747804f1c5e0a4a2f3c5e70d3a1c962d488568e47189c2c8471d81de436a0b5c38702d60fba1f6d06307da05ac0aa470f8e861d621bec53b06960df41ee84d48e1b3b942054521831a1482377ce3d12091bae1628b18891f123c40046e3898e0e9c28341478e86051a34fc1ed0e5e086a001c0031f2d036e00180da8c77000c34f46278c4e188410a411f81a6047a0fec1fd0c751b6e6df8d1b047a35f2361c6c313be21cc22289c08d8724bc42089c68d77099442b45a3898e100c01344c580021e3a228cb190586093a1f0c12707c208521f5c3a70a11096601c806c830f192c15a8276827b27dc35d89bc813705fc8674001827605140048001019e034c312809d0ee63ccc10740538e86012404d825880033884228800100a60bb40c3800901aa447c1964053830e39bc4bc400187d6039c3a18185027e033c069813d00a61b4400084c5094e3aca21bc6431c250fae07383eb086e0fba03cc17900f1103605c85a308191af60738185023e00e472d46bb92fa209c73889c48d6f12fc35b46938ed21dc470d86c31e9235c463a86931a051ade25d8d208b6333842d88cba8c3b14ec30e447984d61fb21cfc7fb073e11e234dc69b039607646b0426b84d6072c0ec8cc88d3734d40e98cfe84d733040e98cb6801f003c13543d9801e0f62057c00f015d1a2e007888686cb003c1b2419f801e067a093c00f024d099e007826680cb003c032465b801e281a0ddc00f0375031600780c48caf003c4414655801e195a1f2c00f07c9194600789f28c9f003c3754357801e0d5a324c00f0e79000600780008c77003c5054143801e050a319c00f12ed18c600789e6827f003c09f451d801e1472117c00f045d18be00788b08c53003c3874625801e1b6a07dc00f01f5187e00787228c33003c3c1460b801e1a6a2b6c00f0ad911d6007847488e7003c2394423801e108a0dec00f037911a6007846881fb003c07e4195801e065220ac00f0829103e007840e8807003c20143d5801e0f521e9c00f07a50eee00783ba874f003c1d34377801e0dda0cec00f0339012e007804a8683003c1a04321801e0c82091c00f02450c56007831484c3003c1304215801e08520bac00f02e9) (ReplayFast.packedGroup 6 0x203a067c4f109ba38347078f13093604a42ba85eb080e109c3db912f0696033c2c644279c1e13c426e800907be1d0c36888cb00ca1632127c4f109ba002401e80650182182c701824f1f8a3eac7d68607093e11c434e81290d821634213834b07bd181e032803d1c06182c27884dd00123eac7d68471020e181a305c0c100ca00f436e43d380120f4a303c6e1101d13c67d684f101c213c4303829f001201947e28fab088e1e3c1ef836309360d1436944f19f5a181c615810909e1181e3038fad185617aa303cfad080e0e5c7d58fc51856126c1b18575225d0e5e20480090e860f7c33c84c301c21f9407187910a6e1f8c78984cb0f8e004c32c839689d713ac43145ed9182237c83588d88bcb260c41689dd123e1d444e545dd926e102c00245db8c5204fc23145d9839631ca2ebc0271d6917368648747188d080e64a8c870406311a112d055008a08922caccc303b633aa0f8c1f10b5202547c04451807a1142284c4c90a11078e126803d03c5162e01e80d88a0f190438944758baa0bdc429847505b1131e2a78551056111ce0048472865319e4194879a88431214243864320e507460e889f8845f43b44c941e18a3a0da204ac74304960d5c263809509c614242eb81e113fe30ac117854f00821a643e4422f898e446c04a41e189c6002c2834095845e30ac3a1824b098e18440f085d70b9a025427280830842081458c80ec899f095c38943838012094e01c9128812b0254117c0091c5e01dc26386111f4e1d0c1ab803901fe01b443083d300920e0c82a85090a1602ec27085510bca094c1b0822e8707002400583de812b00241258357098e27fc6158041012a1a444db409586ae447c27e809484a727a41c1858a8247160c34f81228497176c28582530bb6131c12584c70416176c15180e50f89100e4c2838f10350ee60bf817b10090d5e2ec835701750d264ee89871d9621da101c84318e906ee0dd84c70406176470281e0840706ec002820313560d241fd83f7134e3c344d1434983762682101c1bb192a131c7e285d70b9a321c1018c8b0772400c48586ff0a961c2c283808309c6319c1a48c888773321c00283c3077232446468fa508320ddc371420383763f14643800513420f0c1dc8c911fde32320ddcc2b06de321c2638c551f8608dc0f086110bae100c0dd41c589ca1424087c1c5040601a47508efb131a0b4416284c905ae002410782e50cea0ddc2a7810f1c2614840b940b18162030c1de4203838a133c101820503f204e40e2850b0ce609b431484c9090a0dbc3eb44cf85aa0b5c1e8c78f2121071616a82d7038a08ce102878f1df507162858673058a139416b81c5170a3adc8a585e90bfa08cc081875884670d0c01841c585aa142c11986730c46071410184ce838b24f40e283d0899f088416a850b0e3e08ce24f86731df63a84267801d058a08ca2b5c5a91d41043e1368215021e17f431844af88ae12ba290cefb07f2006c303451f8e8614cc18a40fd972a0d7c07e44d3860a3a12257c8590c51129e25384ab093e182c7d042959386447c14a447385ee083a1f1c29d09f20f8a141c657050509261248650888f019426944398c621c5a1e5c5dd1291061e0c383d0878b002428f431ba23e05ca0cfc67d033d0b7615f8712845b063c110d11f0a1506ae32185a90e19031606284728137447c04d82210459026e21b81ab13a2026c4b840df8522237a04dc989223e27943368879001220cc08c83f70b3a0b740bf831b13c6081446f890d226e026c343808d0de613cc492863b0fca206406f894e86370fdc2ce817f0c7a237a0d5c437223e002421c81ab21061ecc18d8829139e15dc3c1431b878a39f20d5c5f3063621dc437859d07b606aa18dc009063639f41e5873b130e20c437d8667226d10de20284371bcd0f2e73e87370e520e6c2bb83ca863725fc4e7817b063508b60048e6f08560fcc22385f3045a20a44b389cf10de05e415c86610232140c48d422d8be612bc08c88770b3a0f6c11644af873617cc72987330f1a08b2223c2bb12e108b610581ab13c23d8c164856a818b08b431b80c487f3263417243298e8617542c942ff824a3e620d6c80f035a0c42042c0850bd623720e8c1d103b2075c62540d98182019406c42f18ce61624248419f895e17b20c2cf9904e204920a2ce8913fe148209ecef920823bc209dc0b70815047e000898281c715d407040d387f23d9475d8594813b002410587d680cb0b3c0c280d501a6033c16180e300ca047c0b2809d0326057c30c411f823e038c10280d5030a05040728810823f038c03280cf01a603540008185001222cc107814102c603dc07282ff01ce0b5c0cf849b094e0bc475484f91f5624dc447833f1bf204f2032c0e3019e034c08f8e0d0936064c032411f828a0dbc03280e3023e03d408482c3019e034c06a81850012059404e81930c3221248ab8ecf0659038e1948009030a034c09d83d3019e00043a1844700823f1476f90db06221b440718646888f0ca40a282c3019e034c06a80010e86042403286d102e60dbc6158e0d1dbe401c24f87e5088d0ca600480010651038e07181408d8f3d3c3c4433b867609e22b8c9df13b210cc4e3411f9dee039c06780d30e8601648ac86d1023d02166f48085000915a601f857084ef139413b40c98ad20322323c53b0e1d)) (q (ReplayFast.packedGroup 6 0x14e0be911f02fa060c4e1874313b6083c0048149130a26dc02989e30ce60b5c43a81ef07e60fd44e680e7117e01ac248893109a5014e10789db029226146f586f50eb61be437886b10e9e1bdc394800902fa26dc3eb882f138619c40c18743087e1a241f983f5139a1e141a283310732014c43a8191124215f43d281370c360f3c289807f035105264ed8009105e06040be81831386096413989cd10ea0b444f18149032d083e032820e84e7270c00482d713c610fc161896d0bea20bc0c082cb04e6426c490420f93b60024417818102fa060c4e18875041e09644e6828112420b3415c89e3029225b2140c17d138621d42208009105e060446d828112963b3c16882bb0422278c7a9896c84b3062c203825884e7062c0be818313860fcc1fa89cd04b3169c12c420f93b6270c43a8441001220bc0c089850ce21f5c4db8eb505ea0fcc1fa86f9139a1bc40c889210516236a0c8c743030605f41a286b507320bc43ca89e31196428c4ea417d93862784032887502fa26140c889db07f63b2a0c8c17d0012064449082730426083a139c06510ea05f44c289a902f6278433689c304e6115c22689e313aa15dc36b427383222484032887513c2060c4e183ff13c615dc22282571b7d0646032887502fa26144d48009105e06344f089c3051a1a1c03089cd13aa1014226848682fb06444e189e100ca21d44ed83fb02fa248416689e30aee11f415c896c82fb27840be828f11b505f6032887513c2270c0be89e30322276c3d4874b0d5e0af434a896c82fb06444f089c30aee019443a89db07f605f472a905b08fa40ac2cc892112da20644a54183938609f413989db05ee26146f581830df21d3c201887507c627843bd841a87c70f8c14f892087c7100c43a827d04e6276c17b89851bd61bd43ad83e308370b5c4f1440384fa09cc4ed82f7130a37ac37c86b10e9e060c4e18131088207bc3d483f307ea27844e68009053e082430189b700c21a5409989d512da045476b8eed09e21ba2139d11f000209cc1ff89e1138624842bd827d10ea06444c282d91122018437b89d50dbe16b412143ff9dd626a2139c2d513c209f4164898511221bd43ad89c313c60b4c15f887504e625b21f1c00113b6270c47c85f5058625b21eec59518990e5e66f854d19b90d9e004883886470f74733831788361892185c6ef062d0c2633a8796860b1e7c0b942df8016038c33c879b02e5038e08385228197032c00580e281970b7c106820b0aae0c44507829120aa3e842ee820d1c5e115480480770e86041c1ff8ff5106a411c06542df841a082c2ab8311141e0a443f285dd020e03fc12c429789963d52111c20b01a90826004841c83230a5c10489e3032226a2104c9d50412000443a420993c20824417822305be0b2449042df82f217cc330850313850a5e3da89a88447045c0cbc2bb12d9053e140814e8293111433283f5061211fa017c0010cda213c0a485f1032e17f42ff8969005e183a0cbc84f11be3be478784da829316dc17681970446227c14b81490446227c002840511aa39c42bb82d511bd088e000884f02fe0634336828d0af61a1c83680611fca235437a88d70c6a10143ad84890f4a237a0cbc00102fe063433685b705da0fcc0cb85b304b209f414b8fe1113e428437b857b042a1b7c12186770422088c3e887a3022a0284130427f8bae269a139c5f509b508ee13986488447213c460823b11bd084e109822304fa3c3400480d50a160524460840321b60c2c4bd4213801238bc87d8213037e11ea111c223001203540a484971035088e3d588d8842743ec13e824d1d79036e16f809a81ab10bc10690fb04fa05244c380db040a084c4c18557060a0fe47d8908105aa03542758988842705244c387d90a4610144bf897d0002218c0c685ef1e562604250898881b705244c390fb085e08143f2881912c2083440d827d11fe0b5404689890bea19840328863021a045c06d87490f1a088c26d897904ea260a0a6c7430a763c8c1c3809f0f81052610980090e8610bc13f814913ba283c29d89ab06ce004c00e8167013e21844e78edd0646275c0a689c486cf03440048a0f01ae191a0a4c213001209fc87d842f04fa0a4446c8311119e05247d88335074607920a4c8d502921afc77b80410f1201143f24149860a22d426a834b11ae0524469430581ca206482782730ea61f9213fc1eb0522203a111c4430a321e62109c00904fe43ec13e842f04260c1414888df119e00044278ef90dea1d6c13a844509b61b542f988b511ae20648278223089a06ac210430582fe00044f288770cce0bd437c86b1135609d422283050c02275a182c0090bde2f847b0427f9dd626ac14888ce842720241488830811f20b4412808f102504360bc817f10c5014e02986bc818b03143f2900f053a08343a180e10a6e14e40629007060a26742c281610fca403c13e85110796053c032848e818b03140848396818b0fcc07085370a72130c10685110cf20a943a1810901c62654390857302c20f8c302810d034e0f2c06282130416155c13f83670bd90f8e106899d0a5e01040d78065091e1b0c23e882d121205e434b8b431d8d0f7e1e38400849f200440d8833027a20aa067c0cf00120f8c1ef40cf807a3b7c1278ecf019e3834789849b0bd6101c2ba84f109ba00241ef8093023a) (ReplayFast.packedGroup 6 0x3e820b7c1dd02dd07ce46e88a503e641c446643f5870a0eca13cc79f02c20d7c196821510aa0e9a056c35f02c215e41d3406784f215bc056806685630bec15841f983f209c2195c4f9097109fe195827e87d71bb422f85ba87c7128c0f741238b0e048a15cc0af06750ad60548cda83fb1fe468141938b320dda04cc2050a4101660838fad021203dc081804109ca064c1c082e507f202843458059127a02642d98e3308f60ad20c9c1fd020e3eb4084804109ca040c07b80650572034406b819320aa189408a83cf02e621a478a820b06ea10c409986af0dea0354434837505de25e21e7c3690ee60d8215cc1071f5a042402084e500ca1e3c3dc41fd820e3eb4084804109ca040c07b911f0ba6177c20385011dee0b940b983690a3a1dcc15c836103f90c765ca831d0c49060e0fc83b2815b05fc0c14009801202b2043c009010d04de004813680ff002403f429380120a4a127c009049d0f2e00485e48793002424743b9801217ea047c009011d0e9e004899c82471d0c091439980120ee20f5c00903d50e563a18474833f1d0c0cf429580120a520d6c00903590e36004875486bf002450740298e8600a2033c00900cd010e3a18042868f0024319421b8e86086a198c7430e7900860048020865b00242ab431d8e860d1a18ac7430a850246004809086231d0c2bf40ab8e8602aa185c00910fd03a63a180e880df002403743018012104217ec00907290bc63a1886085db002438d42df8012105a166c00906590b2e0048a1085871d0c31742c1801238ba15ec74310f50ae63a1865c85571d0c429428d8e8610b2142c7430b2d0a063a1859284ff1d0c2c2427980121c42139c74305550976004912684b3002489542538e8612b2117c743093108963a1831c842b0024724419d8e860672107c00910290836004880a83e7002440341ef8012206a0eac00910650716004880883630024415419b8012208a0cbc009105106460048830830700244014181801220020becd2103b6370a087cda90a9a36aa041c083012a043a0b5c4bd0b99057e86d809502be325c2ec8c6282bf43bc117415d84ea2682065c0e3001244a40658172824300e412a411f806e184c1e4830a81db15ac07640fd85fa1aa486440eb8cf2403c74982050e4903166e2823d1b0102be3c7815f1cb1024e14581f2810f05f4419407782fe0bcc37c86f107ee39c42b98529058221344b187751349018633a817f05da083404980d505e61bdc37c86f30dbe1d3c367807700c21f942a98efd05aa021c0578eeb065902be16a820d141e058416b848f0a221ea434389ca810f0b5429782ed01aa083407390a1141e0c4408f816105ae1a5c2478511035e06c43d4857b1ea22522030c07702fe0bb404980d505e61bdc3c0808708de024c17680d500ee13cc33a820d141e05cc188851100c226d41fd8047086644c44d985730f2d018603b820d012605fc17680d505e61bcc37b8781010e05cc18880e71f421b3c33a838d00c2194c29e8539028e047c7429153173a1e5c4a481af01d6042413c406180ee08343a1809302fe0bb406a82f30dee1e0404381730a22039c33a80950f2e3924057836f08ba018424740af89923b7c0de8224810f13cc10680871dd626844d1819b1355021e50785110336409203bc17f05da024c06a82f30dee1e0433a853b0f3601dc2ff85fd015e0ba404383530c9e03141c383a50036007416b812f04c1031604a905509e60bb40ae835f1e560b5c2058231018a3eb40ea40c5818a0e744ee859d1395021e33a879b05d2415429d82ed01aa021c1c3815d06be3cac2ee4087808a138c3454019810e0062057c09302fe0bb406a82f30dee1e0403b85ff05da02bc16a82a3040a042407840af8c9614ec31485fd0cea1e6c04a81c51dca1e6c3a180af07e63eb41b7827e815f1e6c29d816b1d1e011435a80af008101de33a879b0a760bb410683eb042a132403b81670b66187c16a82a304a6010203bc6750f36025431684310a7608542cc83eb09920e9c82a84f30e86129c17680d50b6a0ba403b812107e612bc062852901f9048617686750f3614ec04a862d086208542cc84f301aa384c49b80c5873a17244ee407781ca19d43cd820d0d160b94020807705aa0b1436340938cea1d0c062853b0f36147c317850109fe14cc09084910e9a13c40498383008103160c0911f041a0b5c33a8743091e39241888119018a13fc299818308d20c543a68321094e1a3c1e58491075a144427882850ec1060e10682d7091e1d0c29b85430862183a062c20d018a0b142fd4181a23e17f40c0817308a61a3c2c18587028e15b407041818bfa19d429d825d0f360c543a683211f3e13fc16f8491012601020bec20d02fa19e488f89ad133a1e6c04a81811dba0d2c0b8849105d1060603289c702fa447c4ec820d0cf226743cd88df10f208141fc81a7129e0a14030417d82fe0bb406a82f30df21d3c4d6817d00ca21e44f285ef13be1ea44e3417d82fe0bb406a82f30df21d3c4f289d902fa277c0c08777138d06064ec857102fb26b4794887902fa10ec4e3417d935a3ca40bf82ed01aa0bcc37c86f10dee1cb44f282750a460fcc20289d10eea0e6c180809a829315dc2ce83f71fc904de4d689ab1046268c4d083f70f5d047e2d0890880ff2244177817f106101ae0c0811f0219)))) (q (q (ReplayFast.packedGroup 6 0xa406e83a300520b9400a4029803a012401490db119d00a61028015003a00a41f980eb17ce03bc49b4029802a1e6c00a8be70cf21a0433a80d500ca158200ec0150a7600740708015003a082c011cbe712f2233c4d389ab004e011c4d0401d802a14ec1058065003a06ec161829f05b100767cf8551002a3e8482a820b049614ec02c810101ea0074011816713420ef40618423005216cc06b82a2804702c44d0401d841600545ca8fed04c201ec04f837b08f63fd41664015802a094400e401582e619fc02480150046012406ecf9f0081008e02c8205014a3bec82a8ff2803b008c02480dd1f3e007402040dd804605cc33f8049002b03744ad86db002a383c020401d812a153c1028173041619fc07988e91df614a400e82d904e21822031c54b19ae33740318cba81e700040b940dd8aa619fc0b9402380ca0c6c22480e501ba0d64252849d004606340b940dd81ba05cc0c6844f1e290376105831b0892039416c8609055e08a413484c702e619fc0c6895b00f605d2024c03900da012412a80e30609032625a8087131102f60e48e2a81671f443e940af91ba07cc1fd8eb4814b19e410280eb1d4216a404a85e8811b0194033408583da08045b381e6807700147d6809519c232ec66f84bf19aa05ac3818e3b0a921d041a184e5053633347f3811f1f86183466d8237022604fc060878f0206189417180c905621fa201ac0350ff900ce001800700760234052854b00ca33546cd8d11012a021401988f51ad502960838095045a0dbc1b48005014a0ecc03282d107fa36d41d490cc814b12e40908f5a811b00ec00180e30441021611b85bf02d900ee0018007007636646cd854d00a500ee0718065005e0e7c467805f0f3619d46da402f8072116a003c003010a041c00385b7005e0bac7d387e51e8e038c2ee402f811a0bac002803b005e029407383ef0ca61f0c25c40a58b6e24da017c2eb1de610dc1b184fd00023bcc737802e811b0bac59380051f4e022c1a880bd07d622e41b981a520420232003c08500063e9c00382eb014a043c68a8da91b3e12fc26884f70ec638ec71c8d6c814b00ec05285051f4e1f9480780e306bd02960528a391de6033c7b540a585d63d6c01d8fa7076639bc03282d1019e23741b3836306960d3c21a811d009a0f5c17f4007800a3e9c28a80a5060e347425982eb067a1a8c68984d1064e13dc38a875f043e1c2c00386fc814b00147d382eb015e02940d240af99ba11b466b40a585d608dc19e80051f4e0294046823d1f8a0dac0f18d7908da35fa052ce0506d613c4659408d9f4e370c39782eb1b490216001810700063e9c1ae85b9164e0212001cc470006321c7d68c550066000c6438c9518ea145c649854d02221b2c16387690d2608dc31f8e1b03da111c4c68e99191a3224152830309a20c942aa821706da31fa001cc95061a311c643803518ea145c0018c9702b612dc6494003988e31d46438573000622ec62a80a5016601040f683b3057608d40f48fc2800731d46438c47147e01c428b8199097a3a344258e8b04060e8437f870302f2045c70d8e3b02663d247f386ad011a14c43318f530d9e000c2ac81f509b203f2052cc87188e02942a580af012a325c63a80b303da0ecc75080dd0a1502ce7a48e770d9a386c38387691eda15f448240af8a9a324a052cc47190e315463a8035097a01c471c80b311ea1da409882371c363d24052878f03da0a9405781c081bb01940d382bb04020b2405740d181ba119c370409183b6355a040c07704a201dc88f8091021239bc029800104fa0634040821b01a1020643489790b5e1bdc36f89151356045c08c8963134a12244d685ad010103464bc886900a6066c337860e812301dc084852280ef013c78680770122082c88f82cc817f048c2f5409180ee447c0278f0d0122447c0ae8f0d000221a4166819b135624544d6805302f219a435082bb12c5024616882cc80ef013c786818d0002035c06880bf081203dc0798481036601dc18e851b094a12ac28e85530b6a0244252851b05e20d5477b823a80ef02fc204804f1e1a0004109820b12f22684111819b134626ac09b866d00ed084e16483f5012106ce05f840900b2142a0d5c22304260eca079c0bf081203cc0278f0d049a0b2487d81ab0e6903ce05f840901a2013c786800110d2268407983af1fae14a44d689ab088a06ca079cfc51342095c1df40bf9de6013c0008f0d1cde13f4017c02f08c9013e0c6803907a6041c70980bf01e600e40c68645044a0bc40278028844b038c048402f831a122488f89a112f204dc0cd89ab21f60a44017421b88623bca0a3cfc5008104d6009801b031a08ba094c1290247025409182a1052a086c1d9412385a20b5c2c4878f0c4219cc3758ecf0c3e051c14a8135024627fc1e681ff0765048e14a85cf024504d63398621052a169409a83b2828f0ca41ab831f0b0e160c11281470f6d0ca61ff832907fe160c2c381470d890ffe04a831f8eca161c18f80390c560dbc31584dd0f8624b2194c09507990a562c18587028e147c3b2428384160a52091c1230765034e33580d2837714ec194417f85060922018c641006101ae0bf806a82b7092c0dd400f82b6003a1fcc20b20750fde218848a876f03041db435b84e614fa018c64d0061091e123841483d307a41ad41dd881a) (q (ReplayFast.packedGroup 6 0x8e3f78681040e061200cc20b002e00bc10280650046005c07780190016005449b887c804708cc00b4019802e002c00c800581aa001200cc01500160e2447740178016005400b8019008200ec86d87e504161e2419f8023000a23bc2238e8e8047005c00c8041061a00ec105800b0fca1e2419f803321b6005402f853b0eca40e41f980450862008a022c01500be003c30e806505be123415a403b802e0064020803b00161324105858f067d00ee020803b00820c34019854b21ea1d0404a86b702ae285a01dc30d0066002c28484e1008a00540e28047015200ea023c3f31e8e23ba00cc015003200e40d64043841600d600580d4804f016c019830d06de003a00cc0190416002c2af8017020e001200eceb500ad006602d8017003a00cc1868019004e14ec1c14027801e0dbc1b4800b1f420fcc063900906a606d47fa401d8416002c2af40198b72016c2a58033006a16f40fe4017841600740058fa10892003c01382c500321e9c00b854f0c523b7c1b740198cea0074125800f0f2e002c224801500ca415413e865309c216cc1348eb7050a142400c84af0962193c1a987bb12b208c4082878f09520e946ad8168804f002c2248015096a0074032806701ca092c82a84f304fa003c2a582d900860324013877906d20dbc1b8853b067a0d2c218824f008e16642d98269050a11ac00c82dd096204540b28387089600b402483130e021c641c9805700fe1bdc37c87810de223b477789d680af1eb44bf80d3130d01262a287ad0af2183c43b40478016112400e806501ca0b643bc83768087002c22480e5003a019416c87790ed61422013c00b08920054072801d00ca0b643bc806709e609f4196835f015a19b417986f70f02064c2e1401d80ca0074005844901ca1f9413d8297004d007600e800b089209f4105801500ce03943f2827b0422010c41b8525133608142a5808b1c7204243b4855d1c36243c15280f106a5010e00a800b096a237444f81c511823f8403086f7036e0322013c00b001e41841b7402391b20e74460401d802a003c16082050016112403280c701f21f9413d801d00de14ec3b2809f08b236d200ec20b0216003c123826707b2159416c8309025d002e105800b01c20074005829f0579007600e801500be0cb40b0828b0a7a193400586790046009c02182a500ca1c4c02382c1018e1fbc0d3806f211203ec8034047802a017c2a580470a4a266c41b85171d323a5c70d876911123e8c62f4047802a017c29e864d035e1aec0e880030152023a021c02700ca0b62013c653001626c4091810916d1008e0b1801d0a6e003c0ac83cf0a721934278836b062a10a421289428017153c00a801d00460cb4005829f003a00541968023001601941ca400b812a005402f800b0a0219e42a580a5008607742f4815f21ea143c2d484bb0a4e1dbc352802702c20a2c2d880031cf2285a013c0150cf202542f481dd0a0213fc00782d5074e0b4c4cc835b067a085409e83c88047008c2f1800b0fb60102011c5010cf2008c1028fdb0f0d008e27f850108d209cc2e982810bc60cc401186e7040a03b2011c5d30cf20784007401d8cf214ec3cd84ff0a02007419082730046011c013801d004619e43cd84ff0a0214ec190827305860aac33c8edf00260d140a14027803a14ec01340238a760074011802782e20e1a011c53b0cf2003c3cd8369069a094c207801d09fe1404190827306de175418c8345002a0e9402b85da803b007433c800f0f360254280877d00860d34174401d8cf201643cd40158cfe00543cd80590a45005633f800f1dca10c42f7911f00463e842918405075a01740718eeb017609d41058f29044600a400a801d009215dc4c3802713ad012665580a919c9011e0de8ede805327944c4866d010d008e007867f0aa614bc81c911f00ee3ca4775820b04ea17bc29184051dca0f5421880d5002a0074011802713ae27243d789d8804f026c2e5873b0df601fa011c9871312218c4c0897f0cc2036a00ec01d13020e6c4bf401d802a043400e89d7139205244ec401d81360e6c2fb89cf0db2274200ac1ef030207540d88639032d003e0118e05009208144678029001e14940238072801f00741058979004e0fcc014827d002a06bc034800f131a0fbc0cd8903186e14d44cf8be711420a743f54073805a233c10580150a9601cc62b8c5918c214540d44073805a25e401483b5003a09f400a854b00f6327464c8c49193e073c0398e4306ea1da470e82ef1ff61bcc3678c77173a054a03dcfb70e0638ec03d81cf0e121a9c37f8e1d1c3625e4014801d04fa005405883dd194a3ea41ba82ef0de61b3c63e8739173a13ea058c0150a9616f47218c7880f700a400a854b196a390c651407787e6148a011c02707e6148c105802707e600a4803802302e5009e040801d041625e413e89a7004e0e72014c0810051011e054819a805315442a7801d002a0164014804709fe17541c6856707ca0fb2023c02900b215442a7801d002a011c105838d0ace0f943014047841625e4023819b096a0182023c8ad00533e7c00a817302aa05941c684e30bf200a402c801d0aa2153c12589a1077a103c7598ed5051a092428082db04a21122014c0590aa2153c00e824b002a0ba41e286550779007600a801d070201dc0b9401d8092051a00ac049003a) (ReplayFast.packedGroup 6 0x2dc094827704b6071a05bc0b704020b6205bc78f0f7a19f400b4025821201b40458409015e019415d82c50d860094157862503ee005a012c04712ea0092057c0650f1e048c10e81c71d9e2c64157829b0c49022e084806d00ca1e3c04580af0b220b8420581c7058a02da045c05300da041c0848065008e0fcc026808b01360b1420580b721f6015c0b7857b0691022e036804d020e04244fb842f00ad0136032878f040201340e040898536177c3c7909105c6061a036c06d0116007401d81a70111022e08480f701160316083810921b60aec05cc1c500a60fcc1c888d901361024786825c81170cec7a5406d820e0424023808b018a436c00b83b50172032403680b481930b4403283f30ae602bc15d8932817307140298047017207a2062c08b0212041c032804701870fcc00b801d05a20aec2048283002a15f40af89328117022c00e8409017727b401140b9872202bc46c408b8212041c86d89ed008501e6173907880db42b467a8fd080af000c6ce8d2102fa42b2027c0650206196a026c0e50532080415d82b880970b24023404992221782013c2bf008d0026045911f12f207bc4be809b002a014c331800110c600244c089870aee009c054807880132f840044027a23e261c013801d118200e4082804f020e01b412a804d0172420c3d84027803a012462f805301020004013809b03de0054035804b10c63f0c3598be11301012e45481ee804f009c77980bb003a012c024897900ae002205dc18d004e4472025c027031a44740c680271182007405d845905d60d74025812b210604143d840bb820a0074460802f073d009e0838026811f39dc6ba4027804e026c00a897d088a00044314027804e1024024402792f22304013800900c6015e64e8363011d009e64d8cb1004e015c4dc80028173101407383ef1f223fd42d5844d1d6502d60b686170ac502c601f80c4815f026c2048590815b126c25284e509d213b40cf85d081570b54023c04700a5029e74980950a55016603a8db4808f016410780470cd216dc04d80ad227a245400a891b17c2167448e80ab122639bc34183f310ba24644fb8e7d07b61cdc30a8781014d02b62db913d122a2f8448e80ab0856244a055c09b002a000442e843d13ee1e0a053c54d0b8102962048e6e813f27b402f409b9dd6020204bccef104207f2047c385002d005604789df223e025c4c4801501be279200ac0971312023c4ef800110f2075402987450df21ac400a89ad04ea2f8428689d8813307b400b409780a6237c164809704fa0a64150894f13ca13342cf84f513ee170c100877f02a2243204bc08f13be0b2449288df138e025c88f89e4812f014c2db828f09ea451400e85911b85023e04781d480d3014c03484f5001d020e0418872811f0e440294005800a060a045c00507c5021e002832a801300140044083800a0a4a03dc0050105014e002805280ef00141044075800a033a039c0050f6d01be002839880d300140f54063800a0882030c0050459017e002847280bb001446d4021800a008202cc0050b01015e002818880ab00144794051800a1cfa024c0050b35011e00282fc808b00140c74043800a0b2a020c005124d00ee00280b8806b00144984029800a0962013c0050271008e00284b8803b0014285401b800a1a1200cc0051411005e00283b2802b00141764013a1921c0c71d87090d4e1bfc70d84bb147e245c4878a811fce029c7a9400f800a171a005c29f0bd500161058205000a005c009801900160054007840b07e216cc1c5852106ed001600b801b0032002c002401b8032002c00a83f3040a02d200bc0130a9e025400c82051d42005c7d380390195005e009801907cd004e009805b0032082c01a8033061a081400c801300ca0b0401180170016005400785dd0fca0b541b48db50dd2118c20f806f01f63a3a009c2050046007400c800b002a082c01390db115e24f40e181c10936129427680130036015402885db21f6177438e83170155009e00e80230862005400590bd11ba005c00c820b05a60afc16a8027051211dc24a82870f9e17d42bb814a804f42f400186ab060202bc05488168047010c00c80270006005c105800b002a019481c82d5004642f4022402380061b0c03a401d8032005c00a800f008600741f8806500460e8c013814d05aa017c36186e08047006400a800b008617747198211002e007403285b3209e0fc4007820b07460ab40f2845308320df41d3832d0792025c1dc401d808600640058015001e17747198fb10b660ccc7478335019900661288017802e002c0078019089209b400e838b01320dda00ec2050032082c00a8065002e002c224826504fa263481c801d0cea0b64389860902ca163413c401da07200641058017131a0194005844904ca09f400a87870f36154c0288537003a0b64389860902b210a41fb8278803b0054005835f04160cb43368017035e018404740198416006402c8023040a005c4c6801c8047081400b8023115e3a843b24023803208141628017131a002c00a813a803b007400c83f300ca002c00a842f0006018c05483470389007600c83f3002e002c00a800f05820194063804d06ba008c033803b0cea0b641028f99131a0bfc115902301f60da41b7806f069610c4217802903ca00741e5403b802e031c3f782050309))) (q (q (ReplayFast.packedGroup 6 0x1840af89ef047a08fc1e38012803f001c41b801f1336156c29240118036001c42f81db012d0036008800d05a60b2415f82d5004600a400d802a8007001c0e88057000500a600b81ed046e001c00e81ab000700a400140238036008c015cecf0089008e02e8009035601fc0e2884f116a1be403583910d622364763804317c200aa008c00700223fc4023800d0036014c01181a30032017c2db802f012a00fc0588113016a15a40b586ff0e121c143818e1b0d4e1cc471d808715020dfc4878fe702f20e4408b85f50cc60f7c82b8400810f006c01f8d73047a359a017c03b0346001c7f8804903a200841898009002e1bfc14581ed1c3600ba02fc047007600640d180071fe2007402490db03a20c4c37f8e1b00be080403bc0071d12062c03b405f803a005c21781ed005f02746e040238022011c006801b000e42b405a809500320194744802302463a4c01784ce804700340238011215a006c05a8a1306dd00460068047004600ec03a80108077001c0ec81db0005008e7d68c2b0111004601a81c500a63eb4003842f010d0036006801d00763eb402f801100be003405b801c80230f044fe8344801b094402f80a900460f04050807505ee002413e805320361bd43ad86f90de2006c1b7836908620cf4032800d002a014c33782d90c12093c1c880af223a00440ac85730b461c4a057c8731de2274a050c05f00460f0405482f700360a8c0598e2b05b616cc0508547088e0194004827d00a6406c37a875b0df21ac41b78369066a10c4314833d002a093c035826113ee04542e2813310e10036091800c80470bdc004827d015e014c80d86f90de2017c00d806500460b64304801500a60da47ad833d049e0e3c4358ef11365008e02f809b004502be05480af00bd02de88f8022815f0bdc00d8065004602b604d82d9007a063415b852c8123006c003888103b60242054c2510031027e232809b08c102767a48d70812f006c6c3823d1bad024600d88c6811f35ac7a48d9a8117006c85680b48113006c01f895080fb026c283848480f3190c32282a701d1006e00d824d0b1501de728861880af001c0ec81d718f639dc65a4029800e07440ed8dc11cee35c2011cf5b0045007e00f81cd0121007e003879c8037093400d82f7002e007c83d82a304c207ec0bf867b0061007e032824d003609f417b801704ca27b414e800900de011c10886f70dbe090c0238053005215ec7af81908037093400d82bb0402013c7a5401b849a002400d8df70ee23d2c1628019008e001c0ee85eb012627dc02b401b802e0024003824d00320304108807703ee07e4137865f0282007c0a2817705ea1bdc36f801b009a001c00c81450012011c2f5857304860a2c007401b8012011c049801b0bba0b141bc4077802e27b403b8095003a1efc3464077800e436c0214013800e000c7f8807700c21d0487a8013142d01de00380030826046c6a54061800e221473489fa80b7312464f8f4918ed01260038048806b0b4410082bb009e089a003c00700f900be052800e800f00bc082805b000e01d416481aa8067041401a402f8592041401a8105046e00bc02d8033001704140058016806706ac4af8032805f01dc082802f006b031c1608039020e03fc01a819c805f031c017806100021f32030c23700b6041403c8fc3006500be0308017005e02ea03cc07700c2005c004828b03b23f0c03c400b8072041c241802f04aa002c2a0827e80f307b403c4061809608dc03e40358582018404a801d006a0d843df87c280f337540478ce280ef01dc025807700b60d747d6830d05ee00cc0ec81cb047e08e40e984511a8901de7d6830d00b600241ae801703da01dc082803280ef09f4145826b0d3639dc03c406f85de406c0374059840201b2010c2cf00420b24100808900ee01e403880a500ea0ed41cf8059014502260278f9880430b2415d82d10cfa080417c90db0bce10e404480210116086405681c28117173c1d590e68113436c052833501a101661688131013a01640114087800602a41cb407785ee11e2036c01705ee01b4039807680f307f404b81d9039634f203bc047002e0b4403288990576241c47d890d10b6053c47e40738592005a036c0170592013e00c8e51024a01942df404d803a447c0328fad00e601dc02682d11b69013600e807700e627fc0268ecf034e3eb404a836f0f7e0da415483e9070d013600e8045a23e00c60438016804b027c0114019804a0064204804f098a120404d84050102007477b8339024e11340628e828033011400c80650f1e0134012807909ce13bc271803105ce0c3a018c40b065e008a00cc065009e10c402683f30c4a0454018846703720b44033862712f204cc2eb86af00321bd4762403182060194312878f01ee01340128031066e12941e74031809a009485b804f004a0c8c312806502060eec3c782b30062118c09682fb07c1013e027804d06de0112027c04d06de0202026c04d004a3eac24d8fc506d60c64027404d821200942c58fc506c617e401e8f131f5a041c02381e90226436c1854031858a114c2494025820e04240128fab1f5a162c03a804f093600c486d8ebd01720b4426f403182ca03dc08480650ece013471980310e26026c2054025820603dc084806500da0094272808900390096036810900ca1e3c04580af004a) (ReplayFast.packedGroup 5 0x240298005014e019474489ff011a3b1437b86df0022048c05f87bf00f600a2008c009001e00b414580188007000c003c0c7001600e40328e1880070074029800500160044003800280230014005800d1d12394401a8059031600aa005c01100ea012c00980330015004e00980110096007c00280150022012c0128ecf0061005604c8095031a10240f8822f0f7e04d4848803680270044025801f00ca001404c8009002602ac013801707e60102009c18d081219ec11783cd026a0d9401b401180ca0074002804b004e02ac00880090076005403780230036004c37c805500a215dc30986b102f63b1c4b7404180ce014c36180831d8a3ad437c896b0d623b1a002c041000a007414e83f9006101060318004805700ac86d4017802e00442f540198422006201fc1ed0185002e0058046807b08dc0f6804e806b08dc01a403b8356011a001c003060d00de153806c805f08dc1db402d846e1c4a015c1ed0c3100a60ff806c804b093402340238006347200fc0d7008d006e0018d1e8033000c120401380063482008c257008d001e0498008800b041417b8065000a0a740224005802e08dc00c8007076a00b4008800304fa08dc00482a300de1bdc36486df048a27dc1628013126e42f42d980bd035e00140ef862906de0102009c00300d234b2008c00301360b642c889f7054a34e46948d0706823312003c101002e08dc01e865b1f56036424d829b004a00640564003800608dc008801b000e3eb404a8019016202d426080370116044c0438013219201c428b80a30dfe1e2c0988e1b0c1a0214011400d846e0062003c02b0022001c0e8800d000600ec0448e05009208dc00c90db004607b41008009051637040148d708007011c00682d5057e0b4c164800900060174337820d134221a445b84d70329000e00380031f5a02547f884c11c621ae470d804700e607b47e18011000e016c0eb808f19a9000e008804700e607b4001802a8023004400bc251008d004600882f7002e08dc006801b00ca007476783d1010200344f681728023004401f82f7002e07b4004802b04fa019403786f70dca010c11b82f7002e07b40d081a3054600bc00f404380363b3c0d081a304fa003400f81af127a1e144d182631281004617b823704fa0024032806f0df21ac400c803f001a00ac0088091002e07b40d081a310d2007c0bd81f704c2045409983c3134100fe11b8019005600347028091088e0bdc00b801b00ea180c151803f00ca00f400c809b05b2182404f809b05b2121403e8079037e0c4201fc0750fd500be002826d0e4500ae00688ce8053097c0b5402380ee005a009c1a3000e)) (q (ReplayFast.packedGroup 1 0x1c004809b0cf6102400081f1014a029c744802f00590026003800300160014004806500b2003c01e8021076200fc02640098006002c003800d0132) (ReplayFast.packedGroup 0 0x2800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25555 : (runProg 6 (evenMask 217) (s25555,get4 s25555 0) p25555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h74 h76 h82 h84 h86 h88 h94 h100 h104 h106 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4758 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5806 u38 38),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6656,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z268 u22 22),(R Z5161 u38 38),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1396,Z5966,Z1396,Z1396⟩,⟨Z2492,Z6808,Z2492,Z2492⟩,(R u127 Z3299 127)⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z5457 u106 106),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6200 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,(R Z7187 u82 82),Z2684,Z2684⟩,Z3633⟩,⟨⟨(R u15 Z767 15),(R (R Z5712 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2024 u104 104),Z6436,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2989,(R Z7576 u118 118),Z2989,Z2989⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4855,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1259,Z5824,Z1259,Z1259⟩,⟨Z2331,(R Z6684 u118 118),Z2331,Z2331⟩,(R u94 Z3210 94)⟩,⟨⟨(R u79 Z346 79),(R (R Z5226 u38 38) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1439 76),Z6016,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2528 113),Z6847,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3372⟩,⟨⟨(R u79 Z646 79),(R (R Z5548 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1763 u106 106),(R Z6231 u82 82),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2755,(R Z7237 u82 82),Z2755,Z2755⟩,Z3696⟩,⟨⟨Z878,(R (R (R (R Z5754 u36 36) u38 38) u100 100) u106 106),Z878,Z878⟩,⟨Z2099,Z6482,Z2099,Z2099⟩,⟨(R u63 Z3037 63),Z7655,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4885 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1309 u10 10) u30 30),(R Z5847 u106 106),(R (R Z1309 u10 10) u30 30),(R (R Z1309 u10 10) u30 30)⟩,⟨Z2361,(R Z6712 u118 118),Z2361,Z2361⟩,(R u127 Z3248 127)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u94 Z1533 94),(R Z6056 u70 70),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2549 49),(R (R Z6914 u70 70) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3495⟩,⟨⟨(R u94 (R u74 Z709 74) 94),(R (R (R Z5608 u36 36) u38 38) u100 100),(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,⟨Z1886,Z6280,Z1886,Z1886⟩,⟨(R u127 Z2847 127),Z7320,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3746⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5770 u36 36) u100 100) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2144,Z6555,Z2144,Z2144⟩,⟨Z3092,(R Z7685 u118 118),Z3092,Z3092⟩,Z4410⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5125,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1364,Z5870,Z1364,Z1364⟩,⟨(R Z2396 u106 106),(R (R Z6762 u82 82) u118 118),(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5281 u38 38) u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6094 u70 70) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6981 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3569⟩,⟨⟨(R u79 Z746 79),(R (R Z5653 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,(R Z6330 u85 85),Z1923,Z1923⟩,⟨(R u113 Z2943 113),(R Z7395 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3794⟩,⟨⟨(R Z995 u24 24),(R (R Z5786 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2223,Z6592,Z2223,Z2223⟩,⟨Z3115,Z7845,Z3115,Z3115⟩,(R (R Z4558 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5811 u38 38),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u76 Z2287 76),Z6664,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5174 u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1403,Z5982,Z1403,Z1403⟩,⟨Z2503,Z6820,Z2503,Z2503⟩,Z3318⟩,⟨⟨(R u76 (R u74 Z607 74) 76),(R (R Z5469 u36 36) u100 100),(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6212 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7215 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3641⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5716 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2029,(R Z6444 u118 118),Z2029,Z2029⟩,⟨Z3004,Z7596,Z3004,Z3004⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4862 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1273,Z5829,Z1273,Z1273⟩,⟨Z2343,Z6691,Z2343,Z2343⟩,(R u94 Z3219 94)⟩,⟨⟨(R u40 Z366 40),(R (R Z5238 u38 38) u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1465,(R Z6022 u118 118),Z1465,Z1465⟩,⟨(R u113 Z2533 113),Z6870,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3405⟩,⟨⟨(R u79 Z658 79),(R Z5558 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1787 u36 36),Z6244,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7256 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3710⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5758 u36 36) u38 38) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2121,(R Z6487 u118 118),Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z7664,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4897,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u74 Z1317 74),(R Z5852 u106 106),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R Z2370 u38 38),(R Z6721 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z449 65),(R Z5264 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z6067 u70 70),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2570 113),(R Z6929 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3510⟩,⟨⟨(R u15 Z727 15),(R (R Z5613 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1896 u38 38),(R Z6287 u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,Z7331,Z2855,Z2855⟩,Z3758⟩,⟨⟨Z969,(R (R Z5774 u36 36) u100 100),Z969,Z969⟩,⟨Z2153,(R Z6562 u118 118),Z2153,Z2153⟩,⟨Z3096,Z7755,Z3096,Z3096⟩,(R (R Z4430 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z5148 u36 36) u38 38) u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1371,Z5931,Z1371,Z1371⟩,⟨Z2401,Z6769,Z2401,Z2401⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z5296 u84 84) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6100 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R Z7030 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩,⟨⟨(R u79 Z750 79),(R (R Z5667 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z6344 u85 85) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R Z7422 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3810⟩,⟨⟨(R Z1046 u22 22),(R Z5792 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2236,Z6600,Z2236,Z2236⟩,⟨Z3120,(R Z7852 u118 118),Z3120,Z3120⟩,(R (R Z4593 u38 38) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4783 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,(R Z5816 u38 38),Z1235,Z1235⟩,⟨Z2318,Z6672,Z2318,Z2318⟩,Z3188⟩,⟨⟨(R u79 Z328 79),Z5186,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1412,Z5996,Z1412,Z1412⟩,⟨(R u49 Z2514 49),Z6825,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨(R u76 Z611 76),Z5510,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6219 u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2701 49),(R Z7228 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3651⟩,⟨⟨(R u79 Z794 79),(R Z5735 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 Z2050 40),Z6456,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3014 u106 106),(R Z7632 u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4866 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1285,Z5834,Z1285,Z1285⟩,⟨Z2348,Z6699,Z2348,Z2348⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5246 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 Z1480 94),Z6028,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2541,Z6878,Z2541,Z2541⟩,Z3456⟩,⟨⟨Z671,Z5577,Z671,Z671⟩,⟨Z1809,Z6256,Z1809,Z1809⟩,⟨(R u63 Z2815 63),(R Z7287 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3729⟩,⟨⟨Z922,(R (R Z5762 u36 36) u100 100),Z922,Z922⟩,⟨(R Z2133 u106 106),Z6535,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3062 127),Z7674,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4199 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5064 u38 38) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 (R u74 Z1326 74) 94),Z5856,(R u94 (R u74 Z1326 74) 94),(R u94 (R u74 Z1326 74) 94)⟩,⟨Z2378,(R (R Z6749 u82 82) u85 85),Z2378,Z2378⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z6080 u70 70),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2597 49),(R Z6966 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3538⟩,⟨⟨(R u15 Z735 15),(R Z5619 u38 38),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1905,(R Z6298 u85 85),Z1905,Z1905⟩,⟨(R u88 Z2903 88),Z7340,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3763⟩,⟨⟨Z978,(R (R Z5778 u36 36) u100 100),Z978,Z978⟩,⟨Z2191,Z6567,Z2191,Z2191⟩,⟨Z3101,Z7762,Z3101,Z3101⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5152 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1382,Z5943,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6777 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z557 79),(R Z5303 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z6176 u82 82) u85 85),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2645,(R Z7176 u82 82),Z2645,Z2645⟩,Z3613⟩,⟨⟨(R u79 Z754 79),(R (R Z5671 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,Z6404,Z1977,Z1977⟩,⟨Z2961,(R Z7431 u85 85),Z2961,Z2961⟩,Z3817⟩,⟨⟨Z1142,(R (R Z5797 u38 38) u106 106),Z1142,Z1142⟩,⟨Z2241,Z6616,Z2241,Z2241⟩,Z3124,(R Z4649 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4839 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1247,(R Z5820 u106 106),Z1247,Z1247⟩,⟨Z2327,Z6679,Z2327,Z2327⟩,(R Z3201 u30 30)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1426 76),Z6008,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2524 49),Z6840,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5544 u36 36) u100 100) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1757,(R Z6224 u82 82),Z1757,Z1757⟩,⟨(R u49 Z2719 49),(R Z7233 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3690⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5743,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,⟨Z3018,Z7649,Z3018,Z3018⟩,Z3880⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4874 u38 38),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1290,(R Z5843 u106 106),Z1290,Z1290⟩,⟨Z2354,Z6706,Z2354,Z2354⟩,(R u63 Z3241 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z5251 u84 84) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1527 94),(R Z6038 u70 70),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2545 49),(R (R Z6904 u70 70) u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3488⟩,⟨⟨(R (R Z697 u10 10) u30 30),(R Z5601 u106 106),(R (R Z697 u10 10) u30 30),(R (R Z697 u10 10) u30 30)⟩,⟨(R Z1815 u100 100),Z6272,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2837 127),(R (R Z7292 u82 82) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3739⟩,⟨⟨Z935,(R (R Z5766 u36 36) u100 100),Z935,Z935⟩,⟨Z2138,Z6547,Z2138,Z2138⟩,⟨Z3085,(R Z7680 u118 118),Z3085,Z3085⟩,Z4371⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5071 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,Z5864,Z1341,Z1341⟩,⟨Z2389,(R Z6756 u82 82),Z2389,Z2389⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R (R (R Z5273 u36 36) u84 84) u100 100),(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨(R u94 Z1549 94),(R Z6087 u70 70),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2609 49),(R Z6977 u70 70),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3553⟩,⟨⟨(R u79 Z742 79),(R Z5637 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1918,(R Z6311 u85 85),Z1918,Z1918⟩,⟨(R u49 Z2921 49),Z7361,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3774⟩,⟨⟨Z985,(R (R Z5782 u36 36) u100 100),Z985,Z985⟩,⟨Z2211,Z6584,Z2211,Z2211⟩,⟨Z3111,(R Z7768 u118 118),Z3111,Z3111⟩,Z4546⟩⟩,⟨⟨⟨Z218,(R (R Z5156 u36 36) u100 100),Z218,Z218⟩,⟨Z1392,(R Z5956 u70 70),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6785 u85 85),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u76 Z599 76),Z5418,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z6194 u82 82),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R Z2670 u36 36),(R Z7183 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3618⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5708 u36 36) u38 38) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2015,Z6420,Z2015,Z2015⟩,⟨Z2978,Z7569,Z2978,Z2978⟩,Z3848⟩,⟨⟨(R u88 Z1162 88),(R (R Z5801 u38 38) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2248,Z6627,Z2248,Z2248⟩,(R u127 Z3151 127),Z4694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5807 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2274,Z6659,Z2274,Z2274⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5164 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1398,Z5968,Z1398,Z1398⟩,⟨Z2493,Z6813,Z2493,Z2493⟩,(R u127 Z3300 127)⟩,⟨⟨(R u76 (R u74 Z604 74) 76),(R (R (R Z5464 u36 36) u38 38) u100 100),(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6203 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2694 u100 100),(R (R Z7190 u82 82) u85 85),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3635⟩,⟨⟨(R u15 Z768 15),(R (R Z5713 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2025 u104 104),Z6439,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2992,Z7577,Z2992,Z2992⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4859 u36 36) u38 38) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1262,Z5826,Z1262,Z1262⟩,⟨Z2338,Z6686,Z2338,Z2338⟩,(R u94 Z3213 94)⟩,⟨⟨Z349,(R Z5235 u84 84),Z349,Z349⟩,⟨(R Z1442 u84 84),Z6018,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2529 113),Z6860,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3375⟩,⟨⟨(R u79 Z648 79),(R (R Z5549 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,(R Z6232 u82 82),Z1765,Z1765⟩,⟨(R Z2774 u38 38),(R Z7252 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3697⟩,⟨⟨Z879,(R (R (R Z5755 u36 36) u38 38) u100 100),Z879,Z879⟩,⟨Z2104,Z6483,Z2104,Z2104⟩,⟨(R u127 Z3045 127),Z7657,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3967⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4886 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1311 u10 10) u30 30),(R Z5848 u106 106),(R (R Z1311 u10 10) u30 30),(R (R Z1311 u10 10) u30 30)⟩,⟨Z2364,(R (R Z6714 u70 70) u82 82),Z2364,Z2364⟩,(R u127 Z3249 127)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z5259 u38 38) u84 84),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z6062 u70 70),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2550 49),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3496⟩,⟨⟨(R u94 Z713 94),(R (R Z5609 u36 36) u100 100),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1892 u38 38),Z6282,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),Z7328,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3747⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2147,Z6556,Z2147,Z2147⟩,⟨Z3093,Z7686,Z3093,Z3093⟩,Z4418⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5138 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1366,Z5871,Z1366,Z1366⟩,⟨(R Z2397 u106 106),(R Z6763 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5283 u38 38) u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6095 u70 70) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6998 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3572⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5663 u36 36) u38 38) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1955,(R Z6336 u85 85),Z1955,Z1955⟩,⟨(R u113 Z2946 113),Z7396,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3795⟩,⟨⟨Z1037,(R (R Z5787 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2224,(R Z6595 u118 118),Z2224,Z2224⟩,⟨Z3117,(R Z7846 u118 118),Z3117,Z3117⟩,(R (R Z4574 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4775 u38 38) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5812 u38 38),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6667 u118 118),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3175⟩,⟨⟨Z300,(R Z5177 u106 106),Z300,Z300⟩,⟨Z1405,Z5984,Z1405,Z1405⟩,⟨(R Z2504 u104 104),Z6821,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3320⟩,⟨⟨(R u76 Z608 76),(R (R Z5471 u36 36) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6214 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z7217 u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3642⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5719 u38 38),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u40 Z2038 40),Z6448,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3006,Z7604,Z3006,Z3006⟩,Z3868⟩⟩,⟨⟨⟨Z35,(R (R Z4863 u36 36) u100 100),Z35,Z35⟩,⟨Z1274,Z5830,Z1274,Z1274⟩,⟨Z2344,Z6692,Z2344,Z2344⟩,(R u94 Z3222 94)⟩,⟨⟨(R u40 Z368 40),(R (R Z5240 u84 84) u106 106),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R Z1470 u30 30),(R Z6023 u118 118),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2534 113),Z6873,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3408⟩,⟨⟨(R u79 Z659 79),Z5562,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1788 u36 36),Z6246,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7269 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3718⟩,⟨⟨Z888,(R (R (R Z5759 u36 36) u38 38) u100 100),Z888,Z888⟩,⟨Z2122,(R Z6488 u118 118),Z2122,Z2122⟩,⟨(R u127 Z3056 127),(R Z7665 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5060 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1318,Z5853,Z1318,Z1318⟩,⟨(R Z2372 u38 38),(R Z6728 u70 70),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z450 65),(R Z5266 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1538 94),(R Z6068 u70 70),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2575 113),(R Z6931 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3517⟩,⟨⟨(R u15 Z730 15),(R (R Z5614 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1899,(R Z6288 u118 118),Z1899,Z1899⟩,⟨Z2859,Z7333,Z2859,Z2859⟩,Z3759⟩,⟨⟨Z972,(R (R Z5775 u36 36) u100 100),Z972,Z972⟩,⟨(R Z2159 u10 10),(R Z6563 u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3097,Z7758,Z3097,Z3097⟩,Z4458⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5149 u36 36) u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1375,Z5935,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6774,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5297 u84 84) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z7034 u70 70) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩,⟨⟨(R u79 Z751 79),(R (R Z5668 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6346 u85 85),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2955 113),(R Z7424 u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3811⟩,⟨⟨(R Z1048 u22 22),(R Z5794 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2237,Z6608,Z2237,Z2237⟩,Z3121,(R Z4606 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4803 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1236,(R Z5817 u106 106),Z1236,Z1236⟩,⟨Z2319,Z6675,Z2319,Z2319⟩,Z3194⟩,⟨⟨(R u79 Z331 79),Z5188,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1415 u12 12),Z5999,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u49 Z2515 49),Z6826,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3326⟩,⟨⟨(R u76 Z616 76),(R (R Z5532 u36 36) u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6220 u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2705 49),(R Z7229 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3661⟩,⟨⟨Z811,(R Z5736 u106 106),Z811,Z811⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z6460,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R Z3015 u106 106),Z7646,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4867 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1286,(R Z5838 u106 106),Z1286,Z1286⟩,⟨Z2349,Z6700,Z2349,Z2349⟩,(R u63 Z3235 63)⟩,⟨⟨Z406,(R Z5247 u84 84),Z406,Z406⟩,⟨(R u94 Z1483 94),(R (R Z6034 u70 70) u82 82),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2542 49),Z6880,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3458⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z5583,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R Z1812 u100 100),Z6260,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2824 63),(R Z7289 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3733⟩,⟨⟨Z923,(R (R Z5763 u36 36) u100 100),Z923,Z923⟩,⟨(R Z2134 u106 106),Z6536,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3063 127),Z7677,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4214 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5066 u84 84) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1327 94),Z5857,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2382,(R Z6751 u82 82),Z2382,Z2382⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z6082 u70 70),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2598 49),(R Z6970 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3539⟩,⟨⟨(R u15 Z737 15),(R Z5623 u38 38),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1906,(R Z6302 u85 85),Z1906,Z1906⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7341 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3764⟩,⟨⟨Z979,(R (R Z5779 u36 36) u100 100),Z979,Z979⟩,⟨Z2197,Z6568,Z2197,Z2197⟩,⟨Z3105,Z7765,Z3105,Z3105⟩,Z4498⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5153 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1388,(R Z5947 u118 118),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6778,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z5308 u84 84),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R Z1629 u30 30),(R Z6184 u82 82),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2647,(R Z7178 u82 82),Z2647,Z2647⟩,Z3614⟩,⟨⟨(R u79 Z755 79),(R Z5689 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1978 40),Z6410,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2965,(R Z7433 u85 85),Z2965,Z2965⟩,Z3823⟩,⟨⟨(R Z1153 u24 24),(R (R Z5798 u38 38) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2242,Z6619,Z2242,Z2242⟩,(R u63 Z3127 63),(R Z4658 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4849 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1248,(R Z5821 u106 106),Z1248,Z1248⟩,⟨Z2328,Z6680,Z2328,Z2328⟩,(R Z3202 u30 30)⟩,⟨⟨(R u79 Z341 79),(R Z5222 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1427,Z6011,Z1427,Z1427⟩,⟨(R u113 Z2525 113),Z6844,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3357⟩,⟨⟨(R u15 Z630 15),(R (R Z5545 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z6226 u82 82) u118 118),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2738 113),(R Z7234 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3691⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5748,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,Z6474,Z2084,Z2084⟩,⟨(R u63 Z3023 63),(R Z7650 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4876 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1292,(R Z5844 u106 106),Z1292,Z1292⟩,⟨Z2355,Z6707,Z2355,Z2355⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z429 u10 10),(R Z5254 u84 84),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z6040 u70 70),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2546 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3489⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z5604,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨Z1817,Z6274,Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z7295 u85 85),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3741⟩,⟨⟨Z936,(R (R Z5767 u36 36) u100 100),Z936,Z936⟩,⟨Z2139,Z6548,Z2139,Z2139⟩,⟨Z3086,Z7681,Z3086,Z3086⟩,Z4378⟩⟩,⟨⟨⟨Z141,(R (R Z5092 u36 36) u100 100),Z141,Z141⟩,⟨Z1343,Z5865,Z1343,Z1343⟩,⟨Z2390,(R Z6759 u82 82),Z2390,Z2390⟩,(R u127 Z3261 127)⟩,⟨⟨Z512,(R (R (R Z5274 u36 36) u84 84) u100 100),Z512,Z512⟩,⟨Z1553,(R Z6088 u70 70),Z1553,Z1553⟩,⟨(R u49 Z2610 49),(R Z6978 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3560⟩,⟨⟨(R u79 Z743 79),Z5638,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1919,(R Z6312 u85 85),Z1919,Z1919⟩,⟨(R u49 Z2927 49),Z7365,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3787⟩,⟨⟨Z986,(R (R Z5783 u36 36) u100 100),Z986,Z986⟩,⟨Z2212,Z6587,Z2212,Z2212⟩,⟨Z3112,Z7833,Z3112,Z3112⟩,Z4550⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5158 u38 38) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1393,(R Z5962 u82 82),Z1393,Z1393⟩,⟨Z2454,(R Z6790 u85 85),Z2454,Z2454⟩,(R u127 Z3296 127)⟩,⟨⟨(R u76 Z600 76),(R (R Z5433 u36 36) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z6195 u82 82),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R Z2671 u36 36),(R Z7184 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3619⟩,⟨⟨(R u15 Z761 15),(R (R Z5709 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2016,Z6428,Z2016,Z2016⟩,⟨Z2981,Z7573,Z2981,Z2981⟩,Z3849⟩,⟨⟨(R u88 Z1165 88),(R Z5802 u38 38),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2254,Z6628,Z2254,Z2254⟩,(R u127 Z3152 127),Z4718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4765,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5808 u38 38),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u76 Z2275 76),Z6660,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5172 u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1399,(R Z5972 u85 85),Z1399,Z1399⟩,⟨(R Z2501 u104 104),Z6817,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3316⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R Z5465 u36 36) u100 100),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6204 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2695 u84 84),(R (R Z7199 u82 82) u85 85),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3637⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5714 u36 36) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z2027 u104 104),Z6440,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2995,Z7592,Z2995,Z2995⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4860 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1264,Z5827,Z1264,Z1264⟩,⟨Z2339,Z6687,Z2339,Z2339⟩,Z3215⟩,⟨⟨Z353,(R Z5236 u84 84),Z353,Z353⟩,⟨Z1447,Z6019,Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z6861 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3378⟩,⟨⟨(R u79 Z656 79),(R (R Z5550 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,(R Z6234 u85 85),Z1783,Z1783⟩,⟨(R Z2775 u22 22),(R Z7254 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3701⟩,⟨⟨(R Z885 u22 22),(R (R (R Z5756 u36 36) u38 38) u100 100),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2107,Z6484,Z2107,Z2107⟩,⟨(R u127 Z3049 127),Z7659,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4887 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1314 u10 10) u30 30),(R Z5849 u106 106),(R (R Z1314 u10 10) u30 30),(R (R Z1314 u10 10) u30 30)⟩,⟨Z2367,(R Z6715 u70 70),Z2367,Z2367⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5261 u84 84) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6063 u70 70),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2551 49),(R (R Z6916 u70 70) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3498⟩,⟨⟨(R u94 (R u74 Z716 74) 94),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R Z1893 u38 38),Z6284,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),Z7329,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3749⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5772 u36 36) u100 100) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2148,Z6559,Z2148,Z2148⟩,⟨Z3094,(R Z7687 u118 118),Z3094,Z3094⟩,Z4422⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5144,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1369,Z5875,Z1369,Z1369⟩,⟨(R Z2399 u106 106),(R Z6764 u85 85),(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5284 u38 38) u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6096 u70 70) u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R Z7026 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3575⟩,⟨⟨(R u79 Z748 79),(R (R Z5664 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6339 u85 85),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2947 113),(R Z7397 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3799⟩,⟨⟨Z1038,(R (R Z5788 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2229,(R Z6596 u118 118),Z2229,Z2229⟩,⟨Z3118,Z7847,Z3118,Z3118⟩,(R (R Z4578 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4777 u84 84) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5813 u38 38),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2295,(R Z6668 u118 118),Z2295,Z2295⟩,Z3177⟩,⟨⟨(R u15 Z308 15),Z5183,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1407,Z5991,Z1407,Z1407⟩,⟨(R Z2505 u104 104),Z6823,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3321⟩,⟨⟨(R u76 Z609 76),(R (R Z5472 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1712,(R Z6215 u82 82),Z1712,Z1712⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7223 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3644⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5723 u38 38),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u40 Z2039 40),Z6454,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3012 u106 106),Z7624,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4864 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1282,Z5831,Z1282,Z1282⟩,⟨Z2345,(R Z6695 u118 118),Z2345,Z2345⟩,(R Z3224 u118 118)⟩,⟨⟨(R u88 Z385 88),(R Z5243 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1471 u30 30),(R Z6024 u118 118),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2538 113),Z6875,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3451⟩,⟨⟨(R u79 Z660 79),(R Z5568 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1789 u36 36),Z6248,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7284 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3719⟩,⟨⟨(R Z889 u22 22),(R (R (R Z5760 u36 36) u38 38) u100 100),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2130 u106 106),Z6490,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3057 127),Z7666,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5062 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R u74 Z1320 74) 94),Z5854,(R u94 (R u74 Z1320 74) 94),(R u94 (R u74 Z1320 74) 94)⟩,⟨Z2376,(R (R Z6729 u70 70) u118 118),Z2376,Z2376⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z452 65),(R Z5267 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1539 94),(R Z6071 u70 70),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6934 u70 70) u85 85),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3524⟩,⟨⟨(R u15 Z731 15),(R (R Z5615 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1900,Z6290,Z1900,Z1900⟩,⟨(R u40 Z2871 40),Z7338,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3760⟩,⟨⟨Z973,(R (R Z5776 u36 36) u100 100),Z973,Z973⟩,⟨(R Z2160 u10 10),(R Z6564 u118 118),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z3099,Z7759,Z3099,Z3099⟩,Z4462⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5150 u36 36) u100 100) u106 106),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1376,Z5938,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6775,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z555 79),(R Z5298 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,(R Z6172 u82 82),Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R Z7035 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3593⟩,⟨⟨(R u79 Z752 79),(R (R Z5669 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6348 u85 85),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2956 113),(R Z7426 u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3813⟩,⟨⟨Z1129,(R Z5795 u38 38),Z1129,Z1129⟩,⟨Z2238,Z6611,Z2238,Z2238⟩,Z3122,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4816 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1241,(R Z5818 u106 106),Z1241,Z1241⟩,⟨Z2321,Z6676,Z2321,Z2321⟩,Z3198⟩,⟨⟨(R u79 Z334 79),Z5189,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1416,Z6000,Z1416,Z1416⟩,⟨(R u49 Z2518 49),(R Z6827 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3327⟩,⟨⟨Z618,(R (R (R Z5542 u36 36) u38 38) u100 100),Z618,Z618⟩,⟨(R Z1736 u36 36),(R Z6222 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2706 49),(R Z7230 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3663⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5737 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z6464,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R Z3016 u106 106),Z7647,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4869 u38 38) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1287,(R Z5839 u106 106),Z1287,Z1287⟩,⟨Z2351,(R Z6703 u118 118),Z2351,Z2351⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1492,(R (R Z6035 u70 70) u82 82),Z1492,Z1492⟩,⟨(R u49 Z2543 49),(R Z6881 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3460⟩,⟨⟨(R Z695 u30 30),(R (R Z5598 u36 36) u100 100),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1813 u100 100),Z6262,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),(R (R Z7290 u82 82) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩,⟨⟨Z924,(R (R Z5764 u36 36) u100 100),Z924,Z924⟩,⟨Z2135,Z6539,Z2135,Z2135⟩,⟨Z3068,Z7678,Z3068,Z3068⟩,(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5068 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u74 Z1330 74),Z5859,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2383,(R Z6752 u82 82),Z2383,Z2383⟩,(R u127 Z3258 127)⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z6083 u70 70),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2607 49),(R Z6972 u70 70),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3540⟩,⟨⟨(R u15 Z739 15),(R Z5634 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1911,(R Z6304 u85 85),Z1911,Z1911⟩,⟨Z2912,Z7342,Z2912,Z2912⟩,Z3765⟩,⟨⟨Z980,(R (R Z5780 u36 36) u100 100),Z980,Z980⟩,⟨Z2203,Z6572,Z2203,Z2203⟩,⟨Z3106,(R Z7766 u118 118),Z3106,Z3106⟩,(R (R Z4514 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5154 u36 36) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1389,Z5951,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6781 u85 85),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z5309 u84 84),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6186 u82 82),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2665,(R Z7179 u82 82),Z2665,Z2665⟩,Z3615⟩,⟨⟨(R u79 Z757 79),(R Z5692 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1980 40),Z6412,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2972,(R Z7450 u85 85),Z2972,Z2972⟩,Z3830⟩,⟨⟨(R Z1154 u24 24),(R (R Z5799 u38 38) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2243,Z6620,Z2243,Z2243⟩,(R u63 Z3128 63),(R Z4661 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4850 u38 38),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,(R Z5822 u106 106),Z1254,Z1254⟩,⟨Z2329,(R Z6682 u118 118),Z2329,Z2329⟩,(R Z3203 u30 30)⟩,⟨⟨(R u79 Z343 79),(R Z5224 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1430 76),Z6012,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2526 113),Z6845,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3359⟩,⟨⟨(R u15 Z634 15),(R (R Z5546 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z6227 u82 82) u118 118),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2743 113),(R Z7235 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3692⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5749,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2095,Z6476,Z2095,Z2095⟩,⟨(R u63 Z3024 63),Z7651,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4883 u106 106),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1297,(R Z5845 u106 106),Z1297,Z1297⟩,⟨Z2358,Z6708,Z2358,Z2358⟩,(R u63 Z3244 63)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5256 u84 84),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u94 Z1530 94),(R Z6051 u70 70),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2547 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3491⟩,⟨⟨(R u74 Z704 74),Z5606,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1871,Z6276,Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R Z7304 u85 85),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3742⟩,⟨⟨Z941,(R (R (R Z5768 u36 36) u100 100) u106 106),Z941,Z941⟩,⟨Z2141,Z6551,Z2141,Z2141⟩,⟨Z3087,Z7682,Z3087,Z3087⟩,Z4390⟩⟩,⟨⟨⟨Z147,(R (R Z5105 u36 36) u100 100),Z147,Z147⟩,⟨Z1356,Z5867,Z1356,Z1356⟩,⟨Z2394,(R Z6760 u82 82),Z2394,Z2394⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z525 15),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6091 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2619,(R Z6979 u70 70),Z2619,Z2619⟩,Z3563⟩,⟨⟨(R u79 Z744 79),Z5643,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1920,(R Z6320 u85 85),Z1920,Z1920⟩,⟨(R u49 Z2932 49),Z7389,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3791⟩,⟨⟨Z990,(R (R Z5784 u36 36) u100 100),Z990,Z990⟩,⟨Z2217,Z6588,Z2217,Z2217⟩,⟨Z3113,Z7836,Z3113,Z3113⟩,(R (R (R Z4554 u36 36) u38 38) u100 100)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5159 u38 38),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1394,(R Z5963 u82 82),Z1394,Z1394⟩,⟨(R u40 Z2465 40),(R (R Z6791 u85 85) u118 118),(R u40 Z2465 40),(R u40 Z2465 40)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u76 Z601 76),(R (R Z5444 u36 36) u100 100),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6196 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2673 u36 36),(R Z7185 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3620⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2019,Z6430,Z2019,Z2019⟩,⟨Z2984,Z7574,Z2984,Z2984⟩,Z3854⟩,⟨⟨Z1174,(R Z5804 u38 38),Z1174,Z1174⟩,⟨(R Z2263 u36 36),Z6654,(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R u127 Z3153 127),(R Z4751 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4773 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1217 88),(R Z5810 u38 38),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u76 Z2278 76),Z6663,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5173 u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1401,Z5980,Z1401,Z1401⟩,⟨(R Z2502 u104 104),Z6819,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3317⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6211 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7201 u82 82) u85 85),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3639⟩,⟨⟨(R u79 Z788 79),(R (R Z5715 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2028 u104 104),(R Z6443 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3002,Z7594,Z3002,Z3002⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1265,Z5828,Z1265,Z1265⟩,⟨Z2342,Z6688,Z2342,Z2342⟩,(R u94 Z3216 94)⟩,⟨⟨Z364,(R (R (R Z5237 u36 36) u84 84) u100 100),Z364,Z364⟩,⟨Z1464,Z6020,Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z6869,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3380⟩,⟨⟨(R u79 Z657 79),(R (R Z5552 u38 38) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1786 u36 36),Z6242,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7255 u82 82) u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3703⟩,⟨⟨(R Z886 u22 22),(R (R (R Z5757 u36 36) u38 38) u100 100),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2108,(R Z6486 u118 118),Z2108,Z2108⟩,⟨(R u127 Z3050 127),Z7662,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4888 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1315 94),(R Z5850 u106 106),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2369 u38 38),(R Z6719 u70 70),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z447 65),(R Z5263 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1536 94),(R Z6064 u70 70),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2569 113),(R Z6920 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3506⟩,⟨⟨(R u15 Z726 15),(R (R Z5611 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1894 u38 38),(R Z6286 u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),(R Z7330 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3756⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5773 u36 36) u100 100) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2150,Z6560,Z2150,Z2150⟩,⟨Z3095,Z7754,Z3095,Z3095⟩,Z4426⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z5146,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1370,Z5915,Z1370,Z1370⟩,⟨(R Z2400 u106 106),Z6767,(R Z2400 u106 106),(R Z2400 u106 106)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5294 u84 84) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6099 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R Z7028 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3585⟩,⟨⟨(R u79 Z749 79),(R (R Z5666 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6340 u85 85),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2952 113),(R Z7411 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3800⟩,⟨⟨(R Z1045 u22 22),(R (R Z5789 u38 38) u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2230,Z6599,Z2230,Z2230⟩,⟨Z3119,(R Z7848 u118 118),Z3119,Z3119⟩,(R (R Z4582 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4780 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5814 u38 38),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2300,Z6671,Z2300,Z2300⟩,Z3182⟩,⟨⟨(R u15 Z320 15),Z5185,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1409,Z5992,Z1409,Z1409⟩,⟨(R u49 Z2510 49),Z6824,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3322⟩,⟨⟨(R u76 Z610 76),Z5509,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6216 u82 82),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2700,(R Z7226 u82 82),Z2700,Z2700⟩,Z3649⟩,⟨⟨(R u79 Z793 79),(R Z5734 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z2040 40),Z6455,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3013,Z7631,Z3013,Z3013⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4865 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1283,Z5833,Z1283,Z1283⟩,⟨Z2347,(R Z6696 u118 118),Z2347,Z2347⟩,(R u63 Z3232 63)⟩,⟨⟨(R u88 Z396 88),(R Z5245 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 Z1479 94),Z6027,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2540 113),Z6877,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3452⟩,⟨⟨Z669,(R Z5571 u106 106),Z669,Z669⟩,⟨Z1808,Z6254,Z1808,Z1808⟩,⟨Z2806,(R Z7286 u82 82),Z2806,Z2806⟩,Z3726⟩,⟨⟨Z917,(R (R (R Z5761 u36 36) u100 100) u106 106),Z917,Z917⟩,⟨(R Z2131 u106 106),Z6492,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3061 127),Z7673,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u74 Z1324 74),Z5855,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2377,(R Z6748 u82 82),Z2377,Z2377⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z6079 u70 70),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2594,(R Z6959 u70 70),Z2594,Z2594⟩,Z3536⟩,⟨⟨(R u15 Z734 15),(R (R Z5616 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1901,Z6292,Z1901,Z1901⟩,⟨(R u88 Z2892 88),Z7339,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3762⟩,⟨⟨Z974,(R (R Z5777 u36 36) u100 100),Z974,Z974⟩,⟨(R Z2161 u10 10),Z6566,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3100,Z7760,Z3100,Z3100⟩,Z4466⟩⟩,⟨⟨⟨Z194,(R (R Z5151 u36 36) u100 100),Z194,Z194⟩,⟨Z1381,Z5939,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6776,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z556 79),(R Z5299 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z6174 u82 82) u85 85),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2636 113),(R (R Z7173 u82 82) u85 85),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3595⟩,⟨⟨(R u79 Z753 79),(R (R Z5670 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z6402,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2958 113),(R Z7429 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3816⟩,⟨⟨Z1141,(R (R Z5796 u38 38) u106 106),Z1141,Z1141⟩,⟨Z2240,Z6612,Z2240,Z2240⟩,Z3123,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4828 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1242,(R Z5819 u106 106),Z1242,Z1242⟩,⟨Z2326,Z6678,Z2326,Z2326⟩,(R Z3200 u30 30)⟩,⟨⟨(R u79 Z335 79),Z5192,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u76 Z1423 76),Z6007,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2522 49),Z6828,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3328⟩,⟨⟨(R u15 Z621 15),(R (R Z5543 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1737 u38 38),(R Z6223 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),(R Z7232 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3689⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5738,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z6470,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R Z3017 u106 106),Z7648,(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4872 u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1288,(R Z5842 u106 106),Z1288,Z1288⟩,⟨Z2352,(R Z6704 u118 118),Z2352,Z2352⟩,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z423 1),(R (R Z5249 u38 38) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1499 u85 85),(R (R Z6036 u70 70) u82 82),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2544 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3465⟩,⟨⟨(R (R Z696 u10 10) u30 30),(R Z5599 u38 38),(R (R Z696 u10 10) u30 30),(R (R Z696 u10 10) u30 30)⟩,⟨(R Z1814 u100 100),Z6264,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2834 127),(R Z7291 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3737⟩,⟨⟨Z934,(R (R Z5765 u36 36) u100 100),Z934,Z934⟩,⟨Z2137,Z6540,Z2137,Z2137⟩,⟨Z3071,Z7679,Z3071,Z3071⟩,Z4370⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5069 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 (R u74 Z1333 74) 94),Z5863,(R u94 (R u74 Z1333 74) 94),(R u94 (R u74 Z1333 74) 94)⟩,⟨Z2388,(R Z6754 u82 82),Z2388,Z2388⟩,(R u127 Z3259 127)⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z6084 u70 70),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2608 49),(R Z6973 u70 70),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3542⟩,⟨⟨(R u15 Z741 15),(R Z5636 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1912,(R Z6310 u85 85),Z1912,Z1912⟩,⟨(R u49 Z2920 49),Z7359,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3773⟩,⟨⟨Z984,(R (R Z5781 u36 36) u100 100),Z984,Z984⟩,⟨Z2210,Z6580,Z2210,Z2210⟩,⟨Z3108,Z7767,Z3108,Z3108⟩,(R Z4526 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5155 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1390,(R Z5955 u70 70),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6783 u85 85),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u76 (R u74 Z595 74) 76),(R Z5312 u84 84),(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z6188 u82 82),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2668 u36 36),(R Z7180 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3616⟩,⟨⟨Z758,Z5698,Z758,Z758⟩,⟨(R u40 Z1983 40),Z6416,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2977,Z7568,Z2977,Z2977⟩,Z3847⟩,⟨⟨(R u88 Z1161 88),(R (R Z5800 u38 38) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2245,(R Z6623 u118 118),Z2245,Z2245⟩,(R u63 Z3140 63),Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4852 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1257,Z5823,Z1257,Z1257⟩,⟨Z2330,(R Z6683 u118 118),Z2330,Z2330⟩,Z3209⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5225 u36 36) u84 84) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u76 Z1436 76),Z6015,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2527 113),(R Z6846 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3365⟩,⟨⟨(R u79 Z645 79),(R (R Z5547 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6228 u82 82) u118 118),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z7236 u82 82) u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3694⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5753 u36 36) u38 38) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2096,Z6480,Z2096,Z2096⟩,⟨(R u63 Z3025 63),Z7652,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3884⟩⟩,⟨⟨⟨Z88,(R Z4884 u106 106),Z88,Z88⟩,⟨Z1303,(R Z5846 u106 106),Z1303,Z1303⟩,⟨Z2360,(R Z6711 u118 118),Z2360,Z2360⟩,(R u63 Z3247 63)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5257 u84 84),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z6052 u70 70),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2548 49),(R (R Z6912 u70 70) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3493⟩,⟨⟨(R u94 Z707 94),Z5607,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1885,Z6278,Z1885,Z1885⟩,⟨(R u127 Z2846 127),(R Z7306 u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3745⟩,⟨⟨Z960,(R (R (R Z5769 u36 36) u100 100) u106 106),Z960,Z960⟩,⟨Z2142,Z6552,Z2142,Z2142⟩,⟨Z3091,Z7684,Z3091,Z3091⟩,Z4398⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5116,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1357,Z5868,Z1357,Z1357⟩,⟨(R Z2395 u106 106),(R Z6761 u82 82),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3264⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6092 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z6980 u70 70) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3566⟩,⟨⟨(R u79 Z745 79),Z5648,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1922,(R Z6328 u85 85),Z1922,Z1922⟩,⟨(R u113 Z2940 113),Z7392,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3793⟩,⟨⟨(R Z992 u24 24),(R (R Z5785 u36 36) u100 100),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2218,Z6591,Z2218,Z2218⟩,⟨Z3114,Z7839,Z3114,Z3114⟩,(R (R (R Z4556 u36 36) u38 38) u100 100)⟩⟩,⟨⟨⟨Z258,(R Z5160 u38 38),Z258,Z258⟩,⟨Z1395,(R Z5964 u82 82),Z1395,Z1395⟩,⟨Z2477,Z6806,Z2477,Z2477⟩,(R u127 Z3298 127)⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R Z5454 u36 36) u100 100),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6199 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,(R (R Z7186 u82 82) u118 118),Z2678,Z2678⟩,Z3632⟩,⟨⟨(R u15 Z766 15),(R (R Z5711 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2022,Z6432,Z2022,Z2022⟩,⟨Z2986,Z7575,Z2986,Z2986⟩,Z3858⟩,⟨⟨(R Z1181 u85 85),(R Z5805 u38 38),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6655,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u127 Z3154 127),Z4757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25555 ok25555)
