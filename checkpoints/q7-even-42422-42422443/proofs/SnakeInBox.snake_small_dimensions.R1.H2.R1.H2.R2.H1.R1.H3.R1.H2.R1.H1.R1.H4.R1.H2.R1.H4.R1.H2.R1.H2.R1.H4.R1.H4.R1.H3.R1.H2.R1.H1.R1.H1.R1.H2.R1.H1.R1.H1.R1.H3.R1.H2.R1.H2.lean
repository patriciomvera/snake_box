import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s24803 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 116553870311448) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716473473078755344) (lf 9150593983432754987092) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175194347) (lf 9002893894868871446548) (lf 16175194347) (lf 16175194347))) (node (node (lf 92368641532038) (lf 131952334995480) (lf 92368641532038) (lf 92368641532038)) (node (lf 7583703081) (lf 9150666010240467468316) (lf 7583703081) (lf 7583703081)) (node (lf 9003002017000365523092) (lf 122606955348004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 1099005860212703268) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1135030264486920288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 11677564974) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 1004411580903374904) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 990899676335603760) (lf 2056439) (lf 2056439))) (node (node (lf 12684861589) (lf 131951059927056) (lf 12684861589) (lf 12684861589)) (node (lf 127008023109831) (lf 138550948364346) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 8117315064743311228936) (lf 7315693637) (lf 7315693637)) (lf 3506479))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 89464347826477860678582280) (lf 1008923970718318616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410953392339) (lf 9298276029010826690656) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991999184976) (lf 91262686642212) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10470162570) (lf 13087653934) (lf 10470162570) (lf 10470162570)) (node (lf 29140480991253) (lf 8043618178033072422952) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120885333) (lf 122610311200804) (lf 8120885333) (lf 8120885333)) (node (lf 8121131065) (lf 891803992932794406) (lf 8121131065) (lf 8121131065))) (node (node (lf 116558232961156) (lf 1116971880478343184) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126003273486450842) (lf 9150539919346505515054) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232520860) (lf 107759388057668) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3285391) (lf 115455969345584) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 9298239956233342550032) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 16912449612) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15638257863) (lf 7674647250169005228040) (lf 15638257863) (lf 15638257863)) (lf 3506491))) (node (node (node (lf 1613957) (lf 3539327) (lf 1613957) (lf 1613957)) (node (lf 1053937981793255562) (lf 8264898035527627112476) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852433491) (lf 1004406080123928584) (lf 7852433491) (lf 7852433491)) (node (lf 16577896691) (lf 103358119936036) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 1116999922454822970) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 1134999473396219944) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 122606687453222) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255332443) (lf 9002812842170206535722) (lf 8255332443) (lf 8255332443))) (node (node (lf 3825410069) (lf 6715398548333900709904) (lf 3825410069) (lf 3825410069)) (node (lf 516151) (lf 14227767348) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 122609506025552) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3424531) (lf 1098976173398786098) (lf 3424531) (lf 3424531))) (node (node (lf 15100813469) (lf 1008898681950502936) (lf 15100813469) (lf 15100813469)) (node (lf 61028197556295) (lf 138552827412566) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835915945) (lf 828743699055018004) (lf 136904835915945) (lf 136904835915945)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 13086654488) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 131951865233436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045589) (lf 122605479002132) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389332) (lf 891813885987192868) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14027071633) (lf 123156241842252) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 9150666016837537234984) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 127550328922160) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 882806686598234160) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 100065222246416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565911115702338) (lf 12214435894) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990887) (lf 9002677715489687502856) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 1099005860212736104) (lf 3440927) (lf 3440927))) (node (node (lf 88858040197222780681601030) (lf 1080963973643681816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092016033906830) (lf 1135024762163740748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943787) (lf 909808493555744788) (lf 16040943787) (lf 16040943787)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3244397) (lf 286739) (lf 286739)) (node (lf 31338833174537) (lf 131948912148504) (lf 31338833174537) (lf 31338833174537)) (node (lf 132506252353681) (lf 8265123247394833252438) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040943823) (lf 8560226080294565445652) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171595) (lf 92369915904040) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 8855220874082240544808) (lf 1466419) (lf 1466419)) (node (lf 7986667591) (lf 122607894986788) (lf 7986667591) (lf 7986667591)) (node (lf 16712130803) (lf 765703203366191142) (lf 16712130803) (lf 16712130803))) (node (node (lf 46732801155093) (lf 756683904919994384) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665754) (lf 119858445107246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 1099000916973879352) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 936857579513495600) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 981863889644388368) (lf 270363) (lf 270363)) (node (lf 1035945575395639430) (lf 8265069188806141919290) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 6789167505832317108232) (lf 6778560549) (lf 6778560549)) (lf 3162419))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 1117012562409111576) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410819158163) (lf 122606687084582) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507124957392) (lf 1044926379994693668) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3154255887) (lf 1597492) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286613) (lf 11274911784) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120885273) (lf 14966161444) (lf 8120885273) (lf 8120885273)) (node (lf 136905775554793) (lf 846770192460939306) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691192343) (lf 8855139796094808195088) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504349) (lf 9150566940944269787182) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 945864779774967878) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 1098999263142838320) (lf 3227913) (lf 3227913))) (node (node (lf 1237135) (lf 10469212184) (lf 1237135) (lf 1237135)) (node (lf 59928820162635) (lf 131955220676686) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781959) (lf 7674674271766769500168) (lf 16577781959) (lf 16577781959)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 89619861766160) (lf 4764803079) (lf 4764803079)) (node (lf 7315267627) (lf 95667980976156) (lf 7315267627) (lf 7315267627)) (node (lf 51132995624981) (lf 1004413776705437704) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 114354578391076) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 14228676692) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 8265096200508301541416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825607806998102042) (lf 93465736896554) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599003) (lf 909820590465564714) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 7600842263873569800208) (lf 1269787) (lf 1269787)) (node (lf 1540280) (lf 16107044916) (lf 1540280) (lf 1540280)) (node (lf 123709957996704) (lf 1099000918718709842) (lf 123709957996704) (lf 123709957996704)) (node (lf 3277077) (lf 8117513256112264724548) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 95662612267032) (lf 303139) (lf 303139)) (node (lf 131405666967755) (lf 131956428636256) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905372803241) (lf 1044916484390027284) (lf 136905372803241) (lf 136905372803241)) (lf 3490127))) (node (node (node (lf 79790579942186610048679940) (lf 107214866432024) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 131403384971407) (lf 1008892084881031196) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330785941) (lf 1004406080929234964) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028083) (lf 101162317971492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 981901280086278228) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 954858784151732270) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555816989) (lf 134155384815664) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067049149) (lf 990893079265738800) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280084) (lf 9150404794865009737744) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115943859833552900) (lf 1008906378532192310) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 801715503818375176) (lf 1925315) (lf 1925315)) (lf 3260709)) (node (node (lf 100617059377319) (lf 1008908577555300376) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523155985) (lf 1117024657037197388) (lf 44535523155985) (lf 44535523155985)) (node (lf 1126030764498567338) (lf 1044916484390125588) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 1008919572671741976) (lf 57727649128485) (lf 57727649128485)) (node (lf 1080987069898670224) (lf 8855446079352376918102) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040714415) (lf 945837292856688660) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 1008913530189774888) (lf 11476787339) (lf 11476787339)) (node (lf 837769598262853778) (lf 954855485616848936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164759) (lf 108858027065380) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 909818389160394790) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840614172431630340) (lf 837748699420622864) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001394393267) (lf 138550143057966) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766813) (lf 1099000917242314812) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 990902974870536240) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 8265069165716397735952) (lf 778267) (lf 778267)) (node (lf 50033081278475) (lf 9150666026733141884986) (lf 50033081278475) (lf 50033081278475)) (node (lf 134155989721284) (lf 846751500763267080) (lf 134155989721284) (lf 134155989721284)) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 127555698237576) (lf 1135030259721961496) (lf 127555698237576) (lf 127555698237576)) (node (lf 8929206034056162730178) (lf 1004384089891045384) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175136976) (lf 828755793682972708) (lf 16175136976) (lf 16175136976))) (node (node (lf 5301985295) (lf 138551552344116) (lf 5301985295) (lf 5301985295)) (node (lf 33538661720085) (lf 119858042454056) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967193) (lf 1004400584578973734) (lf 8120967193) (lf 8120967193)) (node (lf 136905708437736) (lf 936842186350526506) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12282159251) (lf 92368640737296) (lf 12282159251) (lf 12282159251)) (node (lf 8389107765) (lf 9150666020136072118318) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 1004417079669555274) (lf 1843423) (lf 1843423)) (node (lf 3440907) (lf 828760195219259442) (lf 3440907) (lf 3440907))) (node (node (lf 2214830105) (lf 1080949679992307736) (lf 2214830105) (lf 2214830105)) (node (lf 51132727140421) (lf 123159530176596) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642281) (lf 9002839845076273135624) (lf 66528037642281) (lf 66528037642281)) (lf 3293509))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 9597689991) (lf 9597689991)) (node (lf 4094042149) (lf 10469408796) (lf 4094042149) (lf 4094042149)) (node (lf 6241820741) (lf 1004423672310235144) (lf 6241820741) (lf 6241820741)) (node (lf 16309182643) (lf 7248150564) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389090457605750792) (lf 14631329882) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101717107859607) (lf 8043744278822639026216) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 107758515421232) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 1098971775352274986) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 9150368766067990708240) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 123151745384500) (lf 581699) (lf 581699)) (node (lf 942187) (lf 127550597431391) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 1044942872938086468) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 426008) (lf 1368227) (lf 1368227)) (node (lf 131405666967695) (lf 138554572243056) (lf 131405666967695) (lf 131405666967695)) (node (lf 1117020816129425576) (lf 765693303735009300) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293521))) (node (node (node (lf 9740061028098951421958) (lf 10939367448) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 130853629149326) (lf 8855392004271011168284) (lf 130853629149326) (lf 130853629149326)) (node (lf 134705007206597) (lf 909808494965243924) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 1098986069003108388) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10403094675) (lf 1135023667417153620) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 100067235512366) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605853) (lf 1004411580500721714) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104999932092) (lf 909830483788398640) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10537361557) (lf 8855274904083629555728) (lf 10537361557) (lf 10537361557)) (node (lf 1026937276495052932) (lf 8855446061760190873654) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1597603) (lf 990866690986508296) (lf 1597603) (lf 1597603)) (lf 3309863)) (node (node (lf 6715398561535624495238) (lf 14227767320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192781) (lf 9150548944137946316878) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389533805) (lf 7305712375291212873748) (lf 8389533805) (lf 8389533805)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (node (lf 31339370061833) (lf 981901273039798296) (lf 31339370061833) (lf 31339370061833)) (node (lf 50033618231379) (lf 9298167939321234718810) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695761) (lf 1044916484659019796) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537279621) (lf 1116999921246863400) (lf 10537279621) (lf 10537279621)) (node (lf 31339638579221) (lf 100066832859176) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951382) (lf 122609505796132) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 91266713255974) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 954842291477086224) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 1116988373153185838) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053717661) (lf 1004418178778546244) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969249) (lf 990906273405468720) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 8855446040869469945872) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314768011) (lf 14630469708) (lf 129207314768011) (lf 129207314768011)) (node (lf 6912794663) (lf 990866690986606600) (lf 6912794663) (lf 6912794663)) (lf 3277113))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 102816082649227) (lf 756690502795198492) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 74771018940424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 1044928579017981988) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 1116999922186387510) (lf 13892722831) (lf 13892722831)) (node (lf 93089501971846011145191444) (lf 138549740404776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1549304248956256280) (lf 1004413778718703654) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 136905574121656) (lf 1098971775351783466) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 14429905047) (lf 8855193839290336739344) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021021) (lf 1080963973643681844) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 111057922941002) (lf 1843297) (lf 1843297)) (node (lf 3440913) (lf 936846586276347954) (lf 3440913) (lf 3440913))) (node (node (lf 6509830169) (lf 92362466721816) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 119861129461846) (lf 1695823) (lf 1695823)) (node (lf 13282196226605860044840) (lf 1098953083654602760) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3227975))) (node (node (node (lf 11208351879) (lf 1080953530431176720) (lf 11208351879) (lf 11208351879)) (node (lf 1351112876781551652) (lf 10469605404) (lf 1351112876781551652) (lf 1351112876781551652)) (node (lf 5704818709) (lf 81370236092436) (lf 5704818709) (lf 5704818709)) (node (lf 68727597867093) (lf 891810587452260388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956873) (lf 16107724912) (lf 9731956873) (lf 9731956873)) (node (lf 1107986675685277862) (lf 8855419032465845207080) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8191345281055680184474) (lf 114355585286192) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 1044932977064558640) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 79169937899536) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 1080980466318344244) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 666607514057605128) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 1098987168515063878) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414891845003001860) (lf 131948911951896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131405532684431) (lf 1008922871206674508) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315742795) (lf 828743699055116308) (lf 7315742795) (lf 7315742795)) (lf 3293523))) (node (node (node (lf 756683911430455428) (lf 117660831105048) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288719377) (lf 8265123215508996046876) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269653364932) (lf 81371108990996) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135043461982863572) (lf 114356457701412) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161207443) (lf 1080987066810892384) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 102266258800686) (lf 16711622839) (lf 16711622839)) (node (lf 53332555702301) (lf 122607492759602) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007711) (lf 1098981670956531760) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730843) (lf 116557896908816) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736550504854511682) (lf 119859250413626) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852597349) (lf 747672308155727880) (lf 7852597349) (lf 7852597349)) (lf 3522861)) (node (node (lf 8486322024707295297670) (lf 16107044888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396716473473078771788) (lf 8855401042256591503444) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1957999) (lf 828743702544842772) (lf 1957999) (lf 1957999)) (lf 3506535))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 117653516156952) (lf 57727112241189) (lf 57727112241189)) (node (lf 132506252353743) (lf 9298167936022699835476) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 891794097328144404) (lf 16175194343) (lf 16175194343))) (node (node (lf 92368641532036) (lf 136352529055768) (lf 92368641532036) (lf 92368641532036)) (node (lf 7583703057) (lf 95668786282536) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269653250196) (lf 6375735332) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147479) (lf 134148204101668) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 1117024659922944112) (lf 1220629) (lf 1220629)) (node (lf 67623924883483) (lf 113261375242286) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725718491165) (lf 1004417078461595704) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 1044942872669356080) (lf 2056431) (lf 2056431))) (node (node (lf 14832345237) (lf 136349106503696) (lf 14832345237) (lf 14832345237)) (node (lf 1035945575865442498) (lf 954865381221695546) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315693605) (lf 8560036922513145774088) (lf 7315693605) (lf 7315693605)) (lf 3522863))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 101716168335497) (lf 1080981565829988376) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092925651) (lf 9298276037806919712880) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991999184944) (lf 882796790993436708) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10470113412) (lf 1008901984982138926) (lf 10470113412) (lf 10470113412)) (node (lf 64324987412517) (lf 8264979106917989695528) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167513) (lf 127550328922148) (lf 5839167513) (lf 5839167513)) (node (lf 8658034793) (lf 8560226090190170095654) (lf 8658034793) (lf 8658034793))) (node (node (lf 954848892909928580) (lf 1134986279256260624) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126003273486385306) (lf 8265105211006091182126) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1135028616763703452) (lf 122608700719172) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326211) (lf 1098993765584617520) (lf 3326211) (lf 3326211))) (node (node (lf 1269911) (lf 9298275985030361579536) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 116562057658446) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257831) (lf 801715507710803976) (lf 15638257831) (lf 15638257831)) (lf 3522875))) (node (node (node (lf 13221666949) (lf 89619861536784) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578863022218) (lf 8855193845887406506012) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5704933397) (lf 1004410478170505224) (lf 5704933397) (lf 5704933397)) (node (lf 16846332147) (lf 107756703318052) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 1335372) (lf 13892968591) (lf 13892968591)) (node (lf 93694038668630720082395158) (lf 8265069178910537269288) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104575551798932480008470554) (lf 1099000915765919782) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 828755797172748330) (lf 8255135803) (lf 8255135803))) (node (node (lf 2214797321) (lf 6862972500923845558288) (lf 2214797321) (lf 2214797321)) (node (lf 516143) (lf 14362001460) (lf 516143) (lf 516143)) (node (lf 123709958095056) (lf 1004423677276291154) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490067) (lf 8560226100085774745656) (lf 3490067) (lf 3490067))) (node (node (lf 1319057) (lf 1080956277062172696) (lf 1319057) (lf 1319057)) (node (lf 43435743043599) (lf 123159932829786) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803301) (lf 882786895388770324) (lf 136905372803301) (lf 136905372803301)) (lf 3195211))) (node (node (node (lf 1122313) (lf 100066497314840) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 136349911810076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 1004400583371014164) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 936849882931986468) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936836693155233928) (lf 1008919577168183374) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339772813353) (lf 9298239969427482083368) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555817045) (lf 127558314950704) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792886373586534460) (lf 891813885987192880) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 7822239221555506102288) (lf 1286173) (lf 1286173)) (node (lf 11953868503918561476612) (lf 116560447045686) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892547) (lf 747672307484622856) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 88859811084653856798556166) (lf 1116992771199516696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 1080987063388209228) (lf 1712209) (lf 1712209)) (node (lf 16846250187) (lf 936830091722620948) (lf 16846250187) (lf 16846250187)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 136347495530520) (lf 57727112241161) (lf 57727112241161)) (node (lf 131956429430990) (lf 8855419057754612645974) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040943791) (lf 936830093601931284) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269899) (lf 819747502097350696) (lf 1269899) (lf 1269899)) (node (lf 32439284441139) (lf 9150368779262130241576) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839052823) (lf 122608163455012) (lf 5839052823) (lf 5839052823)) (node (lf 16712130791) (lf 801731996492890150) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 783705503086870544) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550600218) (lf 123156980039726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977949) (lf 1004410481660166204) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 1044943972181000240) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 1008885487811264528) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 9150539925943575281722) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443580645) (lf 765686710691774472) (lf 16443580645) (lf 16443580645)) (lf 3375413))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 101166412513416) (lf 1135026961187029016) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605361377491) (lf 14965792816) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175186152) (lf 91266713174052) (lf 16175186152) (lf 16175186152))) (node (node (lf 5301739535) (lf 116561319460916) (lf 5301739535) (lf 5301739535)) (node (lf 31339638464533) (lf 113260972589096) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120967253) (lf 134148203995172) (lf 8120967253) (lf 8120967253)) (node (lf 136905775554745) (lf 882798990016774186) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 6420223621556246741008) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 8855446057362144362542) (lf 68723570860085) (lf 68723570860085)) (node (lf 778331) (lf 990900776048754758) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 127550597431344) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 954848888546885656) (lf 1826967) (lf 1826967)) (node (lf 51132458688581) (lf 136353267253326) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781927) (lf 8117396129536604045320) (lf 16577781927) (lf 16577781927)) (lf 3195205))) (node (node (node (lf 4764852231) (lf 819744752043212816) (lf 4764852231) (lf 4764852231)) (node (lf 4093992997) (lf 8264925057125391384604) (lf 4093992997) (lf 4093992997)) (node (lf 64327135158341) (lf 945830694914506760) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 115454224236580) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398537) (lf 14362001443) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107957927) (lf 8855392010868080934952) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 1098971775352168490) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 936842188229836842) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 7822203192758487072784) (lf 3959660571) (lf 3959660571)) (node (lf 1540256) (lf 16643981364) (lf 1540256) (lf 1540256)) (node (lf 843877) (lf 120953527591004) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 9002956971651933814852) (lf 3293461) (lf 3293461))) (node (node (lf 319523) (lf 927837185984806936) (lf 319523) (lf 319523)) (node (lf 114912858300559) (lf 136354475212896) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117024664621465828) (lf 81371108507668) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178833))) (node (node (node (lf 9739988966106397196292) (lf 286744) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384938639) (lf 1116978477548535836) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319301) (lf 882786897200971796) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641320661) (lf 936856480001851428) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570453523) (lf 1008922875703066708) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 963865983540690990) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605909) (lf 1004403883919212594) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664395965) (lf 1044936275599491120) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10478164998020239958042) (lf 102264245534736) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 125358554259650) (lf 1116992771199696950) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925283) (lf 828737101985251336) (lf 1925283) (lf 1925283)) (lf 3309861)) (node (node (lf 96218610196615) (lf 1080966172666970136) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192783) (lf 1135043453861691468) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930667) (lf 81371108605972) (lf 68727060930667) (lf 68727060930667)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 1080977167783411736) (lf 31338833158153) (lf 31338833158153)) (node (lf 1080987069898670224) (lf 9150593984532266614870) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 9002956945263654748180) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 1080956280485314600) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322978) (lf 963862685005807656) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116066455) (lf 122608834625572) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 936839987327270950) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371454885892) (lf 9663873040) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399583387) (lf 927837185985052718) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218709) (lf 909834883244310596) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067553) (lf 111057922768944) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 8043735258429244735504) (lf 188431) (lf 188431)) (node (lf 99740291233317385855918146) (lf 13825065036) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1892455) (lf 882780298319101960) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 1117024657037197336) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 74773166325768) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 882798990016725028) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 1008906383028650038) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299813) (lf 123156577386536) (lf 64325524299813) (lf 64325524299813)) (node (lf 1549304248956272724) (lf 1004403883113906214) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1121531563521933496) (lf 990885382684278826) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642899) (lf 7822176171160722800656) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 9298239972726016966702) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827035) (lf 1004418179181199434) (lf 1827035) (lf 1827035)) (node (lf 3490059) (lf 9002893911361545863218) (lf 3490059) (lf 3490059))) (node (node (lf 2214830097) (lf 1116978477548142616) (lf 2214830097) (lf 2214830097)) (node (lf 59928820162629) (lf 131955623329876) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196226605860044900) (lf 8560172030501967134728) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 927831143100301328) (lf 10134560903) (lf 10134560903)) (node (lf 7315267621) (lf 1080949679992504348) (lf 7315267621) (lf 7315267621)) (node (lf 7852499029) (lf 74774039224328) (lf 7852499029) (lf 7852499029)) (node (lf 9224480056519836713138) (lf 134148203610148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090458612408334) (lf 15033720928) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 135802102669479) (lf 9150548923247225389096) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139035) (lf 122608700391472) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 828760191729549360) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 9297942718657935556624) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 131948912148532) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 127558314983528) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 9003056050843736145988) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 5100699672) (lf 1400995) (lf 1400995)) (node (lf 131405532717255) (lf 138555109113976) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117024664621465768) (lf 765693307761541140) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3162451))) (node (node (node (lf 9740061028098951421956) (lf 13086851096) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 130853629116558) (lf 9150539909450900865052) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510330671253) (lf 1004413777510744084) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641205973) (lf 108858899480612) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013707411) (lf 1008923975214694486) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 8264961095818015064110) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725987057749) (lf 1004417078058942514) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 936852081955274800) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186389) (lf 9150422809263519252496) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 9150593966940080570422) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 1044909887320260616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424553)) (node (node (lf 8486322024707362447522) (lf 14362001432) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750395921) (lf 8855446074954330406990) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194637) (lf 7674647256766074994708) (lf 7584194637) (lf 7584194637)) (lf 3195235)))) (node (node (node (node (lf 1335431) (lf 3342709) (lf 1335431) (lf 1335431)) (node (lf 57728186064937) (lf 1008922871206674456) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020456222141603906) (lf 9150666044325327929434) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129722695729) (lf 9003056024455457079316) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85771571773572) (lf 95668450787374) (lf 85771571773572) (lf 85771571773572)) (node (lf 33538661834789) (lf 8264961092519480180776) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553853078) (lf 115455096930340) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147497) (lf 1098969576328527910) (lf 8121147497) (lf 8121147497))) (node (node (lf 85771907383428) (lf 981863889643962384) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109979) (lf 8265069182209072152622) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520916) (lf 990899676537126980) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3162371) (lf 1044949469739221040) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 9150593946049359642640) (lf 1319067) (lf 1319067)) (node (lf 1053962173398212802) (lf 15033172044) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108203214782563847118569510) (lf 1044909887320358920) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 129205167055019) (lf 92369446043676) (lf 129205167055019) (lf 129205167055019)) (node (lf 1744981) (lf 122604673695752) (lf 1744981) (lf 1744981)) (node (lf 8255332435) (lf 1098971775351734308) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222795) (lf 1008908582051905594) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 1008898681950797864) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133398278219) (lf 1004417077253636134) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 7674647268860702900266) (lf 2056315) (lf 2056315))) (node (node (lf 963870385950048390) (lf 9150341744470226436112) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091037) (lf 12482723892) (lf 16980091037) (lf 16980091037)) (node (lf 6510321745) (lf 122609103372362) (lf 6510321745) (lf 6510321745)) (node (lf 3457297) (lf 9002947954557074407474) (lf 3457297) (lf 3457297))) (node (node (lf 6509830161) (lf 11274616856) (lf 6509830161) (lf 6509830161)) (node (lf 44535523139655) (lf 123159664394326) (lf 44535523139655) (lf 44535523139655)) (node (lf 13282196226605860028456) (lf 747678904554389524) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3260743))) (node (node (node (lf 13355835527) (lf 1116982327450206224) (lf 13355835527) (lf 13355835527)) (node (lf 1351139265865924644) (lf 116558702215196) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 7852433429) (lf 122605478903828) (lf 7852433429) (lf 7852433429)) (node (lf 68727597867061) (lf 936846584397053988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14026940559) (lf 16644333688) (lf 14026940559) (lf 14026940559)) (node (lf 1107986675685277846) (lf 8855446054063609479208) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956933029675162) (lf 122609640030256) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 97863783039024) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 1008885487811067920) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 1135023662652096564) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 666607514862911496) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 945866979670638666) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 12214255640) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297862) (lf 981902372551442508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742763) (lf 846758097833033748) (lf 7315742763) (lf 7315742763)) (lf 3211609))) (node (node (node (lf 79174032212100) (lf 119859854393368) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583703087) (lf 9298140883638609985564) (lf 7583703087) (lf 7583703087)) (node (lf 990909030104334484) (lf 122605479493652) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1117027414004498644) (lf 1098992666072973348) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12013756563) (lf 1080987068958376032) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297257) (lf 8264979110216524578862) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057693) (lf 1099000916571226162) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 891820483057057840) (lf 974943) (lf 974943))) (node (node (lf 10805813397) (lf 117657408552976) (lf 10805813397) (lf 10805813397)) (node (lf 12027664488512300269574) (lf 123157785346106) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047258181) (lf 6567788562548890320904) (lf 7047258181) (lf 7047258181)) (lf 3359023)) (node (node (lf 1384489) (lf 16643981336) (lf 1384489) (lf 1384489)) (node (lf 12396644407632502292496) (lf 8265123246295321624660) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7584211023) (lf 7748515297854340235284) (lf 7584211023) (lf 7584211023)) (lf 3539303))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 119852807847960) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573265) (lf 9150666041026793046100) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 9002902902068126203924) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 13087506460) (lf 5033517067) (lf 5033517067)) (node (lf 62125695639569) (lf 783718699239850024) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761367) (lf 14965669924) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 765703199339659302) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 1135043458626453624) (lf 29139004497941) (lf 29139004497941)) (node (lf 94902964506261946789871642) (lf 116559910174766) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 105181121531399715726983244) (lf 1004418177973239864) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056415) (lf 107759387836464) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730837) (lf 138548129792016) (lf 121508719730837) (lf 121508719730837)) (node (lf 963883583311200390) (lf 1008908577555447866) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852564549) (lf 747672312182259720) (lf 7852564549) (lf 7852564549)) (lf 3309873))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 1117010363385823256) (lf 128105521160359) (lf 128105521160359)) (node (lf 118211795902611) (lf 122604673818632) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991998988336) (lf 936839987327189028) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10470162564) (lf 1008913530592428078) (lf 10470162564) (lf 10470162564)) (node (lf 64324987412501) (lf 8855274917277769089064) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120967255) (lf 127558314950692) (lf 8120967255) (lf 8120967255)) (node (lf 8121032761) (lf 801734195516145706) (lf 8121032761) (lf 8121032761))) (node (node (lf 116558702747780) (lf 6420169578360718196752) (lf 116558702747780) (lf 116558702747780)) (node (lf 1126002723126591642) (lf 9150548926545760272430) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232471708) (lf 1099000917779185732) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3178761) (lf 1044956066809086000) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 756690501989793816) (lf 1269903) (lf 1269903)) (node (lf 44535388921925) (lf 117661569302606) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911047) (lf 9002812823478508863496) (lf 16040911047) (lf 16040911047)) (lf 3350935))) (node (node (node (lf 1105927) (lf 756694357259911184) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 9150341751067296202780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 1004411577682149384) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 108856349163556) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 1597516) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 8855364989270316662824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 1004403883382341674) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 882798992701292586) (lf 16980599027) (lf 16980599027))) (node (node (lf 3825410057) (lf 95667175669776) (lf 3825410057) (lf 3825410057)) (node (lf 12685090977) (lf 14630469684) (lf 12685090977) (lf 12685090977)) (node (lf 123709958095008) (lf 1044950569250971730) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522835) (lf 7453376426261984362564) (lf 3522835) (lf 3522835))) (node (node (lf 15100813457) (lf 837765192095219736) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 131956025983066) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789388457) (lf 891794094777729044) (lf 132506789388457) (lf 132506789388457)) (lf 3359055))) (node (node (node (lf 22541129293831) (lf 107214597963800) (lf 22541129293831) (lf 22541129293831)) (node (lf 96218744414351) (lf 138548935098396) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785989) (lf 828743701672427540) (lf 121510330785989) (lf 121510330785989)) (node (lf 112434676543674628493180980) (lf 945857082320945188) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1204243) (lf 1080977171206242382) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 9298275998224501112872) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555817037) (lf 7248535600) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067245789) (lf 936849882931986480) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478020867438799962132) (lf 8264961079325340647440) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953940561512599404548) (lf 123157516910646) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892515) (lf 765686706262540296) (lf 1892515) (lf 1892515)) (lf 3178789)) (node (node (lf 88859811120682653817520134) (lf 12482723864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750412365) (lf 1117015860944044108) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846250155) (lf 945837291111579668) (lf 16846250155) (lf 16846250155)) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 138546787221528) (lf 31339370061861) (lf 31339370061861)) (node (lf 123159329751184) (lf 9150566962934502342742) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040911055) (lf 9002947938064399990804) (lf 16040911055) (lf 16040911055))) (node (node (lf 1400971) (lf 837761900606865448) (lf 1400971) (lf 1400971)) (node (lf 92487031301390908245950482) (lf 11274715176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 107758515421220) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 882796790993518630) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980732527781374738436) (lf 79168327057424) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399648939) (lf 131953073193006) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766869) (lf 103361341546556) (lf 139103053766869) (lf 139103053766869)) (node (lf 137455464202462) (lf 108858899480624) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 778273) (lf 1080943082922934288) (lf 778273) (lf 778273)) (node (lf 1663051) (lf 8855446063959214129210) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 801715503818473480) (lf 15638241477) (lf 15638241477)) (lf 3391797))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 127555698237606) (lf 1080987063388209176) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605092909203) (lf 122607895044152) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175186128) (lf 93461709930532) (lf 16175186128) (lf 16175186128))) (node (node (lf 5301723147) (lf 123156241842228) (lf 5301723147) (lf 5301723147)) (node (lf 64325255864357) (lf 116559507521576) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510256153) (lf 134155384815652) (lf 6510256153) (lf 6510256153)) (node (lf 136905775456441) (lf 891806189405732906) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3691175955) (lf 756683905725431824) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860061) (lf 9150593962542034059310) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 122608834936902) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 1099005860212703280) (lf 3326217) (lf 3326217))) (node (node (lf 1826959) (lf 981870486713761816) (lf 1826959) (lf 1826959)) (node (lf 59928551710789) (lf 117661971955796) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 8560117987306438590472) (lf 15503777959) (lf 15503777959)) (lf 3227973))) (node (node (node (lf 4764917767) (lf 837759150552727568) (lf 4764917767) (lf 4764917767)) (node (lf 7315218469) (lf 8855220867485170778140) (lf 7315218469) (lf 7315218469)) (node (lf 46734814781461) (lf 1004418174752014344) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 120952453464100) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035244966473436872712) (lf 14362632278) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 101717107957911) (lf 9150539916047970631720) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 122607492284464) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 990885383758381098) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 8264925050528321617936) (lf 6107144219) (lf 6107144219)) (node (lf 1507488) (lf 16912449588) (lf 1507488) (lf 1507488)) (node (lf 876647) (lf 122610311331932) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 990899677409542212) (lf 3326229) (lf 3326229))) (node (node (lf 352291) (lf 981880382318559256) (lf 352291) (lf 352291)) (node (lf 131405666967751) (lf 138553498501216) (lf 131405666967751) (lf 131405666967751)) (node (lf 9150666052579048063144) (lf 1098959680723779604) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 1335320) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218677297294) (lf 8043735265026314502172) (lf 96218677297294) (lf 96218677297294)) (node (lf 117112149942421) (lf 1004410478975811604) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 1044942872669356068) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82814444134824463330082835) (lf 1008922877850550356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638497305) (lf 1008901980485484590) (lf 31339638497305) (lf 31339638497305)) (node (lf 51133398294557) (lf 1004406082942500914) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105000128732) (lf 101162317971504) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10478164998020038606868) (lf 7822257235954015617040) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 116561454579844) (lf 9150539923744552026166) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990851) (lf 882780298319003656) (lf 1990851) (lf 1990851)) (lf 3326245)) (node (node (lf 127005338443943) (lf 622616) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412305) (lf 8265105228598277226574) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194667) (lf 1098959680723877908) (lf 7584194667) (lf 7584194667)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3195253) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 1117005965339246616) (lf 57728185999397) (lf 57728185999397)) (node (lf 131956429430928) (lf 9298167937122211463254) (lf 131956429430928) (lf 131956429430928)) (node (lf 1974385) (lf 990873289130475540) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 1080956277062393896) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 1008898681950601256) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553951430) (lf 111057050353700) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 990883183661023270) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371656237060) (lf 79169937670160) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 138001394393259) (lf 1008901980485681198) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890928797) (lf 1004413780731969604) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034801) (lf 1098989367538040880) (lf 8658034801) (lf 8658034801))) (node (node (lf 778263) (lf 8855391997673941401616) (lf 778263) (lf 778263)) (node (lf 99740291179273090748661770) (lf 14227767372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274567) (lf 909801896485978120) (lf 7047274567) (lf 7047274567)) (lf 3506487))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 3959808043) (lf 1135039055815114776) (lf 3959808043) (lf 3959808043)) (node (lf 8929188018558074372242) (lf 122604673597448) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 936842186350477348) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 1080963977066709046) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299797) (lf 131952670539816) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549291054145634328) (lf 1004410480183771174) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 136905708437688) (lf 1044928579018031146) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12282159239) (lf 7895963147455695224848) (lf 12282159239) (lf 12282159239)) (node (lf 12685107357) (lf 9298276001523035996206) (lf 12685107357) (lf 12685107357)) (node (lf 1827031) (lf 1004423676739420234) (lf 1827031) (lf 1827031)) (node (lf 3375377) (lf 891810590002561074) (lf 3375377) (lf 3375377))) (node (node (lf 6509830173) (lf 1134992876326060056) (lf 6509830173) (lf 6509830173)) (node (lf 59929625501773) (lf 136353669906516) (lf 59929625501773) (lf 59929625501773)) (node (lf 13282160193960349040680) (lf 8560226073697495678984) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162439))) (node (node (node (lf 11208302727) (lf 1008895936393117712) (lf 11208302727) (lf 11208302727)) (node (lf 7315365937) (lf 100066027552796) (lf 7315365937) (lf 7315365937)) (node (lf 6241820693) (lf 122604674187272) (lf 6241820693) (lf 6241820693)) (node (lf 2007157) (lf 828760191729549348) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072136) (lf 15033983072) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 100617327796375) (lf 9298122875837170237480) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 122608834625584) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 846774590507466800) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 819734300642934800) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 963886874261880884) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 134148204101727) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 1098986069003436100) (lf 3440925) (lf 3440925))) (node (node (lf 1466531) (lf 116553870114840) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 963886874261880908) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117024664621449384) (lf 9002776801278559600660) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3195219))) (node (node (node (lf 92918464454791) (lf 116561319460888) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071952929991475342) (lf 9298113862040845713436) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007206549) (lf 945837291984273428) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 1098987168514752548) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161191059) (lf 1008923977362178134) (lf 14161191059) (lf 14161191059)) (node (lf 94300641405253634983526424) (lf 8855256906177794457646) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332555767837) (lf 1004418177570586674) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 1044938474622779440) (lf 1056863) (lf 1056863))) (node (node (lf 12684861595) (lf 9664299024) (lf 12684861595) (lf 12684861595)) (node (lf 1630279) (lf 9150666024534118629430) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 74774038741000) (lf 1876069) (lf 1876069)) (lf 3162411)) (node (node (lf 8486285992611741450374) (lf 14630469656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843418129) (lf 9150666037728258162766) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389501005) (lf 8560090972305744085012) (lf 8389501005) (lf 8389501005)) (lf 3260771)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 57727649128457) (lf 1117009263874179096) (lf 57727649128457) (lf 57727649128457)) (node (lf 102157552558725185994768402) (lf 9150666047623862812768) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129722499121) (lf 1098959680724369428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 85771571773572) (lf 107214061076526) (lf 85771571773572) (lf 85771571773572)) (node (lf 33538661834773) (lf 102265856147496) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 122609640030244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 6936804525309719674918) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 954848892909928580) (lf 1008885487810838544) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 846779546229620890) (lf 8265096203806836424750) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008927827197329564) (lf 1004423676336767044) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3187075) (lf 114356457701424) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 9298167898639304491024) (lf 1319063) (lf 1319063)) (node (lf 981897982089117834) (lf 16107044940) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040927463) (lf 74774038839304) (lf 16040927463) (lf 16040927463)) (lf 3391803))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 837765199679471754) (lf 756690504405811228) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241820755) (lf 1004400582565707784) (lf 6241820755) (lf 6241820755)) (node (lf 8255332403) (lf 97859890708516) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706443) (lf 1080966176089964602) (lf 13892706443) (lf 13892706443)) (node (lf 93091568025198314593337364) (lf 1080956277062467624) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626206978123) (lf 1004418176765280294) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 8117369126630537445418) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 9297915697060171284496) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551150198940) (lf 622644) (lf 138551150198940) (lf 138551150198940)) (node (lf 8657838173) (lf 1099000918181838922) (lf 8657838173) (lf 8657838173)) (node (lf 3490065) (lf 1044932977333436466) (lf 3490065) (lf 3490065))) (node (node (lf 10805813393) (lf 92364077334552) (lf 10805813393) (lf 10805813393)) (node (lf 61028331806795) (lf 131955757547606) (lf 61028331806795) (lf 61028331806795)) (node (lf 136905372803303) (lf 765693303332306964) (lf 136905372803303) (lf 136905372803303)) (lf 3293511))) (node (node (node (lf 11208417415) (lf 107214061027352) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 117658213859356) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 1004393986301149204) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305913909) (lf 1044932977064558628) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10805715081) (lf 16644595832) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685179542) (lf 9150593959243499175976) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956933029609626) (lf 120952655151152) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 1098976173398310960) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627467) (lf 1080943082922737680) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 1008923970718318644) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 6567707497755597504520) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 9003002015344788996178) (lf 3359007) (lf 3359007))) (node (node (lf 30239724216359) (lf 100060658843672) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297806) (lf 1008923970718318668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7181262891) (lf 882786895388868628) (lf 7181262891) (lf 7181262891)) (lf 3277145))) (node (node (node (lf 756683911430455428) (lf 123156241842200) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695688721) (lf 8855446047466539712540) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098999269653364884) (lf 1099000914557960212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513980628) (lf 120953527566372) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161240211) (lf 1117015863829921888) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 8855274920576303972398) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556749) (lf 1004406083345154104) (lf 68725718556749) (lf 68725718556749)) (node (lf 909407) (lf 909834881834975280) (lf 909407) (lf 909407))) (node (node (lf 12684894365) (lf 119856431841296) (lf 12684894365) (lf 12684894365)) (node (lf 12027736546106338197510) (lf 131953878499386) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047258149) (lf 7231871349203642138632) (lf 7047258149) (lf 7047258149)) (lf 3408175)) (node (node (lf 26940786663461) (lf 16912449560) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716465226540220432) (lf 9298140914424935563348) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584210991) (lf 8117450179329202356244) (lf 7584210991) (lf 7584210991)) (lf 3178857))))) (node (node (node (node (node (lf 155655) (lf 3342697) (lf 155655) (lf 155655)) (node (lf 57727649128487) (lf 123151745384472) (lf 57727649128487) (lf 57727649128487)) (node (lf 132505178595473) (lf 9298239993616737894484) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194287) (lf 7748542319452104507412) (lf 16175194287) (lf 16175194287))) (node (node (lf 9814001136677396004875) (lf 963877533110681628) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 11216124826914795094032) (lf 8264925063722461151272) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839151175) (lf 122607492284452) (lf 5839151175) (lf 5839151175)) (node (lf 7986667575) (lf 6789167522324991524902) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 702640708586242064) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665770) (lf 117659421818926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890978005) (lf 122607895412792) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023663) (lf 1098986069003108400) (lf 2023663) (lf 2023663))) (node (node (lf 14832607389) (lf 954842291477512208) (lf 14832607389) (lf 14832607389)) (node (lf 1035941177349128326) (lf 1116994970222952506) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852564517) (lf 765686706665242632) (lf 7852564517) (lf 7852564517)) (lf 3326257))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 1008926169741606936) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605361361107) (lf 14965792804) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192074449) (lf 990883183660941348) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1171471) (lf 1116999921649516590) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 9150422822457658785832) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510272537) (lf 7248535588) (lf 6510272537) (lf 6510272537)) (node (lf 113643749955258445950943288) (lf 828755793683021866) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237015) (lf 8264843985735028801552) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 8265123225404600696878) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 909835982755938374) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 120953527566384) (lf 3211529) (lf 3211529))) (node (node (lf 1826971) (lf 783712100156669976) (lf 1826971) (lf 1826971)) (node (lf 51132727140427) (lf 123159127523406) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911015) (lf 6936804508817045258248) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 878294295977984016) (lf 2617319431) (lf 2617319431)) (node (lf 3288686629) (lf 783712100559470620) (lf 3288686629) (lf 3288686629)) (node (lf 64327672045651) (lf 909801897895477256) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 111055640854564) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 13826023502) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 9150512894450206359592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 909820589593149482) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 891806191956049962) (lf 16980599019) (lf 16980599019))) (node (node (lf 84626873552489231146975240) (lf 783705505100316688) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12617973920) (lf 15033172020) (lf 12617973920) (lf 12617973920)) (node (lf 1013431976714698912) (lf 115455969452114) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178773) (lf 7748542345840383574084) (lf 3178773) (lf 3178773))) (node (node (lf 1843361) (lf 11677319192) (lf 1843361) (lf 1843361)) (node (lf 114912858300615) (lf 136354072559706) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835899561) (lf 936830091722522644) (lf 136904835899561) (lf 136904835899561)) (lf 3408207))) (node (node (node (lf 22541666230281) (lf 102265520603160) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384971431) (lf 954848888547278876) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206611) (lf 1004403881905946644) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434676557187076642734132) (lf 1044936275599491108) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3422724115) (lf 963886881576763476) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 11677368366) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 134148203995184) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245757) (lf 945857082320945200) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478164982626875818004) (lf 8855256889685120040976) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11953940565910645915652) (lf 131953610063926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990891) (lf 74770012209160) (lf 1990891) (lf 1990891)) (lf 3195173)) (node (node (lf 88859811120685952352403462) (lf 102259682131992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843434573) (lf 1135030259721961548) (lf 62127843434573) (lf 62127843434573)) (node (lf 15772246187) (lf 990873288056373268) (lf 15772246187) (lf 15772246187)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 963883575726948376) (lf 26940786647049) (lf 26940786647049)) (node (lf 131955422773392) (lf 9298140915524447191126) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040911023) (lf 8117513229723985657876) (lf 16040911023) (lf 16040911023))) (node (node (lf 1663115) (lf 1008898686447255592) (lf 1663115) (lf 1663115)) (node (lf 133603213631667) (lf 92364077432872) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 122608700391460) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 891803990382477350) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840616371656237074) (lf 819734300642705424) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103916399648923) (lf 136351119769646) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733455517) (lf 122608163848252) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067577) (lf 936859778536783920) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 7822347307946563190800) (lf 221207) (lf 221207)) (node (lf 50033081294923) (lf 9150593969139103825978) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443547845) (lf 828737101985349640) (lf 16443547845) (lf 16443547845)) (lf 3424565))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 127554691580040) (lf 1117015860944044056) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605361344659) (lf 122609640030271) (lf 133605361344659) (lf 133605361344659)) (node (lf 132507124957392) (lf 801734195516096548) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5301723143) (lf 131952334995508) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864341) (lf 117659019165736) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120868889) (lf 122606686961702) (lf 8120868889) (lf 8120868889)) (node (lf 136905641238713) (lf 909820588183650346) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838921751) (lf 6862945479326081286160) (lf 5838921751) (lf 5838921751)) (node (lf 4094074909) (lf 9298167915131978907694) (lf 4094074909) (lf 4094074909)) (node (lf 778319) (lf 1099000917913403462) (lf 778319) (lf 778319)) (node (lf 3391755) (lf 134148204101680) (lf 3391755) (lf 3391755))) (node (node (lf 999887088542466190) (lf 1008892084880637976) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 59929625469003) (lf 119860995244116) (lf 59929625469003) (lf 59929625469003)) (node (lf 1908841) (lf 828737105475076104) (lf 1908841) (lf 1908841)) (lf 3260741))) (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (node (lf 7315365931) (lf 9150368772665060474908) (lf 7315365931) (lf 7315365931)) (node (lf 64327135158293) (lf 990866691188293640) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 127550328537124) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512728584) (lf 14362894422) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135802102669491) (lf 9298113868637915480104) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 122608163455024) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 1044928579286925354) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 8855220860888101011472) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 116553870311476) (lf 565315) (lf 565315)) (node (lf 942183) (lf 1099000919389798492) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 9003002007648207601732) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 1080959575597105176) (lf 417827) (lf 417827)) (node (lf 114912858267791) (lf 136355548954736) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080992019110461608) (lf 747678905225494548) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244369))) (node (node (node (lf 9740061028098481635332) (lf 1597464) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130853629149350) (lf 8265096193911231774748) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704470319253) (lf 1004411578487455764) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028069) (lf 107759387836452) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 1117009268907638868) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 1080959575597154350) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605901) (lf 1004410480989077554) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105000128700) (lf 1098979471933243440) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10478164998020239958036) (lf 8264979093723850162192) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 125357547602052) (lf 8265105215404137693238) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990819) (lf 936823494652755976) (lf 1990819) (lf 1990819)) (lf 3162407)) (node (node (lf 127005875364007) (lf 13825064984) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434513) (lf 8855401038958056620110) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727060930637) (lf 7231925398996240449556) (lf 68727060930637) (lf 68727060930637)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 963886874261880856) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 9150666042126304673878) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 9003001981259928535060) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537279627) (lf 1116985077504344104) (lf 10537279627) (lf 10537279627)) (node (lf 1089973376418857106) (lf 1080956277062271016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 999917328870719638) (lf 122609103093796) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 1044926379994775590) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117108525670547) (lf 927820693310210064) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001394393243) (lf 1080959575597350958) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 945863680263340100) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 945870276460675120) (lf 8658034785) (lf 8658034785))) (node (node (lf 778255) (lf 9150539902853831098384) (lf 778255) (lf 778255)) (node (lf 129207314800843) (lf 14362001484) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047274535) (lf 936823494652854280) (lf 7047274535) (lf 7047274535)) (lf 3522871))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 1135043453861691416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8929206032956583854226) (lf 1004393985495842824) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896979) (lf 990885382684229668) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745239183) (lf 1116992774085738550) (lf 11745239183) (lf 11745239183)) (node (lf 64324987297813) (lf 136350717116456) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248285167640) (lf 1004411579695415334) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 136905708339384) (lf 93465736511530) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14429642887) (lf 8264898028930557345808) (lf 14429642887) (lf 14429642887)) (node (lf 16980091067) (lf 12214255668) (lf 16980091067) (lf 16980091067)) (node (lf 1827023) (lf 1044946171204460618) (lf 1827023) (lf 1827023)) (node (lf 3408145) (lf 9002902918560800620594) (lf 3408145) (lf 3408145))) (node (node (lf 2214797329) (lf 783718697226534936) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468997) (lf 138552693194836) (lf 59929625468997) (lf 59929625468997)) (node (lf 13282196222757368004648) (lf 1044909887589253128) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 1008913528579162128) (lf 13355786375) (lf 13355786375)) (node (lf 7315365925) (lf 102265050841116) (lf 7315365925) (lf 7315365925)) (node (lf 7852433477) (lf 1099000913752653832) (lf 7852433477) (lf 7852433477)) (node (lf 66528306159669) (lf 882803388063301668) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10035389090458612408328) (lf 16107462768) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 135801968418983) (lf 8265123222106065813544) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 111057050353712) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 936846584397054000) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 9664102416) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 1008922871206674484) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 134155384815724) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 909835983628353606) (lf 3473693) (lf 3473693))) (node (node (lf 3557105701) (lf 123151745187864) (lf 3557105701) (lf 3557105701)) (node (lf 131405532717199) (lf 981901273039798348) (lf 131405532717199) (lf 131405532717199)) (node (lf 1925227) (lf 801722100888240148) (lf 1925227) (lf 1925227)) (lf 3277139))) (node (node (node (lf 92918464454789) (lf 117658683621400) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288719401) (lf 8265105201110486532124) (lf 3288719401) (lf 3288719401)) (node (lf 134704470204565) (lf 1004418175557320724) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135043461982863588) (lf 1044949469739221028) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013723795) (lf 1117012567442522202) (lf 12013723795) (lf 12013723795)) (node (lf 12416639145) (lf 9150404811357684154414) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057741) (lf 1004423675128807474) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 103361341259824) (lf 1007735) (lf 1007735))) (node (node (lf 14832345243) (lf 113259361976336) (lf 14832345243) (lf 14832345243)) (node (lf 47834057990151) (lf 116560715481146) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 1098953083654012936) (lf 7315726437) (lf 7315726437)) (lf 3375405)) (node (node (lf 8486322021408760414342) (lf 15033171992) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192721) (lf 8265105231896812109908) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016824881924623630630988) (lf 801722104780570644) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 981902372551442456) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438002440724053245970) (lf 9298240000213807661152) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129454063665) (lf 765703198936973348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9664807044) (lf 11678277678) (lf 9664807044) (lf 9664807044)) (node (lf 64325524299827) (lf 837761894768394280) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510272597) (lf 120952655151140) (lf 6510272597) (lf 6510272597)) (node (lf 8121131113) (lf 828753598149492774) (lf 8121131113) (lf 8121131113))) (node (node (lf 116558702747794) (lf 1080943082922508304) (lf 116558702747794) (lf 116558702747794)) (node (lf 1126003273486450858) (lf 8855392014166615818286) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9298167940976811344028) (lf 1044942872669577284) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3219847) (lf 1098992666072973360) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 9150666003643397701648) (lf 1319055) (lf 1319055)) (node (lf 1053955576127045770) (lf 16643981388) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577798375) (lf 1098953083654111240) (lf 16577798375) (lf 16577798375)) (lf 3440955))) (node (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (node (lf 1053944579064422562) (lf 7822176177757792567324) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5704933445) (lf 1004403881100640264) (lf 5704933445) (lf 5704933445)) (node (lf 7718199347) (lf 101158828245028) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 1116994973108994106) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1116985074618302504) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 1004423674323501094) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 801734199408476202) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677893641) (lf 783705503489703952) (lf 1677893641) (lf 1677893641)) (node (lf 516155) (lf 13825065012) (lf 516155) (lf 516155)) (node (lf 6510321697) (lf 1004418179583852624) (lf 6510321697) (lf 6510321697)) (node (lf 3522833) (lf 9003056040948131495986) (lf 3522833) (lf 3522833))) (node (node (lf 1319069) (lf 954855485616750616) (lf 1319069) (lf 1319069)) (node (lf 61028331806791) (lf 136353804124246) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789404841) (lf 81367081975828) (lf 132506789404841) (lf 132506789404841)) (lf 3342663))) (node (node (node (lf 13355901063) (lf 10939170840) (lf 13355901063) (lf 13355901063)) (node (lf 26941189316623) (lf 123155772080156) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995510293) (lf 81370236190740) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329169461) (lf 97863783039012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14026940553) (lf 16913031292) (lf 14026940553) (lf 14026940553)) (node (lf 1107986125593821334) (lf 9298167911833444024360) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956382669815962) (lf 122610311200816) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 846777889042399280) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 1134986279256490000) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 1080987063388209204) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 666607518889443336) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 1098999263142969436) (lf 3408159) (lf 3408159))) (node (node (lf 56628540153895) (lf 1008906378532012056) (lf 56628540153895) (lf 56628540153895)) (node (lf 8781650092566125265038) (lf 1117010363385823308) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943819) (lf 891794094777827348) (lf 16040943819) (lf 16040943819)) (lf 3359067))) (node (node (node (lf 92368171745412) (lf 123158389325848) (lf 92368171745412) (lf 92368171745412)) (node (lf 3288670225) (lf 9298167905236374257692) (lf 3288670225) (lf 3288670225)) (node (lf 1098995421161226388) (lf 122606686879780) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135043461982748884) (lf 127550597431332) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161436819) (lf 1117015865977405536) (lf 14161436819) (lf 14161436819)) (node (lf 136351858475176) (lf 9150422825756193669166) (lf 136351858475176) (lf 136351858475176)) (node (lf 51132995575837) (lf 1004410481391730744) (lf 51132995575837) (lf 51132995575837)) (node (lf 115457138689183988937637950) (lf 936856480001851440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14832378013) (lf 123154966773776) (lf 14832378013) (lf 14832378013)) (node (lf 12027736550504384708614) (lf 136351925076026) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852630117) (lf 7674593206973476683784) (lf 7852630117) (lf 7852630117)) (lf 3440943)) (node (node (lf 31338833174565) (lf 113254932774936) (lf 31338833174565) (lf 31338833174565)) (node (lf 12396716473473078771728) (lf 8855446078252865290324) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449731119) (lf 882786898073387028) (lf 7449731119) (lf 7449731119)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p24803 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21a391c72f010d002e391800a8e371c6c0054305867e0c12184c33f06110c2e19f830a899314ac26444c58a5613121c9c35307250d8e22c836286e30d5c1b841258a660492820c1d1208141160e99044a0870d74821505d8b1a39ba7ffc5ad1ffd3fee1ad8ffa9ffb0d6c7fe50038ca2400a1d0c35b07413eb61a78fac9faf07047eb4fdd867e3f727f5c35b1fd53f2e1a88fca86df0d5c1b74fe38a663f8a7c1c5111f050f8629b83e0847b074c11e424183a6090211fc1d3047d3d8e1ad8f6289af14cc26b436d86ae0db21b9c35706e50dae1ab836a87470d6c1d1439d86b60e721cdc35b07353de60ea8f7887b714dc1ed43df8a6e0f7a0fbc1d103ed07ce0e881f283f307440fc424383a6090a148c1d505210a560ea829488730d7421c443386ba10ca0f8c1d103e10e261ac8388893b14d424e449b8a6a126a24cc53509310a4e0ea8292852f075414b424583a609121c5c35907150e1e1ac838687070d641c1438586b20e121cfc35b073d10de1ae8436892b14d424a44978a6a125a2a2c5310a89137e29984de89b714cc26d44d98a66136226ec53309b93dce1ad8f728a8714c42a145478a62151a817c35920b910c61ae84308ae3074c817401d8ae20072808c1bf20213eae29a8faa9fa307547e8507f80823e2a7cdc1d11f353e260218f88a0fb162c33b507b81c601640fa50799b7e04fc6b3474f904a1d3a83bc1f103ee169c138412381ea048a83ac26d017e02dc03c475f8ebe0662839d01506cd41c62c585cd20df158433b4773904a1dca3c9c8250f2541b602c81aea0d7181c315506980ce363a833c66320cb0d9c3d88818a0c7039c82450618e96206282fc70d04d606ba82ec0610b5a0e2a82dc0bf017600a21b3c34f06cd41662898544a0af110422d84571bf510d61ae8434a0ab02dc7cf475b8f4e1d6a1b8c03d06e1414e25784ab09422882828c6030c0215ca411c8251045413e2d185cca09b38042218f4aa0971c043765049869e00d4088901506cd10d632880ff0869411e4fd8067130541161ad85e70ae500762b1801d03ed410e07a8436a08301540fb44318a6614d4218503f8b56169c386428d839e0a3281ec6cb064140ee1ae8434a073165402490378b6e01bc81ac8050e571f9c395503383a2168c0f950318152098a817c5e7012a090a816c70f0cb61b7a815c1bf068d40a62bd85b6a04f09bc812c60f0c1615ca811c487096d408625484a71795407e2bd8366a03b376409f8d8ea0371c0435b50199b0a36741038db6a02f190c323832486d316041b447b18fce1ec23a5c7e70e9540563d9874d8f4a1d3236bc55f0ac21b5a7c0c5ad1f01404e0e3834aa0230cec1a5500f83860d2a806c34f076616041b2500b8c6a116c0738111051a1d1e3c48746a0131b143864fef838a3fba803c6ad0e191e26413878897cf17c42f98be68a9314c40e38548a00b40142c385831ea94016737857f1ce1388e10782051c453a3672182011d19400e07f8438858f0d0416347278e4e1eaa500c49f094e2802800c03106c93ffe1658f809ffb023c1ce4ffb82ae054c1ce4ff98a6a3e140148151035d1dee41c877a9fef04fc7facdbf0402373a0b3c5290a82059c7f9c7eb0ea720bc3a946c58d8e1b142b94ff183863fbe05b80e29fdb392474982011b2d02962ef86128143028400780a483eb07440fa4feb811e0e7a7c0c1d11f013fa678e83ad1e1d3f9e17c834c9fcb162c35785cc8743023c1d04fe38d9a109c26d47ed8fde1fb27f0c1c301c53f7e01f8f9300513f76361814f06113f6e3698fd98c021c327ebc5310a2a15127eac5330daa1c327e9c1c706993f4632880ff05293f3e152846301ce044a7e6c57d03b13f2e2cc804f06fd3f260368fc78ece1c9e41487269f8b037c03e4fc38c0e18b27e0c03f02353efe06f809c9f7b03cc7ddc03f1f73060408d4fb78e3a1ea27dac313035d202640e88089f6705f406e809a9f631a5409c82da9f5f005c007807a9f5b161401a846306d13eae34a813909313ea608987498ed2202c3a44fa783321f84417875e9f4b1aa4386436f80820dba7d1c6050c593e860cf819d04e61c1c16e4f9f8c0e09ca092c6c909b5047e0928011023d020e046809a8103020c00680809f3b14c42a44f9786b63e5a7cdc5a3044a0b4402e81f69f333e4c08d4f978bce02541cf4f9381e203bc0d7476f9f261dba7cac5370c220f827bac1d51ee91f067c281ae87bb14dc1ee47bd8fce1ef23dac8270f811c7638e87b49f27209c3fe4f8986ae3e223bac8270ee93e463db87c29f1f0ebc78047d78ffa204c7c747218e421f5a3ffc59506f91c7e38f87fe9f1f16dc2a786608f6f1c7c3db4f8d8b1616347384f898b1e3e227c5c3570b1a0dba7c4c47706e13e1e1ab836e901b209c3b7473b901a1cea7c2c133026e00a209ac135026200a27c1c6c902ae136a7c0c06103ed3dfe19a8f7d837e0d2a7bdc79b107220aa7bcc0f3052919fe03a8077005119e633f85590cf13dde25684ab093e28927bac0f30c8e0a525f2ca0b17ca129c5ef4f7382a6055c1d04f719ee23b6c30f8f3c9ee3187430c8ed89edb3db47b48f6f97360fdc4ba4f6d973a3dae5e483f313013da61f883e7174d3d9e02c8f6580ba06ba7b1c04106e5383e01f812286c710fc2288e0e84ab0d3c22c8362849f093c12a82571c59) (q (ReplayFast.packedGroup 6 0x1afc3f8442d8ac20e1c216517183a60744137442d885a12728b7c5c90c55192e327864aa2db163c1b7516b838a10242a351698cda19d48125167838a10247ce51658346137a864c0b12191458e383862a8f4b1fb43d285410312131a87bc4e70d7a1c4c0da90c1066643da8b0c02f0426161c156915f80de3f1e7e381d8a2bb057c36a84daa2b719c435a5159816602d4014515782961afc18451558e26139c2a05153881e3e728a8c1c3229f0bf41a6514d9efe42e28a5c7930f3d45263ce87f6a28f140c55d4db79e5636dc1078e7ea28b084c7274fc58b120d9a733cfc50dc536b66d691451cce083c7755145843a085c71f4dad9b1e36b41088d6aa2873e1424d4fdf811a074c7ef5141811a028a89fcdaf027e37e2601c4f109da300a89ec4b1094a12544f94ff9836a3fe2164c2eb02521a141644be797ce307c2fa8be297ef12a42578bf6a27727dc89cd0211775448689089faa26f44bc55751358be21b8a899c139093926d627389b49f9b1af47e65131a25e2efc25889f2a25f129425389faa25b12c45f240fd81fa03e40d7512b8d7e4272894c03d00fd449e2108494a24b17cc5065123895a2ed2890c4ab13e1447e00680170145447617b8fd2a23705540d746e18e3217c435e84e70dc1435e120860921ad446630880c307bd445e1f28baaa22b0234120497787ca0fcc4bb5113a2262fa41f28bf4a2270fc45cf50e382aa40f27fcc14b0d8613a418590e302d517560d987111ff1174e2e985550ba9402e80581648193052c19f81b302ca1d543a8874f0e8203240a35103a206056c1485111808e0792877c61121dd443e13681a905bd440e7e89103052544362f28242a21704140d88168a21306d41f890c0a20f1af43705105a1c605a2881c64f09b5440601d807aa1ff388c03d50fd85163b4a343c28b1fb904be0978686a1f703cc14850f98272126a87bcfc50dbd1a1e296833f0d0e0a2c87ac2c721e71e5c37f4fcd8e263f32878c35d06b61362877c0c304e543b63f48540a1d7006408d4e178cbe042c70b50e9834a0f72873c2f7069943963ad816aa1c71d643d050e18eb61b7a86fc33f0f361d04184812705120b6a86ec4211f554136061904ca1b71c7c3d541c18382151a86cc1a501c5435e2f383dca1ab16a41c44fe99fd23bfa869c5570ace19ea868c7e10fd542d685a83668e7f02ac39f50c39e3a095c7244ff98bde430a0a9c0991ff105460a8815300511f1e3f087c6a19f1b2c37850cd8d221c32865c38f219317fc1e2464b8c961c32863c5ff046d1d9e2db871f0ecd431602b807aa18702a42fe873ea18313ec3898540a17f08d418550bd80820db285dc1db045d42e613682730c16090a85bc1c70a8942d63b687b2a1671dec39a50b18a121512857c6c3071e131a856c6d509bd42ae26f84dd08421492854c03f0139429e05a80e2a12717bc3888503029a1af41c786e12126131a852c7df0ea140063a9875e8eb71d6c41a40d382d6400406950a380aa07d2850c16f0eb21e5284fc24d1d09427638984f70bea3f367e68540a137168c0fa509983823e7284bc15709b942562d68388a1271e94419509182be1b5426e508f820e05a2846c0b704e1145e28b9080a11702dc82c5089811e028a843cff30a8142160e28544a10707147ce50818382151283bce2300f9419e2a087ed101d41663038270a09b184413850318b42174280fc58d06d5402e06b90018e761d5a7ecc7210f5d3f3e3fd87f69f9b1b847e2c7fb0fd53ece1058e4e9d1b06fc1a64e2380a2014c0d7484183321fd239fc0d30c4a1cfc408483f8c0a0f7a41ec58520cd20ee30286289073390c2c28e52906f181c137482f81fe194414b482d83a241da414c1cf2015059e0da81668faf15e43eb4827a0ae4132412ce231d1920762989058902f00c480f46c78d8e3f62405c34320610da61a783688fff0d3c80047ef86a21ffa3f3c1c91f991f8e01c8fb28f4f00d47e7426180723f1211bc34304c107360e682368a8314a42a0437986a20de21bfc35106fd0b261a082c883cb072c0f241e38396078a0f0c1cb03c1079e0e581e684c70d0c131439586a60e52162c34105890b0e1a082c2860f0cfc18341d9839207621b2c34f06c9095601a825486c30d3c1b0441f86aa107a1bdc35106f50df61a8837c88370d5420d441d86aa1072261c52b0985131e29584c6878b14bc1e247318f4e1cc23d1c7a70f451e5e3d387968f071e9c3c147798f4e1de239fc7a70e7d06663f7819881db1fbc07640878fde021a3acc7ef0eb11f263f787c88f4b1fbc3f1473d8fde1cf2005c7a500151e1e3d287868edb1e943b6472d8f4a1cb23e8c7e70fa11f663f387d88e672094399478f904a1e3a391c82f0e451fee417882c8fc320bc3f0479d905e1e723c6c82f0f191fc641c87f08e8320e43a047df90721f7a3e2c8390f891e6e41c879a8f2320e43c847f99016205a3f2c80b0fc91f7640587dc8f33202c3cc47cf903a1f3a3edc8290fb51f3641487cc8ebb209c3ae471b904e1c6a3e9c8270fa51bfe42086fe8fef20ec37f47f5907e1bfa3f9c83d0dfd1fc641b86fe8b371fec2cd47638ff2166a2a9c7f50aa51d863f985528ebb1fc42a947458fee154a0ccc76303311d0e3b081988e831d740cc40ed8e8603b2399c74101d91cc63a280ec810f1ccc043472f8e62) (ReplayFast.packedGroup 6 0xf0601e84311a9e0f049198cb8a45319c43584d4f908214d438485af1a9e1ac490e8bb5177e11942438cbc9a9f163c2388372878321046148cbf0782353c66143c18e1216bc32a869f0d620f026a7d233197214d429991970b1e32fc1b88cbd090e353a90ec69f198540be0d0805504460b2c903856105260d2c16581ad24a111260d682b705620aac1508449198634446848cfb00aa088c16592070ac2494a224c2a105560ac49178cb51a1633fc67782230c8e1c2c0d680550891353e25d8bb888930b2c0f88293061a09c2218c4310892116422d8d248893110c218843b243a116468c44319a9e10ec2ac84310b1e48a42244d4f88760daa224c4491a9e113c6a1444988c211246a44cd58f7a1daa420c841097d32be09f89f0897f14d429b84be908332bc12985350a6e2102657c5350a6e33548178caea4ab163c1b5525385264946186882ca42b060485451d581d2110c8ea4cb7889e198a29ec5950b2e164c65b85950a6a14dc817853d242a094c66a524b827e26ea65bd24b196d493e0198110a49b060c28e524b8a6a14dc1c152498a6a14dc622902f186d46de10b91b6a48f088c8205237901a1c9229ec5350a6e14f261dc211042e30ea7dcc03f0e0a069c0799237005202347dc8322a48b1cb43df4bd7888a0eac5eb515f808e457a63dc46f086531866308c7aa4870b2c14951d98afa08448ec4c6198b6094c63052418e1614c429b862b081548c638585310a6a14cc29b8bbf14ba2e945dc8bbb0e2e05340b383e30c5248c291fc295064948f6233921c8bd717ac2d94c078cba301a91dc6330cc5485629a85370b2e165442050db803e046a696c0f302350df61dd837c9983436c1b341e38b2e011c10581e2908334b48178cc08a3f0614298853308ea147a29fc469086514f62cb8595097f31fc8178c92897b14c429a8bcb225e2efa244c5510a9a48521e1c21119a50f0629885350a4e14cc29b8bab17962f1c5df83c3078214fc29e84bf097a122c2448840a473085c8e24c0d8076088c5f8c05500fd2f7e29a85330a6e30345f8838f17bd48de32380f3052d48d67ba8cf8a46714cc29b8ffca46314c429a8bbb07d62ef2917c58f22f52fde2588bf686fb013c2cc837ca45b18fc20f522b975a129c5d851b18a6214d429984a9236148a638285310a66146c28e81870ddd489e235921c9aa711b42194ce38db219da1d1c5330a6e02542f383a28a3f1bac28f4a2b8c8e0a5a509c5310a66284c1c78a2a942714c429b8ce293ff0f941f58a08815f27fc1f88a12815b02b4057871a99c728442528a14994b338c6a98253194926ae29885331355489629a8533241128ae51384a51451286651889d70cb628ba4d6c9ad1432289c27d8a2a943313a42788a309357286450d84e91355431e05890c697c314d42998bdb09ce2f82911d01502191f6e3ed87aaa4431c2c31551498d864524343521f8d3214c429a84b122711cfe3d9872d0e7e4712219c5350a6610ca90ec645086110ce07a8432a4130d7480151e1856e076239fc7ab0e3e1ecc39687a90e3a16548f09209009216d403685fb050606dc39f4a7580ae0e12536ca7509ce29b28f1c6d502be0c8a84ac1d1045926d60309094935b26b44da89ae86e311ac1b851998af246623ecc74b0fb2478c088521b8b46481a87ac68521e935766ae82a3054a35626aecd5d056e35a290cc4a7168d485e2d08386a42b107c003837ea4271a7c2594bd789762f5a908c6610bde16ca907c2410abe07d2906c51b0a4a055c26f520b9f560a52904c59500920df28ebc59523ad481e16581f6a40b1b2c37752038b2e4442900c5950b6d47fe2028386a3fb0b2c14a51338d2a44ca8fdc5570aaa0f1c1c38017073d47e600f80a2a087132c82151f7806e3f128fac5870c6a076414687890ec947ce01c80a2a3e3153c14651ef802e027a8d1c039234547b600891eb803e02728f4c36723cf3f6420f51e58022007c04f51e38952107a8f0c595009216d403683ef06f9475e02491d6a3bf18642da51dd8b2a47628edc06d206a16d28ecc61f0b69475e1dd837ca3ab05040884f918b2a16d21cacf91072946f68de81d8a3a7060405151d1828a47128e7c72706cd47360c1809ca39700c41b3872700d947262c282ad216b00dc85a51a5847e469411e51c78e5647123a1c7930e85418e2319062a38b012403751c38ace19da8e0c64501ea11bc81d50b5a16a07628dfc2930522158400c81f8a37b1dac3d88364a377186c2da51b9895216da8dbc02f05461f9a896cbe517ba44b450147678afa08541558766a36b17741ca4be5890a2f9425284a9140d46ce2af839ea36312c460451a98af20a948d451af8afa1d9e3b387e6a35b14bc0588198a35704fc037474981ce0a843a451a98c6a46623f7c71d0fdd25de4bb8ba707d225fa8d3c5ad00c207e28d2c55f002e07e28d1c07b2343005c04e519f878e3e5a8cec59506f1466e26583a0a3331a7c22d8662a32f163c238836aa32b16348bd5193880e038a830c11120c2198a8c8c183023d463e00f8120a31b162c33d4e0f8306383a8c5c08d04791d2608887490fcd46262ca804906fd461e019918582221d240ec51838b2a40a28c0c5a1071145fe31f80eb083d45f63fc8768a2f700f47c351798c6a198a8bbc58d06e145d63229042907f101c41f5173867e))) (q (ReplayFast.packedGroup 6 0x287c1c78a0e815b00dc8f4404b86ea012c6308c7b07863184218884107820d440568c0d06f2321c64e83c5090e18fc075843f23cd0de62d78c610af600dc22487a90f661eac3e9872d0e3e0efc1bc9239189a30f4245c48722fd0de634c8c6108a20de4250818324611126298853306ce10ec9268378886315ec42083c106a214c429a921f015a30341df88050f620f1401b8367095a128c5dd43c5986a327421f8816877f15ec29e91830b661fd430d8c3b19090de621f84511a850dd6420804b18c231ec1e08f75059602b638485af0d6e16bc920870b0a6214d429b85af0c5202b43528bbf1796444c2438d3e815b1c2c2d786290a6a34146838d03090e18645de404b878611240259225086215ec01a83670f561c7c3d787dd10820dd41e292250a621c24245404b809611241e184310af600d41b387ab0e3e0de482480ad0a7a0a8467991d919990de6072863706f102b6420804b08920f040568055078610c42bd803506ce1eac3e687af0fba1ea43e985311932321c0738299077e322491e863704463284008853b076201f425c8ab3018e16c4200448ba27a27da1e2d18320461b021dfc2a1193a121c916437981d2039c67a404d81ce0a84824404b87c611241e18431108215ec01a83670f5e1f743d9874d0f521f4c38e853d0a4e122c270923d09860dfc25b84b5000e013402586a3021a06d42a087e906f21b0420e814d0e82309c1088c2a86f313841e18431108215ec01a83670f5e1f7422484b70d4612d43d9874d0a7a1ea438e837f000e04340da85410fd21f1482486a50d36012c0268379247a02b43d5871f078214d429385330b6a17ec1e2886b1a0a30b450f84c1077d21ae32a85350a66088c8178ad1086643dc3758ad48987122c91e8449015a0f0c21888410af600d41b387ab0e3e0f0429e8531090e1b0481486a5094a341411189c0891711241e18431108215ec01a83670f561c7c08185310a6a130c31b847b142e286c24384a5091518de29a85330c8a10e2261c449078610c4420857b006a0d9c3d688090f561c7c3d9874d020614d40728027209204340b184c30c6e489423d8a171356121c6a146378c6e33dc1508ca08c6f058c2bd85310a6626b436c8637195248cc1db861b192e17642fb46378a7a0a8410891bb19f1130e08185350a66337c64289ab054211ec8018ccc88930f040568055078610c4420857b006a0d9c3d5871f0a6a14cc22486450872004490f807f03f6460a224c3c3086221042bd803506ce1eac38f84490952121c245c6c1230511261e080ad00aa0f0c21888410a6214d45dd857b006a0d9c3d5871f0962460c0fd8377807201fa056c3c3086215ec01a83670f661d3408185310a6a02b41bb84e1089211ec91544498a66191429a843901ca0d748018531027e30f461a82a10226495c5a14377815a0ddc91e813f18a10dde0568841078610c42bd803506ce1eac38f87a90fa61c742988535027e313424380e9177606e41ba853d0a4e1c2489e813f094e16cc6268c2506f2107c2fd83eb0e3218dc31d87f121d902b642085af078610c42bd803506ce1ecc3a687a9078214c429a87090a6614dc4f989f113ea27bc4fb886b06ee112454980ad01ca03a40738cf5225e191c8fe86b6815b0ddc1a8810d015a1c6c0da814d0722149c2458487185e3e9c2614a938a6227dc29b89ef0a6627d44f8853513e600d41b387b30e5a1d3432a923d0c8a10e462880e5225e01ac824810d0ce20fb487b89fc8893040c29a853309c213a423d810d0c8a039421c43c3908214c429a8533174a10c41e18c43027e27cc4f889f513ee121c8978d190ce248f44fe84e71a390f0e5d285350a660f0c68c86450872323c0728011086215f4019844917720f0402a814119fe088c03f43c3974a10c442083c10a6a121c647844917f2050467f822307862a4a5fcc57d01d200cc5dcc3c323092e96420870b0a6a14cc2d78c6118f6348c68c8487174a11d468e92331a2a12ec669862b0c36302a5d2cd230e1614c429a85af19a618ac30d8c11144612b45fc4a6d8c8e19da466c0331f520762465ca6d14dd1fd6654821718a91b0664e821119b512f615581d8886710cc64382b119d910ce150829d19150f0642085310a6a1c242d78433196a12f421883c1186e04fc4fb89f113e6121c8978cbd08d61ac225ec5350a6614dc6308d53246632f465c8487174a12265dc838f172d10ce420853d0e1216bc2bd91a90d82318463f81c9091232f4219846f0d62487425e448986a214d4243843f119a233c1b387a90e3a1f4c244837f0eba0114319863f19863ee465846c1a35215ec4208c2906a214f429885350a4e14dc21883670f521ecc3d787ab0e3a1f4c3a687f90fba1c7c9288cbf24a6353c65e8487083e10744658ba517760dfc31b86c1015a013465d83bf821a408c351814d036a06643a087f50fd20efc2a04d4f8a6a14cc1ae9003247a353a929c5350a6603a40738cbd241232c265dc8410a7a14c429a85370b5e487c2d9861524a62e945dd83eb081632ea929c5310e12121c8108cbd247a1ac2928c5310a6a14cc9288bb9177613945cb5251a35221042bd843106ce1ecc3a685310a6a14cc2438cbd06ba400c65880e724a6495c9289048a4af129c0828b46a4a7039c0899251854231fa8d4c03718fd353e65891a91985) (q (ReplayFast.packedGroup 6 0x8bc2ab85551cf23e0c8bdc61301723f827c1cf830c222ea45e483e517390db611785570aaa0db430983451a870bdc8bd436d8aaa432c11790f703f6031c2ac87030c2202dc0f482672482494c0708e730092102c17e9029216e061c6a1858f008243b41b683251e7e0cf26a1c5750b2239bc3758d430cf138e60af83249beb01048764d199a3237c42ab8ab51c72334c1e283371bea43e65e885f5173937d66fa8e7e9c73490410e8e391cfd35ce03081f49ac7358c1038d729a33078c68c8df09ccf1c9c0394d19850209ec54190cb068a036c2aa870b0c223464020840b21da0db40d78fd71cce39f602e90f89a330a0413d80c70aae39f469f83c5066e2ae42f88e7f1aea38ac68c8e6e9cfb432c14085750aaa334c87b924124a639cc7378049239610ec22884591cfa46446e54e6b8082028a560c5f10be62b020f1c1e3246239ac92885c7246e47aa928c27f1cd62ad20f1c1e3246339ac4c041e39be239ac2ab81e3045e49442ab822f246239e2928c0cb24a2099c92041e384fe39ac49c8611158a078c8ab8410959719cc4e181091595078e13f82790a922b6c1f681e2a213372430d8dca9cd7442492b828104f60a0c2ba90cb0b1a08944a285490c223db47355259808e353a884c27b050644244a2525785020a0c49852538c3638e61248e38a0070f1471a49958176400a3b7cacb04fe26520f1c5570aea35bc73b8e791c4a08742cb81e30ede16d2928c0cb222a49066ba8d658492359291fcd5d1aed39e671a8267222938d673c82491c6939ae6b78e791cd6389402392398be6353a79fc7031e7d301e32d8c06a46f1524918c40f0c22489a857c1a5215e09b24a7c15f02ae0cf249cd231127209dc4a7523184f209fc54449cf923e09e44e7522d92ba09e45775227930209e4586521f861e0a5a90ec4b1179d44866269120a40712c459551f585fa47ae5e78bc9096227e28f4c98104fe2ad2705c4b1169538267058e08a3cf2c2c4e391df89622c3a8ddc611081530062618c00a3632d1c25889d0a35b0a2c5f247bd8c221ef28d4c4051f05382e30f861d1c313826705861b1c114686084865d1c36186c70e5185801e005c03f51839f3606ba8bdc1f9001a01748bd517f801a46828bdd0ed0c6d45d618683c4a2af02848aac187216d45160ba809a9c2f00fc70b5135880a15227cbc5570aaa3e5a891c7030e161c1c7cd81f720be444e00690ec8f7b284c1c18017017e26ac85c831304d91dc63b887bd1f954426308840ea1f30b440fb50cba1f2187486550f99cfe187c73c50f7879a01841c350ed811605d405150cb8c3639da860c04923953fbe2548fca9f0707142ab85551fde3e0a857c313012642e2817c313048540a6385829505260c3c07b81aea033061408f5003811a09b27e6c337052d3ee62cb85b49f5306fc0504fa78e1606047cc4f979fe23e0e07180b90c253dde81a806c9e7f144c3764f3b83860d3279bc01f011648fa733d1411a7d385e0c091eb023538360c380a09c0b1c1c3584df5843a40621e4c3c91f2d37ce34290f29a9f00c46a74df186963df40e180a09aa7015c90b4d4f80da1c9c3ff4d438876472a69fc0b704d934d613386129a67023404f4d0381be340c00b807a9a3b03dc14a4d198062011c0f1923700d9340e06f8039013d33e628880a099ef2af42fa8ae299e70f247f54cdb80ae0e1a669c5570aaa099c0fa801704813336133823e997f1c0c3164cbd8aee477a65dc2a323e932e62738fcc8e9300cc3a44cb18e2244d22eac3f50ba931ee2808e1690530a944144c5588ae303a5d2c581174912de82984b6878313a41e044bd806612f2628c3432359300e2748c02989b12c48914c498162432a61dc14f215d0d962c48364986f082c90143718b1e0dc2617c32d22ad30b60da90c0902f0d3c40b4c2b88de45d241fc0b9107d30a62998f8286cb00dc1b24c279b5a083410d8d72984b11641b34c0f8b0a0d9a606d0b90479302e34a90f897f316742cf870c97b7143c5ed4be58d0a0b1a0e0c50b03812f7e046808904e12f6e2108ad497731c642f78e6722112e961d6836095ab055c26d4ad18e0e1c0c32990509527017c1c2442d803204cc2164a138b4a0e1a4d5c7070a6a04dc24d887980b606ba43bc3f307ee2e7210fc219043e4512435cbcd176e12b44fe47f5837a02d40d747418e820a8415b8f3a8e8338341518df28d831b0415182a11c091b066f882b71e6d1a8e3518f3f056e37d2351c2a30542386a34dc64b052d18de29b80b9035d16ce43b88790ae5130e34c913a898314a42968c12897326cc0848a72896f3ddc5178f770946304a15ec28b05791126304857288631c0c1ee43c5811a090a1e1c7030dd90f060a68378877f06ec1f6915486f306d40b54375856e0a94643404b8096163c8bd804b0b1e489c42091971f120dd41bc83bf18c201041b985310a66313409f83c1140a2f94503867109ce28321e0c04b1082489c8cb8f8918c20de4626802d027e163c1ba83bf246634cc5098699193a1b042be9038877f318429885350a6645ec1df8c4c86f3163c91391971f120dd4630804106e648cc243917b0a6214d4299837918920efe09f8a03143e139451043798a6214d429984bb18122f6c50f84f72362303c3388bde86eb318491985350a6614dc6a18d35090e45ec628813f1406) (ReplayFast.packedGroup 6 0x284c761916100923b1a3c2c8cd0f0a3cea3c3c595235d0a1e0a1824704a62334063816f03f61ef49188e8904ba0a1c3c3880719a6088c03b80b71f4f26548a680a299a7070c05b834b03f6155c2ba85551fe22d2492991230b1608bc13390f719a63b3a7cbc0491eee3e42744d2310f7a050c1238253119a05bc2ac85570aaa184c05c878503860bdc1a590291a8701dc2ab85550c2602e488a8fa71d7e2d241508dd28f0b23340b787851a8608ba3c2c5570aaa184c46691a902de171c3c247bda4621ef417e816e8f7b1ef4918827b0286091c1298251119a031c0b7870b03860d2c7cb9241016e3a2411190af24a206ba92dcf930275494611180770aba156c06f899521063e1489c4e8983f615d42aa822f1d12076c13390f712be3b3c763802f237301242ca806d0e4a1cb438e880723724622920c143048e094c466816f0aae350c920822f23cf037c88a8eca9f2f070c1a582f70ab2155c2c58229044a3e5c06d902923ce184469f8995078a453419b92512246494e01f8fa6a4a32d2c2578b47167e29445a68b410a8a141c91bcb3d21262d128f3c5570aaa184c88a91a91da23afc1518aec8f7b48c40b782fd246215740a188cd02de156c38587bd03860d2c8f380b7246e08bc8578077035e44bc2588bbf132a3e1291bc6110a7248da8f3c53904f6479a920c61f222a3b3a6a1c5570aaa184c0e18d43069548de12382530446102c74447bd8a7248c42ae8143048e094c466816f0ab6155c2aa87070b1608940e1834b225e12c43c28bbf16961ef44ca849b224600fc7c252319e76233227ec4fd0dc5489e07d81ae9c131c2c06f8fdf1c1105660af8159086d47d609c82dca1ff00dc0ec50e5803201ea466c16f0286155c466824704a6489c308840f0c222ea44c080a1173a3dfc1f483c51d95257e6c582671b09233612981fb0ab2155c2ba8247050602840b18f7d1efe40440df818703020f141a68dd31d9a0bdc1498ebf0542039c4af895909fa2332744c22f04ce3b2c6b0c61f1d9d334e7c88ec6927b03ec90f492d8ce61ac20b7c92d02861554129824702de07f41078cd3127a062487f493d8aae155488a90a31d1105be49681c306963cec0a1824704a609442ab85550e0643946b091350c2624f4006803f23ea0f141898337156a155c7f58a8d14762aac5548ab922461c4428190930caa2ac437184dd0a0e20cc556875902dd47d62aa8d3f1ba6481c75f82a1151943968728ab48313070c1a5809702ea0622872c92d04f62a0c0e1834b0aaa439401c90ff21da025c0c450e58c22070c2058f969b4b0534872910699a7362c6698d84927b028c876808d127a34fa6b0c1c30696155c2aa809702ea061c0c48543080a184a6aecd5d1ac20a846d250ff83860d2c79d8039014643b4046893d20e913a60da84e9210e0f020c4c1c31e7602dc49e914c82df042c0b6c16d031205ba411c65b0e221d543ac8823106640b437186f721fd46464199106a2f7119c7d550a19fae19e2496c92d02853fce37590b6927b1c0c38587071cfa417a496c92d127a075c850493d850224b67d48e171fe624b454b8253048e24f40504acb85163afa49ec655064e155c19d833515c60f145528dd30d7e2b2c150830715c21e6c387892f90561b72496cff30caa3ea470b8557125a094c123828301420c9c19d8335127a0f1449787111ba61afc15086dd1ef60c1a7f9cfa91c2e155c7f98a9704a645161239123a2460adc1508ed122ea3d02891ce1d1ba60a8c1e2830d1bed3fce89180a0985b13ec6168ff302dd448e4968fa90aae0cd40c083c504a6091c6e982b71da143fe30d86a6a14309fc4ae492d850624b27d4cf7d01412ce61c380bf04d9050e0a18b389267307451984a7182d24864908283126538c61248e30933f056433f4955966209e44cf49219242255448682e7121d255617582f112a924864b48b4b05ca248249dc93b05062b8259cc34d1e763ea249cc9251216041449f493392662d2c59c82eb13b124ce49982f105ce2782499cb7505ca28ca310c283050224ca12dc05d03ed050e6f881430c4200e41a2822904b5188631081431272037406f90cb05fa3e748f5505d854a36f26e2ce751b8a0a9472c4f8d8a0e42da7c1cb3304f2268273cc08b228924e60a189391be1346641782de92733ebc01c91451f5e1c2c01c87e321fd24ae4dd81051475204649c828304f60a0449546219be2050c1a2803904b71c2c03f90ed1c45078e01c90ec828737c42ab855503c6050c12d85c70c42184c8d48785a3ce09ec8f546219be2078c0a1825b044a34fc12e85c703f6162c06385570aea15541a287bd078a0cdc3108bcf050e2d245e887850cb61ec47418f8d1aee17d43ff4621818e18843bcc5f10be62e82310c58b0aea41746ba8e831ce6115c860425b84b60db61b68ab504ee2c321b6c27b05022a0a12dc5d306da0f8c2ab82f904b627e45a486211a7e0f140468337066a2f445308105173a028c2fa803f1b9518862e982f9068a346212dc3450b5e0c9c2ab85f90502346469f8233078a0cdc55c85f10e22188412d8779102134662aa912286db155c2aa8ff122f5050e0f18df11a320db42ab85550286184c8d491f4828708bc73c836d03b60c9c30881e904ce49045b3840b05fa42dc4fc8bcf09c2061c09f8143059242845304e7986da)))) (q (q (ReplayFast.packedGroup 6 0x403c50a8627148e0cdc48c4a478286181c26e8b1094532c142578b0e942b050c3188a150286052426e86070e0e102458886750d62477c5854a15828618c40a481430c0e102450a4a258212041c5234a15961612b458244dd8292050c8b384dc9357196432d89d48f3b1e7459089478cbe2d2a4a0c94710551e7632d865915d11d7e3ce875e8d0727b41f289ee89bb1a0c0a184dd12811a0e0a186830c0e24724a8c00d002e06f4051468389ba050c341893f8b8618c2341c1430292137449f868304ee2acc4a0c5c50c611a0e3038aed0c0e181458d852f165a1c3c79d82e1201e0c9c0e185550bf21c1c32d8b150bea0e3441a8a4b05ee3dfc3f88a8715f6075c35f86dd106220ac3c7917305761a0c14491a9164524fe0a48143127e181425891170386403c30285551281246611f90030f4b091c1298eca89bb13744fb84dd13a20f8c0a481431232454426e89ed09ee17d4389900f064e070c30286070aaa1c1c4e39121225e24544a48a15144a12542108a29071e1af488387a5106525268f3913d13de27cc41984210f9231244fa44dd82923cec0a1900f12320bdc8a883e30c0a181c2ac85570aaa137248dc38f1d9120d636c8b2d106a1c3c32d8f7f071a292a26ec3270386246c4a08bcb17362d1c5b2870f0bea196c1c68a5f1efe08fc14984dd16f525061938707037224fc2fa8cb9224212c42538915178e449c5df493f89622e7a48ec923137524660a189190c0e2474491c277138d24764dd89198292050c1f18607201e0c9c48c827712372c2c5808ae70372427435f8af91efe30b45244919a01e0c9c1f18a8d15662aa40dc909d0d7e2a747bf8c2d1475245e38587071ae60e1c16f801900b63f1a48ac383070e003487689aa920f08440fe8d82840f081c73b81fd1d451fc6851907a840f08441038e248fd70874102820f1c511fa61238d8a89fb1c3c32c84fc8dc719d479f43e98a22425a0a4c143217217140a483e30c6105261f48957028642e48d683e90292260a185c6f3061505260a190b907d2052488e893f01423dfc808898512ea156414986070aae08fc2fa896112d6137611a8aca871b04143714149927e0d0c1f490b90286181438185f91292245c48a891d0a5e1c5c0a489071efe40440df891112460d348f386bf05ee20ac4a087f082931c5c0da832f09f215043f487eb0f8a1d4c3fd90c9189205b41bc91e7071a246c085814912461374286891892930fa485c81430c0a02847be9011037e0c9c1a682f7096226444c58965133a14bc342870f0bea45224a3c68522e52506342890e927f0fa40a18607128e18144a4852f121642e42fc893f15e244747e9901312820bf4193834112a21a140508f7f2022250c538895295e3181c4a684b1235a25421f4c27902862bc41f186070c0a15241f44dd58d0a39ea589c10522550fa65898b1507d22c6a589c3ed07e62c4a578c2790286181c57889c694e31afc387865b0bea29c2578c2792172050c79c8af10c0e37547e982fd161d375630391ad16592bc613c81430c0e2b9c13c81432172181430385f901423df47bf9011037e0c9c1a682f716062c045888af115f214bc2fa870f0cb63dc241ac2f1162a2bcc57d923102522f943cb8b2f0bea1afc41a870f1ba948c6579828b15f544ae197870f0cb61b8e2fa850302da1d6c3714f39836e09e485c8143096244ac91f8f39235a2d2a895c6071efa3dfc80881bf064e48c48a78b1922562bfa79cc279036e17143038c2d24623ce4587523f8c0e46b45274c2d820a30b2918c607235a2cd28f3c717066217d432d84f70dc543d629786bf051604a487a51ad8b8a1c1c17e86b69e7319bc79c4931928a09dc49850b98286181c85c827f04ee251285cc143217224c28d4c13905bd42e6303827915053f3e33786b0985b0ccc616499993322b6a7b8c6851ee126564ca90b894e33f3c36e4a53a35229c452951a9820a041c5ac4a71821229c28b0c4b1207543ce34283410bf23dfc8088b8d183e0a2c35f870f21e62f928a4c5f91efe40444b7899d125f1afc8b9865b125d3dc635f9173125d39ee1a091489b8f09ec141893e8d670be4359499984fe2662537c283126d24ee140893a8f0b12c453746a38d461e147b88e808e831d0473d8dc7054a396a891c049231249140364d5d9aba48fa87bd12304f22bd487b8afca247259c4b890f7825246b281dc99904f22caa814c92904f229327e3d21f035d3dc615282b71cb93ce638382fd0d653b1e13d828312a13a2613d828312813826141827b1299375632d86dc9b930a0c4c144b9820a12e26e2cbcf1b6b12bc5d94db3a43a2f226b0c5130905350e099843699a739b41078db28f7b1ef410e82111add23360948be482b7137426b815b20751ef673b820f1b691e163518dc88d831b046e242879baa091c6e6416f820a05b20a1c55b0ab2050c0b788cd04a60a1c3c280750f7a02dc79d81c305ee0d2c1148223205234fc4fc89d101be38241508f711e711ef62ac88cd02de1e140e185570aaa184c05c8f3b05ee0d2c81482290286091c129911523ce35846a14785850e050c1238253119a05bc2ac8785016e1ef40e182f70696494c8148cd3045e099c6e98ebf05422742669c5570696494c2c5912313a1257e85781ae80d33f1c03447bd8c2208c4115858b03b607ac1338ed112be) (q (ReplayFast.packedGroup 6 0x181c0a1867919722fac4c3861b06d61fee6ff842d88ae2ed211cc9cd1e76272430789cb248e08e421642c999b62f2c0c4ccdb05921fec0c48fd710610626303861117e614bc47d8b71139a06244cc48fb96be06fc1a682e1025243ca3fdc2c90c0e2d243fd82c90142272447d893513132be452349358c0e2984303892f820a2e748958bd091f70b24418c6071b891fee05081c3069627241648cdb0c0e050c381870711f640943fd8337095230444c491690de6108c7e347fb99b6028430382c916be29f40e1834b064e307c387865b0fef0e345f14621823e19e427ecdcd04a63872164ccdb0c42070c1a58327059240447bf8189139a20c438a86110bf22d1c59b8b4d16762cfc1a086850be21afc2978b3d0fee1fec27e8fd7168120c631082c90312273466d8f7f20223cec17087150c2217e44188fd711532dec5e68b65174e0cfc87a48319efe40440e1834b064e1c5430885f90ef212bc5b1868517462edc5bb852f125d06263078188859318844e48cdb059220c45a388a9148e12bc5a048318592188449a8cdb1061261e70c8253221120c60e1834b066e0c9c4e48715028620c44c786110e0617e43838b7b11aa2d945d3902522d21a142978e7b0ca62f0a418c1c306960cdc38a86110bf2261c25790b717462d8c5bb8b9509c214241a086850fc22eba164c62103860d2c19389c902860cf44c982c90c222d3452888a9167e40942578b41167a424c5488b448593264c0a186070c423cec49a82ff13922fac30786110e0e296c25490b70a92138416488df1782282c81242c983860d2c19387150cb632c453788310f260b240ed8b61845e01dc6814a918a0e109c8ae4a6f94aa0e345b04a5b823e19e48d08bb714b617c432d81051c39264e31089c919b6050c4c98988847308e469f49938c1e184438388d5204a282c261498999b6261e2578bb0926b18840e1834b19b62e2449a89871312263e28990b693132e2414084af155924d61408a8d064e1c541408a3b157224d4554498785022aca4b6c1071521258e1c68aba9047004c010809e8c4318844e687150506336c30885f901423dfc4c48fd7095e42dc4b1896d131e261c270850b06821a1441149899efa0c9c8088715132225944ad899d0a5e1a142f8914890471f844c94169820a06c438a82830cb6208c1c68169029a262249ac65b0719211e00a8023013d1886141828119b6181c0a18847108a29bc8128fd305fe0a0c14084af0952188437989348ca7143421391030ca5336e0a18cdb1b92272430786110e0e21bc8129121225e282c4f949cb8c0e272a6e4c60719b627e466d82831225336e303853919b636ca4e5c6111395336e6e489c90962184430781430e0e23748128cdb1f9e3fc266dccdb224244bc3c68bbe9b9312c46e44fcf8a72181c8dd4a23894a288a7d0cfeb09bd374e1338fa0985b094c1238dd2959706e46168acb09f2421c0b74af18a1e2bc27e3c653093204cc1484f7183a607440ea910e8edf182c307870706ba277481281d105bd1886310876e9c4b191c33e8573004e3f326bfcd7f041e389279fc59d0b9d3ce600d83869d9707441154c3b8ac2159c30947e18a5e30ec36187e09d93282c8284ea388121744318475b82d21d6c8164e35833a1262264c38f029e1b0c7ee84c9082e0a245684e298352038a70dc13908460b7c6b991329bab0ca40644d8b884612626c1c19b06951f06385809902ea025c3e04d438a0e151265cc6151c3a186c5f58e1a985f178488a47e18fc21fda613c59d0b990cb6617832d029644125f5c59d0b952e2617b8f3a889318342244af9802a008c0514af1884e2b52216c6110e0e4094216867e959f141c7f14a47a2d23cfa50ac4270ca5282e21181378932125409b838693cf0d741ac849493bb07541ae86510ae5273617b90e703d23e824e5c40b1fe127260e981d11a7d2716322867a90431bac33c47a5861a0a423c6c42309291bce2118faa8a33309c10c8dac89bb1e9471a44c5818a06ba1bcc28b0d0a0aec262878b031e0de2262c2bb0f161e343cd882106121bcc35343798f222f920a4c65d0cb62b3a0a1c4dd02921b8c26289f709ba1c0c0a486750dde0cdc37685190a1a13841938143098a1814303893f06f1269e2948a0b13ba274c4f38a050e2e375249fc9a913ca2bc44fa4379939627244d389cd138a053461d90a506f105260a1814922ce13144fb81430292131430389c704ee27c44dd9151095627ea26ec4c509ba27f2496c49b1a86125248cc091048113160a4814322ce131248bcbd3176e19745a644c58286131449f84c51232050c0a4900f0386181430385590aaa285431885c50fe2245c13b9137227113160a187070c4e291c4968a470292050c1f18919201e0c9c0e186050aaa1c0c3838a1520220cdc33a86ed09c2143457c9139122a125420b8b9b1786297c5a3816f0ea21f143ef814d189213143618b8895f305248078919148e285480883370e0619d4376850d064e12c45bf8a63178e2bc611a8ff88f8f30ec3e38c48942b137450a4acb89622faa523c1430c4e1c1c5238fcf14e128fe0848a3e94e344845d884af1795291e26e886a942b2f342588bd2923305240a191671231245e0e18f3b0e0e0cdc17f8139122e346424e491982861814303891916162c0c1f28b009233155c0a186070292) (ReplayFast.packedGroup 6 0x50c30186050e0e226c44e9051095e2ba450584a915d50ae64a2827f150508e609b81690312050c11c86030c0a1c1c51484a91142227c7648b068473404c1938b33095e2c7c11c8fd7205108e632d870f071a2c5a09bc4b10192050c30186050e0e12bc261813711aa2ec4469842320a103260959011019209dc0b4818922c23cec80782e1064e0cdc2588adb14fa2d7c5c68b89046a052c5b8828b119a452c182412b8572062406484b10256403c79d82e104720c8c7bf8b47179a18142fc870f11510c8e5e68b47064e297c32d870f071a2e6a143c6bd09e205343ad4239a01e1814300827702861c0c5c48a9515be2b0c44788910cb6414411c8f7f09722a8c11a828715e22aec1cd8ad70bea246a143ca95159219e4143423995be1c3c54a865b064e258c520412b84f209dc49b8605132214bc0a1885710aa41444ce870f0bf2256c17883310cb604ac4b28685047245247bf825312de0a2c8b9878b057508e64ad865b06621c3c493838d131504ae17b812b04710ae625880c904ee05a40c4903b15b6070c5c4834b16e20c9c5af82b91efe23ec25c8b8d046a2f9c66442b982d2307c32d870f0fee29f2143c10903020a1a11cc34d069206fc19e416584f20d0c2fc922d1252268440882f1037e3dfc1a6897105ee1afc87b8df312cd04ae38382f7051e0d340ce82da819308e48088169031212c45958a4b15da180430281b105e20cbc0828b1b0a5e0324579812902562534807833715f648c40a586e0825740445258aed020a1c0c6ea8afb066e0d2c0cd9115064503260c484b102d22cac3028b1b047240445258aed020a0cbc17881b1028622943018601114615cc3818707019225348078b89066e2a1c25c8afb03ae052c095866d162a05943aa87510f1e1e6c3ef82b909920a2450a8b268257047c16440c9963614bc8088a4b020a0cbc178827f150e0bdc1a68349033a0cdc16d8afb13ba03240958fab16450b266de82491b9508e60b4818902861c0c2fc82390592188490186050962228c4528b2f14962c6c57990510e1e3dfc7be852f0d0a2bc457d8aed064e39ec593462189622cbc576810522562c52164c143240612c445188a520a212a43798b22847306241644169831209ec5878239031209ec0b484af216e144c5824169847206240b4900f066e0c9c79d82e1202209ec3108b8909622bb45258afb15e648c408281b1029604a4370cbe50d0f1e54329c75902c918860c4828104f612c454342c9895e12c458e4239831205a413d82810e0617e411c8a8b166a070c1a585f10e220c9c5a58621165a0b2458c8fd7149e140c0b78d430eb2464459442c99696062459a8b210f3a19e408482c903023872310cf3b16962e2457b81c306960c9c1708b350e2212b45908621149e2c641f88aca8c431c447bf8aff0d7e04bc5928bdb16521b847bd8686847308e40c4816904f6404c19384af216e15245888b050a2a141c2028a4916122c048498b0289ff3b441238e828973178411f42c9823e289470e4239831205a413d828103860d2c19384b1150e2cbc5c48aed106a2c520b4c28304f63b1c2588e0902d212bc85b8513129505a613d8283096238247e98dc705c2404c1938953095e42dc4a584e10a2a141c0b489248313336c3038189047212e41648fd714590b2625c82390312336c1648fd7145d0b2614084b904723df419390111efe062466d86110bf23f5c16444b984723df430390110312336c305867909fe28cc51689d9146a301c3e084b90bea282227fc23920223df433c818919b6182c27f8a2f169628dc50e87c10be2197c25c44ff850208e48088f7d0cf20c9c7bf818919b6182c30885f905921f0427f89d113e2197425c44ff8be2449225cd1451d050b2638a8a111382286451889e90a5e27342f886bf13be250436e42398312181c4fc80a10312336c0a1828104720b244c781c306960cdc19389c90c221c0c2fc8707145e21fc50889d7138227a438a902522d214bc4e689df0d0a39ec3298a26859306244fd8143014208e40c481c306960cdc08f82c9135227440a189cd0312272443789db13e227b44f290250516197408585f31bee191c65c42c9823e0a044dc89a5137e26f432e810b0be613fc65c88211c2908e605082c90286336c0c482810472070c1a589c913fa26a40a183270c2227bc43789ed204a424c4fa894f159d08e60e1834b067a28bc43f89c10472130a164c189023e0b244d98b4b143a042c41842c98312274408f82c913e2042c4d442c98cf2050c65c865b122d06260c482c90c0e2f3a216cc231696301432f86208593062466d82c9085a12e47eb8cdb03120b2421681430c0e404425c8beb1efa2d2c33c87c10ff604245da47fb82860dac4c38cb90c361fea3e0c185216d12e64e480b71efa2d2c0df834d05c23dfc80882810bf22b7447f8c21171e273438886bf16e604bc3e08c12885b2d2c30390111efe0a0c4cd893b134625cc4e685f112d20a2c7eb89970cf2042432f8f4121f63872164c0a113920b24216898901420b24216818903860d2c1938611216e141c5d58a6317a62e7c8498bc6885b02840e1834b03122d2c4e482810c0e050c25c811f10622fac1b58987156e186c4e68dff126a1bac2168cb8926b0cdc5a5860b0c1e0f0c70a867b1c4a19146fb8e11088a2e2c1458b6c9063))) (q (q (ReplayFast.packedGroup 6 0x394247dc8fb1739269e04291b4920f1fac4838d62934b161474049a3894e2fba4d0c0e9089a41224cfc5810af639fa4cec57d0b0616247a8499b8b4e07d241cc8390b0e1624783495f8402257a4ccc3b3084d265e783845b1bb9048e01f8469024525ee4c98d9b12f6359a4c9c9931f6638824c9c21704023a5a4c8cd9b042a359a4c6ce452182390a4c4cde11bce37745eb8de4930f00448fc497b842e080c6bc49759b3a359c1268d8692e73c741268eb092df13fc09780e30c6e016a4b4cbbb094627da48dc91b1735129655b8ab3094a2aba4b2c3e51751258e55b8ab3096226ea4afc04712952536133825e929700bc7e481d8814b0f4c05249498ffe00c473349458092011c7504941806a118c41e493f8092011c747486b8ca221aa49dc58303b124de2c09004926b36241268d6a92532f3c6da89f88497092c49449339c9e3ad41268f2a92630ea41d98efc925f3aac1268e42849f39141268eac8497093c75b824b1ca124a67548ef7049a3902493c77b218d24960a6814b16f1247600980210145246e7b48bc8922b448453889f691f70fac5c9416597ee414c0b28a1a91b712c44d448a981be420a452c35d002a0d5c01388a3823611ea3d1c52109051e5e19f868505ce0a2c37f87970f4622765f2818f0611226e2859080809f013c0f24899859608c244bc501211d22463a68806850f0ccc143487384620b4411748718c3e18747b047598e161d6483681f890db47b47e0486b81fe10da42bc97712e901ee01c807a909f45fc1c3483588fe120c21085209063004c010809c8ff70d340ce82dc8d071a0c4fb432d85160cb23fbc70b0e0e0b7c0d7921f0fd31c2c07b922682bb05744cf47df85b6088c16f47c591b621b425888d28cff075407d867e8f8324cc3e08a2314591f0625884a918211e766e582a51cbd1e3e32382948eb70a8c6fb475980ba05a23a8c58b17d51b862c68bea8c43302c264442d8aaa10b2309c4c90a4b279c8a144ff833a38a2277c49b099344c489d44b7896e448460044c38e061c2c5fc8beb085b155c30944278b02353a0b4c7030e1605a2211c5df073d0e360458089035d0d268a680a086871c2c133826912bd0c8e92b91e8861f1c2c25c89191f690c2e07d830f0521016e02d838685730ae413c893085871fa46ba425f8bc209020c4c2051c56092470f416f812606ba0b4d03f03f104de0b880a2819303240c4813702cf09ec4e34137819227e40648189026e24720b2c4a5142d04de0b384c9031205948078137066e12e4808814317120c9c06489f702d227944e389a9127e27444ed8235051613e428691031d7905a62fc887110e6269c828850d084e19b48818ad082cf1324064912113ed04de06489fb099204dc0c48165019227f480781c30c06181438389f70d0627b42528915138e25244e841378312132409b8f7f097221ac33c80c9135613fc89085f5140d04de264852510d619e40649121023e286c4d78c7b13ad04be0cd90d88257177c7f540c98256059c0b480c9064504ae1a4812b0d7a0592095c167026e09dc0b481650312050c381812b152e2b8c57081c30696196c0978f7f09722a9467b8abd09fe08d433b8679030e3b3457884ef15b104be0b3813704ee05a45708ae30cb60cc43878a43071a2af2095c167026e0d0c0b481650e0617e40e18f3b06962e24170832702de3dfc1a4830b025630746118b7517222d2c29481b90e261afc094828b046a04bc1838c170f3e1e845ed879318360b0c0a7825f03310c2e0b2818902861c0c385830b17d62d8406d8175207e3d940fc434982ce05a46e2430b830e151a0b7c16503860d2c1938167026e05a41858c2315022d2c082842d02de0c8e90e8c1c82df2fa4281816f1a861d447ce8c1b0f8a0f8c2028c4917e90c2e0b38169169224bc530416782ce40440b38165201e18840a1818703020dbc147c47b0906191433b41678986181409b827702ca06240a18621064629145638f3b201e2d2c17f8327020a0a3c1a4833715ba2afc55384f902de0f9411a814b0ea2059c3cd830a851f225c44c90510c061c1c751833d15ba0a3c2538e1b15a50c8e301816503122e24191862708450c8e0b2862106460d2426186030c0a1c1c0e18f3b201e245431882292042038c0d4849b177d0c8e0b28b890646189c0b286030312108e06f822f223e07e2191c165201e0cf479d81c30c42180430186050312050c381911522ce108c318852104520dbc07181a506460c944ee84788c43130c2648c4d179513268b381648647405c33b413782d2062419184c9149a40440c4832302d22c5c2648a4d16622ccc2fa81371efe12e4577865b214213fa264c16903120c8c59884c9166618844c781368d7b071440e4621864605a40c48b31095e2c7a264c16903120c8c5988b1716262bba191c323098705948b3813688470cf44a7832513ba3e821a4c51322d505961a4816504f2244a1a4c18902ca271a191c189161d05960c48165060b260c13c8b0e82cb059411cd011014105960b48189028608e413c8165060a48b20b2c23904f2050c0b283058c06181438384af0952214442789791d9225ea0b2c169047209e44d0865b0e1e04dc809832703120c140b18f7f1fae059425c89710cf208d4665430582d2268432d870f031240a41c6898c847306240b4823915de) (ReplayFast.packedGroup 6 0x8de3e787b883cf14bc29483a915920fe403fc7cd0f850196032858d07c618c403f41978a5e14b4294883b17d901fe0cb8ac700ca079c30c858d07c6078456385750aae01940cb81e70b1a01fc30c83b50752335c66e83a1046e141c85e42378a522f2203fc3e30c62094c30c80410a5e14a434f8237186601fc1fc83ff076a0ea40638c9f192a023c1d0919b013a143c64d850b08822ffa03fc7cb0fa21c744028abf0b7632440fd807e846f14bc29480cb043a0ffc55285ba83cf15d46538ce50c3e084434f81e70b7608863ee880283cf079c229844108b6352c6a3812318f1079e2968529242507862978aa6832f01942c68ca31aa2094c670406580ca3484646825319a105ae297852b0a52187c1fc87cb0fa21ed440283930a9a4762089c3b11a9503b62978529076618641fc40cd86ce1f6c259406580ca021e2d7859080cb2b1c2ab80cd03ce1ea408987b500ca314c61983b3159200dc1b48c472336312a032c7ab0f9a1ea43da85570aea14bc2948031089605ac1d98ac907f60fe406580651936466c64a4065818e1ea43da8ac90aea00c42258557010e01944e5824d056e065c638919b18e9021e3d787dd0a5a14a40438463056e272c03384b4810f1ea42ba87af0fba1ecc04380ed0441065e1b0808f011a331a076c77f0a5a1c74297837b03921ed45648031089620341a786fd0df606440ca81970a52019c4e5824d0bda0ab4151872f046e1c6c07687310f2a0b1c0f084570966166c32b875c810f14b438e852f06f607243da8ac90aea00c4225880d069e1bf437d8191032a065c29487930442019c4e5824d0bda0ab41518733058e115c259800b0cae1c8c043875d0efa1d8c11b81e086c3060c854422188ae14b429484b483cf15d40f380310ffe112c8068ad083cf314c61980372019044e3d787e503ce314c62783b308ba044a0f3c4570f5e1f942ba81e70766044c3d680cb19b9079e2ba8031089605ae6538ad11542032c67240cd958e188c1d985590aea14bc29681e7008a015c22b83610f521ebc38e87b50fa61f941bd8ac90836044c6948d271a5605ac06641e78c460ecc2ba81e70f52115c1b041e7959a4404066416b88d2410a066c623076614bc29480cd18b23eb43d587cd07f2187464141138a5614a456740cd8c460ecc5508a5b0c3a00dc1b287b304ae1ebc3f287f90e9a203403185750dfa14ac0c8818d032e14a406687390e6a1cdc3b987930ef61d4c12682370be21cf44e58c5f08c6199c282866502d6153c31a811300060bac00382f303ce088239ec2b718bd188e03185750dfa06340cb86f5194e00dc2258ad11542296c1418623101e1cf40664ad187622b42225c44b15a52b667ec8366959b115c5664ad1874a2b42566c0c70aea1eb41d883b3074a2b345688ad386ce3f6420d4ad18aae352c69c919b1a8d106e295852d0c66106a566c037194d1eb6297852907f61eb41b043698a5614b42258633159a0da2567c6db0a092b367ec841a9597022404783dc959314bc29585d907252b1e6738cab04a6355255fc52f0a5a467203fc05700fd2a9e5ce883b17252a963e78800954314bc29483650f5a0fea52dc52f0a52296a4bbc63f0519098e058826290af215c4bb8b9b07da2e4a548c6690cde1122545c68f0e19241620380b71f3e1d5e0308a8a8eab170c2de85728e77050c31641939ece07e20b6c905056e0a8c6f740cf836e04140b687550eae1d3c39d81470326033a545c5ad070d2a06349849a94fb404c538d0b722ce383248bc315221924166e182a51cad23c62af85570ba122c632582928cb3245c32c8b410cb62ed2455c8ab11e2241432e88b091571964477865b1155251e8c18f9e8cb319644a34a6f8c9a19243864a5b86ca1eb41fc405ba42e168402d80611f3d293e2d181f68f5b1f3c3d646418c8619043864a4d822e046482d468b8d161a242b94a2f8d2a28ba525d05d1c5d29262038fa2948f123c02f838880e71a3424d407180e600040384a458b521c32521cbf90b95197e52185d28293052432f4781a2e200a482d805504e5197e5a58acd0cbe2b9213ac1d104e9098e2ff90c90f02098a521c22b0b46172a51bc5651e7128d62b0805a937f26fc7808f2908c6379a03ec07d00a2015c1ef4a3380ae01f2518c7030c5528be09c8c0b1f56287468c4a298e021ac23e4c5c30b7a1b123c0c7c90f01012e0258ca4822b162422680e9230d043e01e8bf080070454001810e94330d6450c45d5805a309213ec27d0ba926be2f089ae933f16244cf41238306048a466c6911b150bae17588cc8f1b1a443c64a278bc23332512c03118a90fa636483e894471a548fa4a1d8b5a35ca50dc5df19e50ce619c90e28fb303a43ec4a13879a284a50cc5a50ae5151e0e28546942f1a843528f2c942b037c3184a098022006403f49e987620e9c77e49df8b3a16342e749b3a13e3a624cbc99708ae11646f64207840e26ca00dc013003601fa4eec0571425209e413905708b210fc70949cb8b1200dc8de46678b0a00d423190650ccd26fe4df8ded08ba37724dfc46108be3c1a4d9ce491e36080c749497b829a052c55047198b4e07ca312c71920ce1892483c90712f526be2d38d34841315f4024894a83ff07fc73482091ae907fe4d7820903fe36124d7cdaf04023a7a104c213041238aa4d5cd9d042e)) (q (ReplayFast.packedGroup 6 0x16541a8869f088218cc2688009000e0dfc3dd871d0f6e1fe43fe87610bd619821e3d1fb078e3e1c006800f23660e1a268c6330b2a15fc243869f083e1f543e9871f10264842263d1c70ed51306094874305d512d62788da4896711dc08f449d80961902234c5352199062e2b085590ba1035e31980e920c10346068818b01ad0f9e22a84531bd902be0578a2d140e0f9c50840af93fe02ba22ec54121a2131a225c3ad1f1d11161528e5286f30a2c7528ebf04a6292c1bc432b8aaa158433e412d865604b20b7c23d012205ba06ac28503ba02a42fe880b21660352218c2f90d1e1ada075c0eb12ed106e92d81ae881f15942ae85ca87b305b479982a11c010f5e2bd89a487ab157c2ab85cc87a715541c443978abe155c2e5427583a609d21c9cc0b143a288a1b4c5c905f61ada183c68f05b50b162c69030857b41443154197832e3282084c5350a6e042215dc4872311079e04681e1807e474a0cbcd4d04a6337a0cac90f12220a2c4864191881a29f4207412d85ce0a2c35f870f0cb606443c5882b05761b74096879f049a0c1a096c65b0d7e1c3c14582e7032220ac36e86df09c21a1440f86a70aee16bc3c582bd057600cc3c982c505d62f941018597032a04b43cb85f90c2e065c85b862b1459065e22a84fb021a22442da41918f221e6c44e418d866e40f20b5c68d0929044e339866b0ae504262d0838280cb0f8c2a485290a5e01945d340ed83860d1a032c0650226042425980ed0a522ec45cd84750a1e06340adca5f168e04144fb41098966112c08484b301da14a41f1815b083610845d8415b821212cc07680650a4e14a40ad81a507ae0f5432084310e02136c21088eb08ba2f620adc397021212cc032852907c607840ad87010e06190c0b580130aba23847c384b482d70d6c03285290ae6163c25a8b9a82b7149c032810902d60f8c0f0839706b606442b9858f02b50646009855d1f0e056a0b5c64509b6068c1b4864082b712cc29481e717350426259839281db04241f180ed02b605ac295852d095e150c2848a1e82b7056c0b5c1090d3210ec33c806482b714b429480ed0a56302421d815b02d62f742888a7716ba042c08f818d80ca31e41d9919718d505ae29585290a5a302436486f082b714ac294852d18121b2403283e30dd6056c5ee81e70b1e3d8a0adc15b0c8a106a084c4b301da14b42948a2101da12cc260852b0a5214b46048065031a29dc5ae81090322305461491c102d5064629684b30a5203b403284c1031a29dc0c883271ef9064636c852d096614a4076806509822d74084818d14ee14ac604843b032e19f4321864503222b543028bdd182217bc63c81851a19065e032852d0a520f8c2c7858b032e30441e98d2118f234348e081851a8e11146a543d38c3a186467041918a4e19020c6c52d0a522d742968529020e058c21d86550df206440c686f5023e05ac60a833307a505ae296852911e623d42958c090a4e1b245488a8b0e1a2dbc35582e518c903b60b5852b0a522f0c23480ec82d703b40cf83e31f3a03b4293806507b2190429483e3086212741ed835b11a605ac311445d86b601941f1845d0c451276380848d0a9910c60d4852707c61c3424e835907020f5429488d307f610c45cd449d893a13541ed43d981da06a438383d9093511762c781e783ce117225ac52703ce1c34268845d9a360ecc6a543d38a02438444b41e787620ed469041e18c1a0e041ef40ed81da044e29583e30896420c7d1845c81db10ec1f180ed07ba05ac1b5811301da0f8c1ee816b03ce01941d981e083cf0f8c1ef838107ba0d6c29388c309bd07861ee83df08760dac29381e11a2e123426a870c83c3149c320843b087a346c268870d0d1a19ea0b5c43b00ca14a41f1858f0b1618a4089816b1a3e18645e48543099627e426c8dc482d701942c781130b1614a41f183b303c22e6c30c8543099610fc6a241139a4210fc2288d470996352a076c0650a520f8c30283d302d6163c2c580ed0996150c5e48b9b03ce044c69041e78766186468f416b80ca0f8c1e986450e0e279c304860d0b3615ca076c0650b1e162c218816b01da344c68f861903cd03b60768ac91a6e325430c8a5a81db1ed43d487c30f9a03b41b28ca282d710c4032858b1a723544653816b19c910c6032858f096a34e41d28d2087a71c1c282849907a610c22cdc3e30bda420c84c883089bf0fec38683dd0d220e5c2b944b587520ecc6894065896601921f4c3e9023d112600790da873310843c69127092e1c0434981a31f0a15cc1cc84de80cb14bc2948ba7096a0194293852907c6166c1ae83930856234c2248623091a0e041fd870c8c4711241ed83df072e06a454085728b3714b4294859b177510c60d181a90862137a2cdc4b507c614142cd87070e060f4c8b284988b370f8c282838106b212d403285290b36234c1fd459b87c614142cd84930a4e1c322f6c52911a5166e1f1850507020d6425a80650a52126438086910a9a0f741cb88d30ae515360d283d509bd141624b849503521c1c1ef44d99f3a1a3471a44b5889612ce1f1854888bb2f1422e8b9888d30f8c0cf8f9c88bb0fd44be444b8a5614a45e1441b89ae136438190e887ff057c85643fb8d9a1b442b943f981720f7a021c04306e50e4e296852917750da638383d309390d862cf86910ae5) (ReplayFast.packedGroup 6 0x227c06184f507de104213ac89f06060a144e4827509820fb41f78858850b0c0c142889f0a0207440e989c904da21140cf914f108612c442d4501850a227c0ea81d103a645c441b826d0e0e1c0c0d28f71064a142c449888d11161404444450b913e0c0c8b887071ee2074c0e8826d033e142c8a78863096222da285c89f060607548b8870303a6074413681a5064a067c41b914f0a16382c42f450b83aa142c4818501117d142e0ea84b11102219c280c28b05063b5a260c0c303a2074c41b88e4860713d444f80c311c60a1444783ef11f217ec29781d503a2074c4e4917104da215413a87070e06029c0d2819f1ee20c9445988bb06820d2c8a7832710fa23f445681b70e2a1e5c1458ebb060613021f7c1d103a620da142c89f03a2074c41b889f01862724280828504ea21641f688e4850b075444f91710e06074c0e8826d034a0c943838f71139207ec00990751fda0fbc142884d10962124145879f1cb50fbe0ea8859117a22d444083ef115d140644f89c903f613d40e881d3002623e442a828504ea41d47f643ef8516019c6d0427589ea227c06183ef04ea21521f7c4f5113e030c1fb83ef11c509d61f588528187030c308827489eb227c4e481d121de074c41b826d033e454a276c13f0e91051e0db8067028d135e00a81390d2a1f7c31b808b0cfd128e17e808086430c8418e85e5222911e605c9192887b165c2be82030b6d10662c4857b1c9d0d6e01a835a87b70f9c6f3436384061d221aec03501d20d6e911836686b30d644f48f11074a3c021accf0f1e320eac77f4357802a1b3c3698754868f115c2208f488673114c228843d1e950bce276850109ea306213ec9351b5d055e34782dc824f3c9c2258f10823b0cfc38a85fb0fc1041e1f283da813b181431540279d4e38fc1268eec80470bb41798b4a803b10243164015804e0d5c00a835d0046041c08e87c708f6046c0118107013a04743e3872f003a1cf208ec107013a1cbc3e7401d813a0d641ae91330ada009c14a8339003a0b841a3401d820e0d641ae809d092e008c4f3870706b606a41f088c70e02135c09386810e5e44cc08e8883117223dc5a588c10372053c14582c70f2a314400e88a6823b041c1ac835d013a125c01189e70e0e0d6c0d483e1118e14bc38084d7024e1a0489984b10e2e219443d886110d20d04361828b17ca1e4c3f985ff0f85041e1ac835d013a125c0ce80230a8a1cbc0138357002a21fc47f84af0e4611ec08389012022046a083c02306ba0d5c04e8359092e06742a2887f0e5e23fc257872308f215b42ad8ce2813b008c3dc809d11ea4204011802706ae00541ae88a30f72027444385690ac6156c2b685b30046009c1ab801506ba239c08e810706c637f421e8dfa813b008c04e88a509450276011908111a9008e3da88cf0f6e235413e916702ae1ed44678023002a1e2c04e81630a16234446285150832231a13ec7b504fa233a20cc35b06ba10641c7873108b2381a3dacaf902c61ed439787d510dd1f3e25687ce8f9702e41f047c3803a2172398c35706b20d6c1ae87c284fb128c21d85130a0e231446888df11b214542f787cb071e231c3989135114209f442847d591aa12c446e47238e4623b23e7c4ab11051ed63da85158a2a232206ac06701a9128e251886e8f970d641ad835d0f95128e25188c88f973d6c2438f568f8f1c8c43a47c39e8e121c7a247b9919e1ede253886e8a2b145444247b590de1cbc25788dc8f5b08040fe8d8c8f3f083c0fe8d7a8f37084c2cd41a7834e1c323c8c58921fd0b6634782d88f1b061c7df478b804600548e6477f88fe1bac23d43698d1e0da23a1c2a310791cd67db836689031c0435a404f8b32013a1edc4e50f8d055e1ac835b0c0a100c1ed401d95f2211c0de80b70ada156c011856906ae0d74808874302ae453439a801d1efe453c1218677211a03247be818109011cd63a18157202215b42ad80230ad20d5c1ae86dd0cee1dfc19a8243211a06040648481890222ac39a477f837a0d2a3bec2d303ed1dee0df914e8ee706fc7f344a989522d2a3b1c12906824004885476182c614823a1c1871ef91cf62b6855b06ae0d7433b8478868f06fc19d83468e6b0d5c1ad835d137e3c547948f23097623a2399c3371b0640f2285c50b02ad1cc6308835906b6030c1f0472f8d1a279a0abc15721e11c8e25884a70e4623bc34688e68e47129c4f388e68e37030c7ca42db85f21a3c16d819d1fcd1c3e2aa85610b7a0af237ec65706951be6008800f02f2058226ac70d09aa1afa37ac48312291bc68d88b4a8dbb070c7f346cd807241da35fca6f086d1a9e4a783170dad1a1617f8f3a8ce742ac29046678bca0902122c5e5062a0912332c05722510f6602b837682db05b41ec44c5871a1312322c6450cf9042e52989b102162762330c5572385195e48b870c8c5303fc7d54625855611642cd4623884a185e09985108c1b191421b45f9933a267c73785771cd90fce5af83f312b917b6346869505fd17ae120823d0bca0c822e6cbdf014516d622187d88b37162485a457f9fa23b5a2a6c68d0d6d14ae05b82728a4f02e4302840707b91446346849889f317cc1f884f90c49000e83980028a0b1a548d444f19dba0a846f643d987b239c226fd0350b6d136e00b839c89b315842ac85ca89a300ec5f84009890e))))) (q (q (q (ReplayFast.packedGroup 6 0x492462287b5194a1a7c21e40ad805e05947e2403b854e0a7c63081a101e6012c14482bd032e061401d9019023634b421d847301ca33ec6438cf519de18cc2c380ac854f06840258289057a065c29a8537054e061401d8d2d09160e143af42a798c20a7e0d080f30a6e040c1d382511aa6465423f829f090e34bc15b8c92853f03cc0d083a7088614d45d6425181e61c24358825082cb1c9c0e640f38686012e15e819701e6012c0b282b1067d05960258d0f04a6333a025c0f302ca0a7c1d181a10096147c64e84430a6a14dc53a8c9d192632a4647879d0b0200d439a416581e60a2415e819702ca310461a8c3d05621edc6184165853e3294079804b04160a9c0b283a302060c042bb8ca882cb0a7c1538ca501e6012c105853d051215f418081030f7205942db87fd101a30dc15f825724690596298853502c90c06652839b0a7a14c429a8c610d16059426f42a7994a03cc025820b07360af40cb843b08ea11c4630868b0e5a1ecc40b8c8f0562342a14fc00501e61abc128c5310a6a1322079c0f3195a34441288ce881e70a7c07941cd805e011c100806e81e70a246768c8b056e31a407982bd039a065a14fc289057a065c15982b5190e316c07981cd83063f020d5c2252435068615e8197082e48f429f8794800b06840028d09035633f41598c8883570684644828919d6001468482b71f7a319a002c1a1051233ac0d587090c8e001402581db05ba3dd414982a719120c34662824d1a0d00160d0828919d60af40cb858b053e00142198a6c800b06842998535051233ac9048d05053e319c22180e9057a065c38287090a6e186c238915b19fe00d41538c8906ba354c68084871f8a1ea43ba871d0fa61e7420f8cb30aa2153c22e822706fe428c002825d039a282451541cd86020c340e68cc486bb162422182bd032e14c429987850ec20d7230dc1a1051233ac14f858b0c8e0af40cb867d08671bac153429f83420a2467582bd0f6e065a144c289053e0a7414d8cad07470af40cb833f8a6214cc630847524990a26144833f08660e8c19f451f857a465c0cb43a382060a241ba8343857a065c37585310a66061c290433f85121e5c63082bd032e147c1a1833f074632b2245c00d21d50e8e15e81970a7e327422082bd032e0614654853f193a14cc29b90191f8211cc00c8c8f0f6a324c24587210f5e2e947fe8c96867f0af40cb81850a3e14fc14482a3067e406421d84731a4a162401b8fc100321ed46978ad909150d0e1a182a3057a065c28f8ce90e121ac4652870b0a6214d46ab862b0c361f021a1c2bd032e14fc0e78c9d0c7e0af40cb851f0e121ac401f8cad194a1d6c0c2870b0a6214d464283a3186a046c00f8343193218bc30f87c08747087415e81970a7e32741aa853d0d3e16dc3fe875d074632a23cbc7b90f2e322a3dccc69057a065c23a85310a6649323dbc47501e6383a0d0c2e103420d32154c2a520c50a9e15487b718ce0a9c63447b785560ac467e42a99912316c1548c8a8f6b14d429b85a107151e7e01d811a8f2f1e5c688829b19f5000e01a80028f3b121c7e5479785460acc67647958a6614d41ba9209074e31da3c9c48717751e3631986350f1a32721d1c5d90bb6325c1d18c808f1b4894643478b894e2f023c2c13f028230fa3c0c78514e51d7e67a848719e1139e1c28c92867f35241518cf4857b0af42738531173502c619f80b10ebe42fa273c2bd09c214c429a8533225a1e0427387050ad51e065008a03095a2f522b5c6710dd9139e5f084a7141a139c50243a79a920adc64e437586ea31f462d82a318c50dd61ba8cfb054232b215ed233057a14c429b840b074d0af638582bd0c550e6e023804910810af63c085370a660af41cd907f0ad634ea3c0c3af0756488483f8d228ee300348f7475b8af215f465642bda4660af42b58d3b0756348a2b5c3b7075e34521d3c3a7076a0ebc69843a79a760e9c6a042bd8aae15ac2b3907f05791d663ce82b70eb51d563f8895103e91cf6157813d01ad125e074844d083d04460888133092d1cc62c586af14d91cbe34686b48e473b5c78f82a31c911c562018fa28e1f074411786af04551b4e6f68dd7054636fa362c58b0cf91a4602f8878812b02542f3824088bb076c81f85a3009506d60a681b508b9032e02480cb1eee4772088c49518161a4414a40018002001c08841378aca15742e8408b811604da2ddcfeb07fd13e60da84f8809f1dc402745b98b4607442c58fa50c821794285454b8b76152c2dc468b805a46aa344c5a51489005600a870e8227005408943fb802a0fea1ccc01507310d8600a8360857b005415e467f802a1e022ffc0151499054e00a815282a300540a845fb802a1f222d9c0150d15057600a815c8b4f00548ac4573802a3f7a2b7c015204915b600a90508ad300548134563802a40222adc0150d8904d600a81348a2b00547c24029802a00a2285c0150ae51336763895488a719342668438888b111471e434788a60d1a1a1c0390f190c3e1a1830e89ef1a2427b43d78b120f5a280c08d122d01960328cd8861f178418744f78ac2282a27ac4f71771082610b820889831fac4c943ef8b4e1d62181c56f0aba1abc33b428592e6392213ac55d0aca173a009d00f002500864408903096223e2009c02100263df404d40c3913e07440e98d3f04ea) (q (ReplayFast.packedGroup 6 0x2f7c24b8ff103d207b40ed80c70f6e127434b84850f7213d407e8491084206bc189816089eb19540fd832708f61bac4c380a3067a1484298868900560ffc8cf87a509ea1eec3dfc2a11aea39cc8918e7e8f77368c79e91231e6913d65288b47169a2d2427a8b3c8f7319e433d83370aae0f123dbc0c90b22245423f841f0d2e4114205848d1f291ed65a589d509622d5a11dc25d018608ec189850b035e11a409d47af8d560a7a39fc5f91cfe39cc6ba873f1cdd1e9e7b08db922463d623d2ce191abe448c701446388c611847a6479da10a24523cbcb67050625823cac47f104e2ed45d884b113e11e3614189d881971a8c6ae80cb0d811e164c18283179d1df618981ae8ef32d2414189568217294c08589f08c77017c31d40c5812203123bac1a302ba05ba3b0c51515251cfe39f88168ebf16ac3be44bb835e04d40c9441d897610723adc1f702a21c9e09a81ae8cff006433f41ad844e06b22eac17f02ee06ba1adcdbd1c7614f4717403b88b204fc2ea835b0f66001c01d4255827e095439380708e9b26141418bd0846f08dc1fe47358ffa10f2390c463056e166a0aac1f90326055488f470da22a157c046823d102208bc17b81f9001a3dfc041470b845e2af2384c9830962244a1c2c385223d1c16023859723b51bf601c8d3289af1d5c26b91a68c8b0d0c0fc44f1870a028a222c4f10889055e2c7846b0c8904c651582930262055a157c2ab055e394a366c2ab1c910b7607b813a82af055c16e859f0b9513c615b84f08d8f094c1248e36849f093c78646bf9c9a3acc1268f268d67161c01991e08d370234014428982260a2212fc24104be157c31685ce8d232abc55984a713750a1626e82848d130e4414a46578d920582328c357053d192e546827715cd0ace15882b31bd90fae5a48b3f07d62d1a320cfc3035518ee24990d48c370e8c88f45b9a0fe18c22d9cfe912623c4c1d28f048b331724835407d87f201f22c9c3610a491606186882e8ae7017402c81ae8ac706947fd8f730c120f7a2a8c0ff0ca247f229fc2170b3501362c4804c8a7b118c3d39015181d10ce30381c31e7602dc29e84330c5514f68458f3b201e181c1898093092e090c83586ad11e114de16982d1092e14d604981ae8a671a3c35945318ef243e228fc51f028a04fc6e0451f9ad605046ac447188e2407a002c0050d21139e00286cc89bf00142dc44db800a1a2226ac0051161131600284c4897f001426a449f800a1afa24bc0050cad122600286fc8837001420d416f800a05ba22ec0050d3511060028a42886700144a3438d800a0e3220fc00514dd105e0028640832700140c943ed800a41da1d3c00515150e8e00287f4873700145fc4391800a192a1c2c00522350dfe002857281fb001407e437b800a388a1bac00520bd0d7600286c68687001481f433f800a401a180c0050ac50af60028fa4857700147ed42a9800a3e62153c0051f250a7e002870c835f00140d7421f85c2087c28c8990851316cc35a410795562aa45418ab3153a041c5584251800a05c47cc41b5800a1a441c341ad80722fc20d5c055044e426a0d0c5610ab2173a0cbc5990eb9059638f8f90821b25a4084c49f095a27ca002c00513a20014298853524322d0a079c02f0402457a025c585055100ee396868a8017158433d400581e600ec002800b009601140868cad192630d425f8c5b005a04fc0848ca50a7a1d6c105869f206d0436005800504a20424079810c8097002c00280f3009609443da810d98de0adc697404b8a6a14dc273400b80960a240058fbd190d002e01d800500960af40cb901908e610ec0c2848b01e6002c62b8c4302ca161c01b8cc08017001402582bd032e0614245828900161ed47de8cf0801700ec00280f30a6214d43848ca50d62085c42090bb094900160d080f300960a240028cf51f7a1e52002c03b035a002c0d081b50356121c079804b057a065c29a85330f3a00140c28375021a0a7c024848906f50a7e0798c57056e30c20d5c0f3057a065c29885350e12329435882bb096e315c62182b708e630c2002c00b0f3a068401d81ad036a012c0028289057a065c14f9019091611cc67781ab19690a7e005879d034200ec0d681b5090e03cc1ba829f054d043600285330a6e043415b8c5d18e6136c0d5410d81e614cc29b810d09b634f2153c0f31a4a0adc636429f8b1a001429a89f314ba3e1c082800d035631720dac48701e614d41af843f036a11fc5d641b5887e00dc7e287a90fa61e74243804b057a065c0c2848b021a18cc20f80e51f8104360798005051233ec62b8cc3057606ac652400b835a012c15e81970e3a1ea40059019053e10ec8fb400b8f761f7439087bf0e5a1d3424381ad03920d4401d80f3057a14c429a8537054e31f462b80e9088604fc016810d0092002c20f841d1442283c0359023072218ec1f6871703690a9e15b8c60853f012c14482bd032e40642398fbd19dd06b60d080f300960af40cb8cad0f1a32742438441053e323c0d687bb0e42107c0748c5b08e640620d6c03b186a01240d08c9d090e0a24643804b000a1c2c0d6879d05760dfc63f8ca50b260b2c11281ab03e600643d28270853f00ec61a81a1193a121c1448c8701e632b43c6804b000a0af40cb8a250f521c743e9879d0576125c63f8ca518b606ac0c2848a82cb) (ReplayFast.packedGroup 6 0x10be01c8df107f339e47d7807b0fc60dea010c0cb01ba01e40109095045a10bc7e984c909ae032c06f824909ba3f4c06483f90a7910be06c80dd00721dd488a808d085d008606580d901be037403a80c900f237c417b85370492150c010833c8a87025c0c385430992235c0a940218196037c2a4802082bb03dc34440218196036406e8df101be01e406482f70a6e137412480390992182c010815d0a2a06ba305c0cb01be0324565853d9b6602ba29bc0d901ba00e40e985010eea4454046829f035e157c2b385150d2d139e36a8e38848f139c76182471cd1139e1298e30857300e473c84e6820f0e3405140cb820e01e406582b905fa08c2065c0cb019218aa260c193045d12ee17b91a7045d0a1e082828688f30c5411f4107819618c46f884bb02ea0a040c38409037a11e403c84c10c563cec19a87030c06286c84b8e7d020d1306117887307de18aa25dc4bb019618ac03c8c2f223e0b0c4cd84c10c9618bc49582c8820f241c08344bb819618ac8a880c884f704b413d897104f22bf213dc28304f6250a1adce8906b512767c1828304f6254a230c9cf050609ec48543999b8e48b20b3c167245a273c082902886b7259c13c8af482cf0a0c13d893882ab059c4fc40cb8196055417b8230819701e46f880cb00820d6c41188111cf208bc11891a7068a064c0e083750aaa028424e8373066a40441cc86d686b7032c0e1804100f237c41b790ed0aaa064c117836c84930a14865861d0c3e091c7674165800a0e22065c0791be2032c40881fb045e08c48d3870d05fa0d142668e17038207e41a182490dce0592124c0cb00f220440fd822f234e08c438682fd099a37c470b8345038207e42aa85610cee059616182c9005a17e46f880a123ca38340b183350522117c124816502da3d447aa869d08c107060068e790ae5032e065815580f20db207cc57303e1032e03c8df103f608bc8a891a7019203e419b9011234a135488f862f03f2157c2d5834306461b9c36485f90592117c1d080cb01b60f84205898f176609ec58240cb85860b2401683f9050a150c06583ea81f301e41179151019237c40e881fb0386070406d8155067a135404b809902ea061c0c081af032615cc2aa8561005219dc07c90b70f09055629880c900f2469c0e180c71be20c9c19a815506b6447c4c3862f0aaa157c2b085ab06860b0c16486890cee3f5418b802d074206bc1f0813b047612143ac87a686b714041898374838301e411791a722a203246f881fb0386031c27f812f01c60fe41c6819306ea04742aa8561058619dc2fc828509760cf426a86d70302070416483eb005a0d6c35144bb9be20c9c19a83110daa18bc051823b0056032a25ac281071a0582217c55f09750dd61a1819286b7432c15b887085870b0c1298d6486471ba414f411d833e0472140c0e101b606ba08ec9190abe064a03cc079209a0474303908b06b5047608e832300f204746f880b7211a34fc0e18f3b0e0e1c0c064860f1cfa1b741ba882d02ea122c164842f12560a043d2442f951a0a045a4442b80b207da061c335014101e608e80c307b237c4217842b019214dc03c80b704e612d43104079807201e213fc53d04fe0a0448f442f818604746f8842f066a02048c280b7048645342af90408a6f005c33f4533937a28f40828a8e885f030c04691f288570b6c2998fe70a6e0c340df86e70679030e0618df10a0210ac29b80c9085d14de7f382f91ba60e9a28cc3450a6d12d60e385371fa510ae061811d1be202dc0e186dd019209cc29b85188187030c2158269085f18ac08e832288571b1c061808d0691030e6f886c7215e43bc046811d04ba030c19380b703864154139914d132a06bc48381430c160cdc2b78ab513762ae451d87110be206c425a8ab10b7610ac217911f02751b1e08e82670c560c8c1328df10a0204740e186c7223e118a28ccfd30a311b1e19a8175078a06bc2af825a8a3314644b141e99cd207a46fc462f930e3f0229ec9090506270a231c34303ed0d6e53e840d0c5d04467e8811082cb0d9c3d9876d02ca091c2cd82a10d663b020b2c35b0a7a35dc74081651ce90d6e6b48e5902ca3972124c25304920d6c71944618e7e091c2cd8ec488bf118c230845f1eaa094c73844638d8e118c7af46cf8d9e142a33fc00d0cfd1ede2b38242823b41ac08e46a39aba1a8c7cb86c08f2f05140a08d5e8f0b040423f8515096d1d3607e818708f91a0626d8386823b0474340822d046207ac03d46fd8dfa09ba340c2fd1be2273408e8681066a40443c287970ef21d340968b7d050625aa3d2ca61020a27e20b2c049102e472c3d5828302c91e363c6890c8d03047405042c9985a0b2227ac25d0186183c30581131c0912768f2809f02760e320f6c5e3053d047608e89cd22a2032429581ed248e3cea0f4c2a11e61047611781eb03d207b46f8915101922f7c8468497093a39ac08e449d838602dc12e80c3066a054c1e285670d2d047611781eb016e070c8a880c9211a0dfc6f88bdf122e125c7f881e903da076c06381fb064e13d42028757130e028c344802b023a127434b87b9090a263c7c685310f4a1eec3df823b94a22d345a49237167d0476340859104760cf482584e10a26142424f8827176a2ecc5d18b9516ee04745d744f5845e07ac05b81c322a20324846837f1be2))) (q (q (ReplayFast.packedGroup 6 0x70413f900e85073b7c71f82571dd909fe3138501067e3cea13cc279142509ee90b8279a22606d20e0c409003a006c07080db038209e4125908b0c563cec17f84c9122a04e414090ed001a266c37987f684f307048b1801d08660f6480741c18812007400d818b0382092c8458279099204e434a8281127a43b416f800d213509e600e86848383007447880db01c210240e09115078a415431085a3149e096c1c2414382863c12120c01b12e9070604681d301b60384203890503820904006855f070d09be248847e84a7114c23f42478b3e1a5a0e0c08d23161d8427841919f96121426440c99bb60adc77c401da01e00742e48a150c6228c48358231045e038417d864522260dd200ec1910c6203240c8822f080e1d5c0708409003a422c264862b181605a488983ee832303240c8801d032b13fc097861b0b7232fc142801b149218b43408601049e3fac2d98b9307763abc789824d1c8d064679d85bf0b8a007420384090c4e41fc48a819106c206540c381810905065617b8987067a18bc34484e70f45064648a84c920222474317855b08d2142c2f48ffd0842143423d418991b6298a0a1c01b125d032650a80c384523cea013c01b004d007600e860720aa3cec112862a803b070c79d82f7185e44548c5801d0c5a157c2ab8335066e036c1b7862f06b901e60a081451ab5016e0d48f9b04e50086049902e803701e400d80211be2016c06183a31c2e0324164834505f20ae4161813f04fe416441b80bf149d03266f8801b00420234280833f04ce09a41a440c380b6008403c801b1be202041d186ad1c2e0be41ec82c920660b0c0a1813f003626dc13c890880b7032403c801b1be20e8c1a282b903122f7c90a805b04fe030c161813f0591030e01083d5003637c406183c480b7062453e80c917be37c41d18345004201e400d81910382293c3af8489209a016c3104191819218b40c4801b032106266f8801b01424554182407980f21dec0c440799be2006c8ab807882cf0c341498567078901e66f8801b00f203240108167044a09cc05d921504de43bc22f839708263db41e2830d066e0d843a0877882cf032403c801b0042059c11386fc82cf117c00d8079139a24841238df101922f7c90a853d02ce1e3413d83c50ace0a4c0f482531caa0654145828313d509ee00d81f9818637c20b3c01b13c20a0c4874079803637c403c845f0036059c230802105fa17046f8822b0a7a48547de801705b607e20b3c01b08be13346f884dd05ee0e6470b835b09d20b240b39011066a09ec24e44e99be2006c70b8399099a44548c585570ace0cd419b867702ce127432d84fc89bb006c22f8461003637c429e9215011a0b0c0a28246832343bc0c843a39d1a06221b6c9f50e2e13a2182c01b07460db4258830486db006c1b6445f803637c48ab80210b92032483f8df10312061c0c0901106c21bd21d1c01b122609e44e3436d92fe09e45854189803602820a1c20f0311032e10782051c4d006e6f880210196006c0a189c9016e06f404b81750132183c8a6414386da006c05b8f3b0042032c6f8911f07461b74527814304e50e8e0648bdf016e032417f8273211a0b4c24b436d9be2032c00d80b713924154845808d0042168c79d8f9b06da06f40ba809907461d6a1b6c01b1e7600843038df1211641542d180b70196447c28c81f68037032c00d836c87b302346178496826f0e6c7f2401b9e7600846f8861d003641fc06f8627058604dc35786ad04ee061c0c084830592117c65742778b7a170c48e865106020cf209bc01b1e76032c0108df1026e09dc04b817501320a0409a82fe84ef006c06580210316102426480db01c23cec6f8911f21360bfc09c8505127a06ba00dc61d019637c426e81c31492459c00d818102ea1a0c164813f05860dec1bb401b8c3a0084065862d22ce180439d861f00720f6450491850f3e006c2c982c90c9624ac13b89c71616129c583461f8c3a032c161864b0c3e18bc164461f827e248c495461d9e76032c0108df10a024454617833f11e1183e2d185730eb5050e0a18f3e8b0b44542ab825e83c7078c09740cb9be2032c0aac1810c5d032e06591510192008479d82250a5608a41cb911505860b2409f8154888316142c489371d050de62c586e708810d862c584170ced0c0e23f882713e1032e8a880c900423cec6f880cb030e45ac83f809902ea025c808862d09920a0428a83030de9032e8a880c9003a032c6f88f3b22a2032417b84d500420894295918b04520b842d7832705860b2409f89e5138e27444fd89db046a0de2065cdf1066e008479d81c30b8a16fc8a880c9044a14ac17b862d20fe036c4c3891d0d12128c1ae84c9019619841b0435d923a128c88a83130ace19840d7835d09221e52305c08f07c1150e360816d218235721aec50b0d2e0d74251833c811700fc0454115827a045229ec51f04a61e5c89f45378e0e1ad226bc6291f61134e2d08a8089470a7c23cc2bb0d9d032e27387a3122900860658021010237c4065803900420ddc06e90ed06f50fe63be816e8043032c6f8802100f300e41fc4055862e134c37c40218196285401080cb00f211e42518431203608b402a864488f345440104153812e054a124c5e508f1008606584d7004237c445480df00f214dc12491ea8a6f0cdc8c544d78196) (ReplayFast.packedGroup 6 0x1dbc32885ce84c7162c00d82e305da075c4ed81310b7a07bc1fd85fb04c504c62c58f3f0342173c0ff89f9057a168c2f882d913fa1b2c09842db88620dea131ce4d069a06fc4d641ff8b16173c2d181fe83df162c15e826305b506ae0768a8d1e76208c34889bb15661a3425682e50d6e2ab454c858b0cd6188c1c98fb1144607bc2b78a2b0946173a076c48101da258c27986f081db12040d580ec85e30bc455b41ab8992258c37881ab00460b8c17789e30c423ec47d58a230eae1604826448187ca12043768f3b0a5613a44ab89d1169a019c27e44e9803613a4295c72f0d21149e39784e289fb36c46d586db1b5d13ce00d84e983ae38fa266c9bb05ca2a621f2c53709020f941d382e887cb14dc24086b5074e1a34348837b85da0b8c4ed4377816e24621accd6b1b4e095c6d742e9966e27441748a8c852f03ec14b428380360a0a076c0ed20560282103cac119ed06ae26489630de20e4c06ec02305de1332057c3f507e2256a03ec2f309e606aa027c487009d015e04080df21060ddc02b80dd232a13a4029808101be007401c8bf100e645b4702869103ba01f4057820681bb020406f908301b902be0578f6907ca246a06ec37700ae014c27480730102006c06f80dd06f6447c0bb856306b20772274c08101ba0d3404080df0a920ddc02b84e8832b065474c44f982fa05d40d74427855e109c5a544f78aaa41ba15ac2b51b7d13c6153812085e32a3417889ba89d3188417f44e3968e27442538b4289bb1e3c07dc0fb01ee06ba157c2af1c7e376415b8eee899f2d2c54685b11691133617189e2893b0ac41508ed487ab177c2f1833f07a9124671f8dd905423b4a0f6c5df03d9122691589f0855f0abc6df82ad1bd90ad615a8e528437086c1068e7688d31b346f14461874e118a064c0c91c8107760ee8b9a86b70d6c73143ef8d1e0fba22fcde3056e3c7a229c5e50bc21eba1fbcb5312b20fdc5a8444f85721b4a1f2c3e51345111666a8fca8847108c1cf839d0da21eba21cd04d0ae21c6a219c55f0aae173a122c29f0a5609121f3c8fb1735094e129833e87b70f9c1ed845b1e51109e50b8eeb0d3e3bba210c56f04e510265548b9f0b622e72203c48308fe141c21c43fd9bd2393c1508ed887df0be43fd43bb80361afa127c01b049d04ae227812a874b006c499411d84ca04721d1c01b09f1092e00d824a87330e542b442598036096213cc64f04f10e564e48822870f06c43b143858f8a184a06bc44f01ad00262bc8008810b39147238e211c920214716438388fe120c2878438850f06c41434373876e3c621aecda9041e398a1adc2111e850d2610f896285bf294416f8a62862319d42b643058a2a12620bcc1790ce6120a16fca5714ca04b452a40cb8196366474a82011c99094e129848283bb07744f642c9a42e354c85342c38bf60cfa15cc103088909fe3f4829084f30c441494277812e026401440cb819636040fe8d7084c7191c2b6425f868607ca11bc505143a44ca0b2c4db02c905e6241847f02f2133c290421f843e36b20f1c94b1c8501c64128d92803b01c400e863080d300bc03441ab89c629ea07ec2a701fa11fa0cac01b213e38820c5c57d005e062a0c8c20b0e09062e10b8f96803b01c47e1801d0316181461789dd0329007600e801b1ca220fc0c8808f0846062a0c8c01d00e23f0c00d8615018e062c6178e451c8e38b4142807f875201fa095c02d0e79007600e808f03161814211401da0fe04ac2938d5300e23f0c00e8a1d0322006c06385b3046d062e038862c825706440d5818b025601c40ca412b907e01c400d8641232a3adc7868f051d3218b40f1812b1e25062e038818b1f86170c00e808d04bd06ae0c8807100363c720c8c07103163f0c00e80c703223e8c90b8017008a003451b85bd0706354c50e824d0b86006c31685851b0e06ac3008a191d0a13dc1008373084e3aaa0c8c24d032201c43168fc3185e06520c8c83f00e2006c30a80c7007219043168fc3185e093c74281ab050a06440958eae846f3c146ce8e990b12080492c407f87760ff403f89a68357006c142824b076a0ea47598eaf030e42220c8c37d077608da0c5d07f003a01c4131908b0356062c00d81911ca1078e1d280858bba02120c8c01d031609dc13188f100e2006c65f8e2d028638842ed83b30c5a070c1cd86051fd6391c042824f1aa625ba042c08507760e541be418b8316098c845801d0b4601c43aa418b83c60644131801d018e062c00d81431d3216244af804704022adc8e5843b0cba463479741e384c609040388263003a006c12580dd06ee078c1bd419184c6422c00e8071032206ae2d1875483231854131908b04ee06440d580c7049a006c7428143008e08044cc41ab84c609020c8c24d0036031c0d58e85028600dc1d9900d0f521eac38e87cd08020ff429c83b91aa60644127427784c601c41424263803a23c488a80711f85050e00d814283bb129c5cb41c18bca08fa0b6c5e5053d01c60e086dd03821a642048407003a006c30a80c701be03840b6906b0c56180c6178719048224cc125890704f2093c559854b0ffa201438e872b2312129c038416d84fe007483f84070382006c125908b0c4e0f8c79d86af0d5a09dc0c08175030e265c14086bf09062d040ae8b0516c62e8c5ca8aad02da07741d5826284ff)) (q (ReplayFast.packedGroup 6 0x54c13b84d7096d0af602090ed09a6261c2e6813b0e0e099c00d8495064a113c19e82bd08ca0f0a255c04101b6007485e840b09ae1a6c82644a78082134c11781eb01b60bdc0e181d1217a3e1c2ac881d09ae3f5c01484ab067908264cb84a7035626342cd82091df5135e3a68986832715542c88df50325135641385431681134e3818501211903f624185d50a2a03f21efc9a907be297a266c48d0b52192434b44c596b22d6c2f78b4e898304bc2604453969a2d242f78b3c883f0c34233427f84fe35fa049c09308a6090a1c4c4db07110f7626c918c877f0f741df42478646107c12343f387e62ab2220c441200910b62168f3e86332e542f98bb280171554005429781260c643db8296896b03ec25a44bf935e0a7a035c06b0062473a25ac26318761a22256c53108490e8e5548a8314762ad41d18ab284a71abc12943a38bfa0e8a255c08d1e6d09f65558ab5147609f455444a390321d2c92744259e0a166c72841fd87623c12038c071104a35b40fe8d7c87bb0f7466944198832390c2be8f02860b2d2c253869f0945007e00f84250609129e727859b1e05128e783859b1ca50446605811085370a6c6eb449d8f0204144c44493927e472a080cddb093a390204dc8230052040404d41ab8356364a1aec01b089d0d6e77f84591bc50836294852d0a5e2fb20ffc1ff041a0d7210dc49304360d6a249cf1b1c92085477244898e0e09c2240c6af20e109967248ef30562378a062c26501890546395800700dd04060a881008843186c3b84395872a108223dc337240904760d2811c802b159400a42698bc209a21a4c823003a224a13dc5a104f5094607084b4816314bc05840d38366034a0cdc19b04a101f6465807d069111d608c8117005111be24981ae87ff0ffc74d426984d2246215ec2bd0f69119e07d829086b33e0438d835886eb09e41858374886320a476b440d9bc63c7c72482b71bc63c7c6cb8e491d26161c09f80f287ff373c15b8e2087ef47f42b0920687eb421426443d78022439219cc33907ae39c42bc8e6c87e72ecc2d88bb48447088c02b43e9a34e0e6682683990eae155459c43e79ca63a6c1008d9e84ff08140fe8d6e84d746fc26a826b04fd0f962578b4e87bf12c453141b7836e3dac1fa83f112fd0e0e1cc8a1c81fb03f41c143dd843a08446b643bf9c863c0c10b8d928757246c1f383f112c90a7614e849d1c790e6e7e0886d01de03c41404399a09a1d5c1cc8a3504d90e4e11782fb03250dee3de831b9c923c6c10b8d96859f393479282171b31069e16682cf0636069c0d74359943a07c438c805907c10d5e7ba8fd108f506de7b78b9c81ab2b9c4e88b4912ae2cdc54681b701a90d36007918e863706bc18d829686730f5c2c3857d1ea50c7619c831c868f276c0338960863f27c4556806712f105668f1886b02b10c761a38f4f087e3d720acc31f063a19340ac434994fe13ac53c417f852630ec26a40af87ee02bc1f9417782fe05dc262401783e60d0c36581f303e203e41a180170032195a04ec631013a1032198c3cf036902f600281af036a02f401442f180320e22177c0910a690bb6273809507fd0ba62b6862c85cb0074411865108b907b60f683a08113022430542e39b2e392478d853f1dfd05b60b683c485b712c45e342198456008a106c20d043235ba089cc0b02250436086848885b3163402142bd969612ac25789d682bb00640ae407980f24072011cfd300450aee1d58f1284fb2ae48498ab084c703ec14a425b8c760f8210fc01d081903061ef80c1213507fe7248d9704263b920f7c39b0a1507a62c6904e8377007405041ab8b36359a0b0c0671315057600b81610ae501ae018806a829f17cc4f641318bc2179415e411384b6126a084c1d7007503b62b9909a81bb1aa418084170d89008e06e896301ba1bc406e81d70036008c71f40dd81da042406e843082130ba41bd84cc81bb03b41f280ed01ba0424089869113762acc17284ad153245ec556411381da037479d81128213274417484e3168e04247d541139046162c354865509c20b8c17689db13ee244c0988529037616f40f786bb0e06190c372835707f6142c4fe89e513ea07b41988713029e1b7c419882b0fda437c2a083bf014e0f8c1ee89ee81db03b4348868d0d6a03b44dd8ab3095a2ab400d80dd08ea4072076c0ed09e6149a076c0ed043d04262568467168103b600d8109003a057206ec11301ba0d22011c2f1004627ec17789d081bb044c076858b0ba216842e989630de207a431080dc8227044c0d5854d0d2106ae10f8113803606ac07686a9021200742de882303d21a4454689bb156612b455681130c460aec5158a9d1f6243f454c41e9803a006c0aece3f03ae2744834895682131aa42c58f3f0342173c2d185a102ba07fc1cd81e904c627dc4fc85f113fa19c436489f1125a0422131c5a11cc2147c13e91c104c61e4c732427d8b421aa42c584d302d604cc2378c2b0cfa12fc1f44263895a129c5de8bad0be219c43c541e983d2093412b82011d0e140474e41e986b2140413e415d8b16173c2d085a31e7e1a4454689bb15662ad42698a2302d612b40ae8aad0ce211bc55c85f103d106ae0d5826308620b6c174426381da06ac79d88230b161aa413189d105d2138c5a384ad09ae04e47d88fab07262d0446684d31456) (ReplayFast.packedGroup 6 0x3a620a2c1fb003607040238255028a36fa083d07f01fb092c0fd80d90172036c063822f05da03f40c383bb0eae0904142824f009245b400d841902860ec46a740fd81b209041d281fb003602dc0d4819f018e041c0de802b0082093c8918419028601248e584a101f905160fd801b0b1225240a28027044a26ca0e0c9991a9e1624728411984d204620cbc23d02da099c6064193847e10520bfc58702a30adc0a8416f84021a42079c58301e504be23589c481fb012407e411187522af2087c351032d00c6023820b006248e40c840f7812a05bc0e084b9041a0a7a043c01d05220c2c0bf80f70c6d01166df8deb04ae09340228dda8013002432a8086808b45d46e840099bd6163c0298dbf021e00246f386db07b61a7c2ae855702220ed41d78de31bc2010485e808f07423fac8fd847d08520ee46ef8029008a1fbc3eb410f83f6085c1018d5b021e373a088c58f00a61a7c6f585af0012379c36d8ba1025e2e7a004d0bd0b1e014c6f585590aaa16bc2328de50d3e04446f186310c322ad45e78b9d0d720bec0048b491bbe113c1c882f1052904462c7805308ca3794319869f087637ac2ba81930cc6113c1098ddf022200242438b968427163c2ba805308ca3794319843b0d3e064c33182af0192113c1aa8dbf039237ac2ac83c71bc217641098dcf0b2e1d7439a42138eae26d48fe9243079e04cc18682928327163c02984651bca18cc1aa869f1b7e07246f585750b5e206c40a87f90eda1c7c9008ddf078e37841a685d91ab6154c15691b704ae165c6ec8dd71bb6373c7ff81931c19054601986b3230e05443b540698556084c8c34007a30e001c03443918c2e482a15ac7690ff21dac01982b70c6616d415a421f843e1fc200fc011003d0836383820c84df0cdc86740c58d2609ba02cc05901890e1e1c9823081bb162c06e41bd897608c20a9c1bd02a50a76193829c848707146a1423f8c0a045a02dc23f0486016c17743818c0a0dd600e885686bb02dc1ca434d81be014201ec03d21890ce600e877086630cfc011407b83f6015a029c01b1bd9014603d91a300a2014c2ea432da2fe016402e85d485770edc15d41cd887a40d40e64281822210d210fc0b705010246048821e864702441348667067d0c16237829e85db055411840d7827e035a0a4c39102910b4e1698a3f14710b4e082896c84a31c041a18250856b18cc65b41778ee205dc050411584260aac08a42b3857e0bd2156c587005e0ab410981d8800704fc22c8002854f05f419884f88193032415982b484ff15cc52741258dca049212dccbf0ddd08de01c80df07d9066e09a819a843f245c134829e841b06a412d41b38366402a0f7c48313e1069e01f82a8830b006c0a6c6b9084d05260d38262824b105c0f741219c7a1eb4745411b84fe3fb208bc21f081503c602b80228163403c0588539007e070c0c08fbb1f7a047c15480f5016e1a44311823705fd02c60c290b7030a00fc08181c31382045c56e82f906962a6c19381290242047c08d82a91a5a290407880f50c46029c05b80b903622a1c561820d02922b7c399812515462b5c4bd86c3016105260d8832705f22a6c54a9147065a0e1c551814d05da2b5a090c1c303020d2a08bca95111e00fc0e1869905fe0b4c08b901102420d340a486791efe0a9c55180b7047a2a1c00d82351d710b4e34c81c302360aa469680f5016e08dc252428180ae038a0c2c03f0386403c0c282a901724064193801d0502141c289827c850300fc807818503860aa405b801d0745066e06d819b05010466333829e8117454433c808a822f045c08c81c30b4e066c04b87268187030c02b40818102008a149cfab093212248d3426f8702126a0d5c1ab1b35094616981f2848f15cc3af41e385a612fa0d5c13f1bd1060e0c0839a82ab4544045412f94521bb207ec06d206a4802045c12f002603f40aa862f0116025c0c1854709fe108423a891482ab04bc00980fd007e036c070839b033606bc04b851520261322097c15501fb403c0c9822503f600740e1915105ee0e5c07e9011066e0f1469f8247035604bc27f863704a106ae00e84d90526261c83f844108162454063843b03c6006c1e6844f0355091e00e84d9066e0a4c8088987038641fc063832504f6130c2208d612162127c26a40fd803a45441cb84d9081e070c83f824701fa04bc27f8fe11fe218dc48c825187560a1207ec0db060a026404b80fd1229091e84181c3003a454426c907f03f6036c131801b132e113c25641e3890611fc2868323048e09bc12841ab835624fc24981e2864b071405c840501c50c1648a883509910c0e00e89f907e227da16ec3d31f0d0a5e04690d684ef11fc08641938326070c8a882f71fe21524260822f09fe12ec2d584ee814b42442d280a483d70b340f542098a0a04e40f5c297035d064e0e1834b032608bc03085ad23fe070c25d80b705ee453c0e881fb09a612ac0f5835d02ce15442338263209a423423f8303104e3dfc23d8567003616ec50d920d093907ae00d89970609064e0e1834b05ee070c11781fb018e07ac0c9833906ea0d74104419383260dba0f5c2f7045e07ec0f5827701b6070c16e835d061603ec140811102750b7619c80c70413006c1044277845e07ac06d82f70386453c02090ed0502129c13b82bd82220b7213bc1d1057a)))) (q (q (ReplayFast.packedGroup 6 0x6c15c8195898a04fc6ce41859fa61ed400d82ae821719e405b80c300ae01dc7d382230309011605b8f3b201e0cdc0228655032a404400d900f066e3cec05b911f02aa26544c383f705722d02022d00f066e3cec05b819520220074085900f066e3cec02285f30332006c7974199a1a60f1409f824080a700746e280530036403c19b8f3b003a06641ee8de91bd60fcc2f980a6833302dc00e81911bd20fcc0aa819584462652029c6790cb2014a0c8c01d018605542e9416196820c7c6ae414585de245a095cd971e3e378c7248f170b0e04aa09bc26709bd01f603e8c0305e62ff427d8bfa8253006c72782571e550466380847882230dd41d54107826e1b9c24040e5949e444c13f40458676029c00d862f008a041c0728b3c820f011419d8987223e029c19b834507ee3f34148845d059a15641f7830f184e0e92022c33b014218bc4c3911f014e006c2d78111020e0fdc7e680b30ace14cc02241118b5e0cec1a28a8f16a602cc2d88b4b05f2118c2698016820f16bc19d80a10c5e447c05383370036113c373810705f219bc334846306ba02cc8c58a85153e14cc11a8dd0820f029c20440e587fa113c3738136814f27b411c81c306960cdc19390110222039405381b114b1029e17082f705fa070c0539011020e12bc40e8a66820f0b8417b82fd0386029c08386bd07c9041e17082f705fa070c053834b066e12bc08c881d1705029e094834106960cdc193901100362d2c5358b87036204140a5828b020e0b1c37d86f7131e0c2408f87a11bae0664053846681cb04a417e82e1028a03945a58a6b170e04140a5828b020e0b1c37b83090ca61e820a2c1b9036229a2072c0e5036212c45a88b8502330414145810705d5044617e82f716d604442588b688223070c257881d16c5041e194814b0d0d03f635b85c7051103d617086b481cb12c453440d98c0a45ba060c0c11b3a2edc2fa8b948183030428b80d91b3214240728325014103965d78b9517463ff41c78d9481b32e5485e80f51b2503065ca90bd1b26030406c80e501eb0edc6ce40e599f2366206ccbb1172a2ebc2728d9920221472060c01d0632367205ac30f04e60fe2004cde90012014a059c1fb00ae241a04ac43f0b3502163029119018101fe1da853b140e058455d40658d5e1d42024c0b7016601fc11e8049061a403a024c01d009201fc1bb80b701b202cc219806504560c8c0aa8567047a0694190907d0dd609ba032c01d00fe0ddc0248433035204741128065060e0e5a032c0b700fe02cc11e830d016e069403f80b30bd6047416b8118809301fc1bb855f016e025400d80b501b2036c059819f034a03d40248e491ca2391c7278619075201942f58085043e226408e408581b200743854065816602dc05a80f50466006c05c801d064e039412c822f0eee2a244938ac48093006c03681c9016602dc06c80b500fe03d41bb85d7012a08f411980db00ca02e400e80c7009230e46ce8d9b1b2e365412b861906a60ea46c8830d01ca36341178d7915122b142cb8fb9218e0ef43fe880510021e0c3ae87d1101218f431c84010bee1c4c37f406d8b0615f4795404980fe006c06c80db009203f4036804701ca3a62036c0db003601fc02480fd1e3a00bc05980b701b202d407a80c700da021439240fd816e02cc11e801b01b2036c063825701fa3bcc18680e51dae3a4c4af803105421c8c77f8de3030212ca07ec02f018e18640c880b3016e02d407a809500360074072822f02223a42072c3770abe02dc05986670172067c00e821f023a078c1184049816602dc06c80b500fe03d41bb855f0cce08f400d80b901b600747958f1b04ae3bd418680e50092011c7858e97071604740f18fb081eb07ec907890681cb3b64063894b13320ff41518f030302047c23b8f2c810b1f4c38e802f00fe0ddc2b385570abe175c05b809503a6006c05a80d90172036c0cf81a5018e085c036894b0e521cb440487b3100e021402085a701ca03d478991d71e1a0e2c24280fd087a3a6410f811d05da0e1c0978faa81fb155c34c869f1e5e465c09790d31e4e3c8421d841c81eb085c01783770ace155c2eb80b7012a006c05a80d90166031c12b86190322152c07a85f7076a0ea40518f11030e3bc207ac69900361b6432d867705da483c74d40858b660d9478286190bee152c36c865b0d3219dc783407f8036036405c80b701b6067c0638285048203f404283a501ea087c50e855f049e012403f802f042e062c03686190e4a1c748eb8feb1e2501fe07e80b701ea287412780db033e087c2af8285010a0e9400d80b90166031c7288e2d0c3201fc1cf8e4681eb036412080db050a02141d280fd0496006c00e80c7120e04540e58597008e041c7288e2d133218642bb8cbd0bb6050c44a834903221ff4020875d0b4e00b46df8fbd01ea38f431f8e4a820f011c2cb80c7005e15f4036895f0e4a1cb44068807186e16dc15f869905ce0bfc013408581fa036412080db050a006c05c80b70166067c0d2801d018e03b408a80470592093c0838085005e080403687250e3a0df4757824d1e2502167288e470752021208ac01b0329041e1cf83d5004503f606c824101b60a14125801b017202cc06381fb03c203f40838143028a16cc1d983b1073a39446f583bb0b12132c790844d022a472c0138047044a) (q (ReplayFast.packedGroup 6 0x1abc03f800d002200ac0078539068a15141f380711072115c022833100aa06bc09d8485019901161a2854501163832007c011001e003403f801703f6015c4838df100e61abc35683450036024c04c803f20fe265c02f80b5048a0f240cb83d9122e04ec19b825d02f2011202fc1fb00ae241c0d08263089e045412082011fee017c7284093882a01fe00b8df100e6006c2a4834503f6015c08d80e3015e075c6b38e5100fe38340654029866a0aa422740179be207ec0398345002e1c0c2319113020d005e04d81fb1be201cc1a28021002e00a402b801b012641ac1f5831b0822134c05b80ed053d024e13f8093067d026e0fd8df100e60d1403e802900ae006c53e809b03f6114c4d580e51b6d026e2a290110e661ba4858815d08c5008600b8f81004210e200bc10b2022005a049c1a503461c0c0a2827080e707ec078402983f6015c01181fb1be2006c1a28029066a01f404981a5021a01cc227409383f637c41a2827f020e01cc514407d84f20c2c083407383f637c41a28029066e042c19a8073020e134c05040738d561abc19b8335068a07ec02b801b062e057c14f84f50a460b3c2a2807c805337c41a281fb003609ac089901101f2113c08581fb0d5e015c8088df1068a09ac7c081d1003610e404981a5035202fc05b842b0176041c03986d70656143c44d82cf01c200a4214809a81c31abc0fd80570082108c1df82bb03b9024e08c805d0ae6024c070411983ee20b42af83c481f307ec00d8df1068a044c8088f8103a205cc0838573048e03e40fb86d702320cac89385ff083504660fd8df1068a006c0898173020e09fc514411384d6074419e80170226113c245811f149e1d7c91441138d560724334866f0add0436245844908c6245c416402186b20cdc010904d021707cc07c86a704bd00862f38021062a041a07ec635054a250207ac46309a607c2076c70104a21d7c006810a81c313e412540dd803a020206cc0c90c61027e782844b1df9025e2bc821702a101ae34f8033056e1acc8d787690a9e1fe48cc4065888e48ea029c58b05d1009e00d808b0e0e030c00e8027022e0f34029827500ca404404c80970a6214946ce8e9902de3942032c08b01b2009c08b861100a60f34032839b185e20e4061801d018e265c1d1807104823fdc49f806a80a7009c06c8052804f027c06c80e10116167406181170c2230bc06e8155004d03760fa80ed001a43b4125409f81b21c1c07a80d903223cea032c08b0186007437089df01ba019438789df022e182404f40dd818600744ef86e10e0e0372029c0c300a503760aa86b48117022c06cc01d00ca3cea045cf3b038a0d2c061859d080a071400e81550a8a022c216825d1e7e0684220801b0e0e031c193827b030e060c4c38997008a1b8c12184070a6209f40898d9d1ca23a640eb895e811700740e280c30dc2277c04586af02a9027e2ce87070dc203f480f408b8a8a11c429b4061951e17cc54b405f93a617cc4ec405180c2007408b805f00a242048d1405f802a1664030811706d2032400e808b045e017c0b4408ba2de0052030c0d90029017e196908122fd005600a801d10461dc48f2805f00c2022c2de85c320fe098419883fb022e008c38081ed01120f8404f81a9007e01cc129810c811718ac030c23f00bf00748f280a11fae100c44d90810102017c3138e050c1a018202fc01d01423f5c040908114e2100c04580610b7a170c19f805f0495018600a816b003a47943b8906b05f205da02fc01d10461c0408c816c802b007400a886d0406007400a85bd104605ec0b8805f036a0f3c01cc37f0381005600a80dd003a00e47eb8403109d00e600a80dd003a208c0c98117013a45bc1e785c320fe00e403086af05860cfc241847f07f6291c0cc4061843206ec030870108c1037606e801d23c9037685e801d10460ce410180c90b7a170c313921701ba09840fe829f0e2a0b9418083fb093e146c18e816084070ce4509862a807300e451941fd8e021a341c441bb8b86032410c86b509be0e0a064ca7d0b9224542e485c506de06ec80881fd0b9229f400e87710b8a06ec808801b1046092c04684750de20324536810083fb061c0c0828e83c7007411c41d5841e08146dd40ff83d61372052c6eb0dce078c2b58203074e191c33781d50ada15bc0fe80ff105e0a04052843683fb1bac37381e30ad6080c7d581fc8407078c37586e70ad6191c7e88d1d0a2207f611c90850219078e0f186470dd607f433d836f06ad07f637586750f3a08e20f1c23903c61bac1fa41e38c8e3eac07f8fcc83973b6c72882a11bd50726373829e8383060412541bd8036430a080c101053a0a6c6df41b983723c740fe8f26837306e477f83b51e0106e61d983728363430c779419f889e0b2c1574177827605da0ccc5d50a4106560ba82a680bf017c00c803f02e205ec05e41858af60d9a021c46d0085022e8f280a11136127a029c1550455011658281c313e202dc02980450116070c05b91510696134c7f3810b86963e9c87681078ae6118a045c1c3016e454402b834b09a63f9c79d8053003a003404c846304da265400d8167066e022c1698907020e113c0ca408b9ab637ac7fa820680a700fc278404593e2014c0228679016e070c085818501160bfc0cc826d003607ac10482b909522d520ccc01d0596) (ReplayFast.packedGroup 6 0x15f401b803b230d00de00a806f1bc604fc01b403b801e019201ac04b1e3e00a42c78ed706d6005421d80571c92003c78d806f1bc6365c1bd84ec802b005400cc04b1e3e4954014401583f6003c78d804b1e3e00a42c7806f1bc610ec2358f1701d200546cb813f006a3924118857d0e92461c76b82650c8e0b2c8fe80a504f2006453687af09ea05a201ac015001e08ba00ac04b1e3e48bc014400f8052003c8ca8d96801f00d40378de3001e3b940258f1f0052163c0318ecb002a191c11585a30a1600ec78b846b0b1e04bc0ab882f026202940ac403b801e3b940378e491bc6050422180e9008e01a201ac029232a008c007c02900963c7c17086af00760b1401a81e9001e00740428029037a0a147798059008213e40414035805246546cb806f1bc604fc724805d006900ee0378de3005246546cb813f1c92017411280359d2603cc78e402980de378c01480350076050402b82291dc900ee037835b1dfe01147728469005200ec72440459c9200d40258f1f00de0d6c77f8de3009a3b5c02a81b0806b00a4037835b1dfe378c72480351dae0a8401dc07b0b3500d603780451c923bfc1ad8de3006a3c6c0c287ab0e3e1ecc3b6802900963c7c1118e93016610f43f3869904ca0294142866122e900a60378de31dfe00d41ad804b1e3e365c09f80531e36205c2bd8e4905c60dec02287b3007602b402682650e5a058c7498ed7014a00a4165833d061a0fa2029c06f1bc6365c09f835b1dfe012c78f8e49015a01347498ed700a63b94234879a80a7191c0e8858b0d5e0894029904e809701bc6f18e49056e161c03a8eff00ee01e403f8d97023604fc025407f80f601e2025c04b13423b5c2a88f1680f301d477f806f1bc61c84724407780ea3bfc724806f1bc6116c77291c900de378c7728e4908b601d477f82b70f3601ec6cb407580ea01dc8ca8f1b0d3e015c0378de31c920adc5a5858708b607ec17d86b30ed20ad43fc8f1722f215fa03bc07500de19548ca814c80eb39242c3806f1bc60adc32a8d97027e01d477281ff097a1a844dc8769025600543cc82b31fa101d60378d970caa10340378de31c9201cc78d813f0066168c11280750d3207a403b82bf059610c203bcfc303e501d60378de3027e39242c382b70066116c06b8f170aa23b5c07384a322f101ce09f845b012d01be0de828503ce3bca032c1fb00bf015c1bd405d9c92040c02e845e805300a46cb4045843601146f1405d9c92040c13282a11dae01560528730808b3b9472486251dfd005676b829901ce040c0fd8d97027a392400a8eff0b120d6c8c34029a38a3c2200ac2e10462163400a8e930b4603247248d97027a00b476b829901ce07ec02282bf00aa12f48c3876b08b61cac78f91d11e1200a432f40559c92011e2c18f1c808b392409e802d053207ec022893b1e3901162c680c903f61da43cc82f50d32172a00aced70532039c0fd82c1008a365c016813d008e0054392806e808b3b5c16081db05320b8407381fb045a39240198cbb1e3e01148bb846b1e2e03ac3a391d4808b0b0414c80e702063bfc3c887650ed620343c4874b051a153c0f2835b02820002021cf3b0013007400485311152010c00d8223022243bc05c804507c6015402b807500ee070c14b84c9049643b40d781331f7637ac37887c5020a054c1ef40099152010c00d8223022243bc05c83e300aa030c02b80772022070c1a582f7014e0cdc0d380870146023c2d98f8722da002415c86f08087015c03b801d01be006c78e8043202214c202ac2fd00ad011618189ec808745041424039866e15c2008cf9b0021003e0218f9b007201140fd82270036003c71f8d8f1dde01e422d817e80733e6c021800f007206b401181fb00aa006c03c8e3f1b1e3bb47718033098e24ea021cf9b0086134401140438036089c0fd80391f36168c6c78e3f005e01742c68f8905b2010c00b8eef08e63b9c34c85871dd207648be806480bb38fc770859b08a201740918ee880bb38fc77380951dc100e601c8f9b033a0b5402e81a901f60af414883e9061a0a0a02ac58b019201742d185cb2302291c7d5802880733e6c01c80ef00a900e602e8f9b0352067402a80391f81015600d8490808b015c7cd8022806f015c6cb402b8abe155c00b4029a34e04dc1f440178ba203242e54015901a1e248f891108023032406e400f80363762006cdf100e60d140078545001a383406d8548801f07ec6f88057002e241c03986ad001e0034048801b0d5e0f9c1a2869900220cc413c812120fe01c422b80fd006e36fc0248e16802307ec02b8907034216744ef801107a2009c209401183f6015c48386af07ce01c422b834f10721a640088121039e18d401b8d671c4238b47288a250bb61ea43d88745021e077c722896f068d00467e88f79072209da006c00d001f005c0fd8057120e00443138549001d00460fd80150c59003e48386270702046a006c01703f6015c4838df100e6006c357834500fe0034007802b008a00a40138010806f18d401b87428053107c1f18027082643bc07b802901a900ae6f8801704e607ec02b890706620924039801b0d5e01fc1a2818300bd00460fd805707ce01c422b82411c1a385c7fb81ee801f00340fd8057002e3e2c483400d802e07ec02b890720fe1a6400d8df1002e01cc0fd8057120e))) (q (q (ReplayFast.packedGroup 6 0x3c340fd81cb1db61f9c3c3836300161d92001cdeb1e0a1164001400f845246547768e511e0a0094007401180661a943b3400f80963caa001cdeb00ae07ec0018eed0c4a3942001c05703f637ac1af8e51084a0ac40018ef6801b3c1472880291bd601540b18034801300240068056801300640018046800f404401a40038036000c003863107c6008c30a801500120bfa001c003000f00d40c39081001d000e01a803b000a001c0648187137e1104808817502fa058c2419081172a011402481b9079608dc02884f900222ab40608bb5176e01c41f380310cb6000a002d07f008200d40ba8187007605f485e836f22da11f42aa8005003e003c0119163008a181400e8384803f455401a4005800a0b74246848f003e00aa007c02f001d00de01783d6805700ac05e4035805e0282015c02f1045009e021803c80130034004401d871a42f41b7804508fa15545238088802b29f40178015001a014a00ac01d002a003474684c9037e302c7be8335145e41ac30383990056016a00ec773002b00740288014803b007401789f7001a2acc4bf8067004e1ce43a7802f12fe27dc0338a5f02b62d1c0a3832f031e00e200ec189005e1c24006801b099224544b190dd0de20cbc01a80d10e6e1d4c1e0801c806b00bc033836d208d009e00d80d0803b0b6c4fa400d83c600740fc804d004e42dc2709013064e0324318911d0c5618141f1906b001a007400d803505be00fc069814b124a2e045bf8b3b13ca141c2578036809b009c85b81872025009e00e80c90139003602880d8801301347e9800905f20bf40064009801224a2007c1b7004d002601780090036003c20a800980b22f147eb8a61216e144c5ce800917a101667c6804d80b22f2443b80c700990166017898080ab16240848002808b044408b801480133f4c17089f90a920f8c28180091302071c5a48333050e033c5e78067229e2ad201fc0a901562c0a01bcb77025a2d8a01ac9611306255c4b5812d130900a601d862e804339447978f2b00d637aa00bc03f1b6d004e01a8d9c80171c747f740078d5e162c00b859d00560114009805509ee00dc00390850141001e02286af0b16005c00384c9018a06741a5400780b2001c005801b0041002e02e86af0b16005c00584f7008a004c014405d822e0166357802b008a004c2c580170b3a13dc01b90b6808b1abc2c58045002d0156357858b002e404427b405385c20202006c00d1569013620a801480930124093404b818610ba024c2bb013d011e00e8fa8808b13dc2cf859d039100fe4d5821d042235d201dc1811ef9008e028863080330064011400f836e003a012c2150c49007e012801e8073006c0d940378b160492018c1d51fe900be0038f3a8053096c316866d0621009e20a800e8043104c7b6800e8033032411840099fa6001e01080070012009c00c82fe804f0024010808d0092001c17f8027181a289c28c4027804201240e18009000e0bfc0f5805701c6060c280801d0ba602340e9801b018e0c4c0c681af026a0b4409c80410166081c0b285f91b3a39440e58945129500260e1800700420124046801b003a0be4006834b016214040b380090346041c606818d151a081c0e54009816a13e488f80f4800f001c0e180490012038a003c2fd05ee008400d81c3003a001c2d7800902aa08bc08e80ff011a009c192901303c242dc19381870dd62084283823b0a62072a013c1c30696009c00385af001208bc01081c305ee0474046894d02aa03fc17e801b0a02060c24b841706861ee4014863b099a0c140ca831322da1dfc19e4029803a1bc40e581170f9600e429840278012055401080070b5e08bc17e84c9011a253417e82f72026140424b841706861a5a003c0df201e060c0aa80210386012407f808d05fa07ec00d80c7004e08bc1fe8e4f1bd2366c4a6806d082e1ee421d81ab000d009e00e80268043070c00e800904960124071802102aa0bdc17e818300520e94013c02706f20d82014c049038613740fd8241003616bc11783e9049e00a401789d1029e072a017c01b048216bc0638031005e01b48dc4031803641e2014c01d018e062c83c89f88043070c004804901c60084014801d0ba60e9412084090496060c00d80310be6492c6f54031803a2ad2014c01d0042174c1d280090482070c02480e30812092c0c1801b1356082c10b85f31c5a00c484682ff099e286c0148e4722da0eb40a14031849614c45868337046a2df2010c1c300120124071824b03060be40068241003a00dc0108325006212d403e8d3e80630be4006801b089e072c7f982068043002412081c30092038c17c800d0496060c01b801b018e045c01081150d2217b401d84dd0d5e45b40e583a5028617e4018403b889e1ac40138148806f006c00e89b900c200d609f8dea8053067c1ff401985ee015c00d801305f20bdc00e85d30386012404681eb01c600642678101007e066a00cc01b02523bd200ac01b001f0054007805f00963c7c014858f006a01bc01d8265014a29b434c801908d63c5c21d800f1e3639242be8037002a01146cb86651e12408c1109200808b012c78f80290b1e00d4037803b04ca0294536869908d23b940078f1b1c9215f46f18033006e005481c8f091ffe0734749403b80de378c0258f1f005200642358f1701d210ec0078f1b1c92) (ReplayFast.packedGroup 2 0x3caa005c013000737ac02b800f1e56000c0138f0d0b2a002c77680111ca1002e6f58057001e3cac00180271e1a07ec1118e511d3200cc00a81cb00161f9c3c384a1088900561118e991bd6015c00781fb0006009c7868021006e0dc43c78f21057e013a005cdeb1ca200cc1118e9900ae003c7958003004e)) (q (ReplayFast.packedGroup 1 0x415880051ded000600580031ca241fc00b8f2b1bd6367401687e70ed61d2c395800f1e5e1a2c0008455232e3c9a007ce51000636746f5907f00e6) (ReplayFast.packedGroup 0 0x1b0002001c0048530800300a40008003001a3672000ce511bd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24803 : (runProg 6 (evenMask 217) (s24803,get4 s24803 0) p24803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h70 h76 h82 h86 h88 h90 h96 h100 h102 h108 h118 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s24803 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,(R (R Z5022 u76 76) u102 102),Z973,Z973⟩,⟨(R Z2056 u36 36),Z5848,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u127 Z2834 127),Z7136,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4110 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1195 22),Z5190,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2187,(R Z6176 u82 82),Z2187,Z2187⟩,⟨Z3018,(R Z7291 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z455,Z4720,Z455,Z455⟩,⟨Z1447,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1447,Z1447⟩,⟨Z2367,Z6460,Z2367,Z2367⟩,⟨(R u127 Z3253 127),(R Z7527 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4865 u36 36) u100 100),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1808,(R (R Z5671 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2547 49),Z6775,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z995,(R Z5043 u76 76),Z995,Z995⟩,⟨Z2110,Z5871,Z2110,Z2110⟩,⟨Z2880,(R (R Z7174 u82 82) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R (R (R u70 Z297 70) u86 86) u102 102),(R (R Z4332 u36 36) u100 100),(R (R (R u70 Z297 70) u86 86) u102 102),(R (R (R u70 Z297 70) u86 86) u102 102)⟩,⟨Z1296,Z5253,Z1296,Z1296⟩,⟨(R u44 Z2245 44),(R Z6220 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3087 44),(R Z7368 u118 118),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4749 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1496 u95 95),Z5492,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2398 u102 102),(R Z6563 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3324,(R (R Z7555 u88 88) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),Z4902,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z5760 u36 36) u100 100) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2623 113),Z6811,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3886,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1072 u86 86),Z5069,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2139 44),Z5988,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2940 113),(R (R Z7204 u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4508,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,(R Z5284 u102 102),Z1343,Z1343⟩,⟨Z2312,(R Z6288 u118 118),Z2312,Z2312⟩,⟨(R u63 Z3136 63),Z7422,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4800,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,(R Z6648 u118 118),Z2478,Z2478⟩,⟨Z3405,(R Z7632 u118 118),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z788 79),(R Z4933 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1989,(R (R Z5778 u36 36) u100 100),Z1989,Z1989⟩,⟨Z2682,(R Z7041 u82 82),Z2682,Z2682⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4068 u76 76) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1153,(R (R Z5154 u36 36) u100 100),Z1153,Z1153⟩,⟨Z2155,(R Z6116 u88 88),Z2155,Z2155⟩,⟨Z2986,(R Z7229 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u70 Z394 70),(R Z4606 u102 102),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1394,Z5310,Z1394,Z1394⟩,⟨Z2348,(R Z6391 u88 88),Z2348,Z2348⟩,⟨Z3201,(R Z7502 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z669,(R (R Z4828 u36 36) u100 100),Z669,Z669⟩,⟨(R Z1733 u36 36),(R (R (R Z5608 u36 36) u100 100) u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2531 113),Z6747,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,(R Z7852 u118 118),Z3463,Z3463⟩⟩,⟨⟨Z938,(R Z4988 u76 76),Z938,Z938⟩,⟨Z2029,(R Z5806 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2739 113),(R Z7087 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3813,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z978,(R (R Z5026 u76 76) u102 102),Z978,Z978⟩,⟨Z2076,Z5853,Z2076,Z2076⟩,⟨(R u127 Z2846 127),Z7155,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4198 u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1235,Z5219,Z1235,Z1235⟩,⟨(R u44 Z2197 44),(R Z6188 u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3045 127),(R Z7305 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z475,(R Z4734 u76 76),Z475,Z475⟩,⟨Z1470,(R (R Z5468 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2377,Z6492,Z2377,Z2377⟩,⟨(R u127 Z3258 127),(R Z7532 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4871 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1815 u100 100),Z5683,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2551 49),Z6781,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,(R Z5049 u76 76),Z1016,Z1016⟩,⟨Z2116,Z5890,Z2116,Z2116⟩,⟨(R (R Z2906 u118 118) u128 128),(R Z7185 u82 82),(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1300,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1300,Z1300⟩,⟨(R u44 Z2252 44),(R (R Z6228 u82 82) u118 118),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3099,(R Z7400 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z518 15),Z4765,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1506,Z5501,Z1506,Z1506⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6579,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3353,(R Z7563 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1927,(R (R Z5765 u36 36) u100 100),Z1927,Z1927⟩,⟨(R u113 Z2634 113),Z6822,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3994 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1080 22),(R (R Z5092 u36 36) u100 100),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2143,Z6000,Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R (R Z7208 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z359,(R (R Z4564 u36 36) u100 100),Z359,Z359⟩,⟨Z1366,Z5294,Z1366,Z1366⟩,⟨Z2321,(R Z6343 u118 118),Z2321,Z2321⟩,⟨(R u127 Z3153 127),(R Z7466 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,Z4805,Z618,Z618⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R (R Z5548 u36 36) u90 90) u100 100),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6672,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3417,Z7755,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4957 u76 76) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2006,(R (R Z5783 u36 36) u100 100),Z2006,Z2006⟩,⟨Z2691,(R Z7050 u82 82),Z2691,Z2691⟩,Z3686⟩⟩,⟨⟨⟨Z162,(R Z4076 u76 76),Z162,Z162⟩,⟨Z1171,(R Z5161 u102 102),Z1171,Z1171⟩,⟨Z2169,Z6128,Z2169,Z2169⟩,⟨Z2992,(R (R Z7236 u82 82) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z4656,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,(R Z5424 u90 90),Z1402,Z1402⟩,⟨Z2352,(R Z6400 u88 88),Z2352,Z2352⟩,⟨Z3213,(R Z7508 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z694,Z4836,Z694,Z694⟩,⟨Z1737,(R Z5621 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2535 113),(R Z6751 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3493⟩,⟨⟨Z948,(R Z4998 u76 76),Z948,Z948⟩,⟨Z2034,(R Z5814 u102 102),Z2034,Z2034⟩,⟨(R Z2750 u118 118),(R Z7092 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,(R Z5032 u76 76),Z983,Z983⟩,⟨(R Z2080 u102 102),Z5857,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2852 127),(R Z7161 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4240,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1282 u90 90),(R Z5228 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2231,(R Z6199 u82 82),Z2231,Z2231⟩,⟨(R u127 Z3056 127),(R Z7312 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z483,(R Z4739 u76 76),Z483,Z483⟩,⟨Z1480,(R (R Z5472 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2384,Z6532,Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R Z7542 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4879,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1886,Z5705,Z1886,Z1886⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6795 u88 88),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5053 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2130,Z5960,Z2130,Z2130⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),(R Z7190 u82 82),(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4420 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1305,(R (R Z5272 u36 36) u100 100),Z1305,Z1305⟩,⟨(R u44 Z2261 44),Z6244,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7404 u88 88),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4774 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1518 22),Z5506,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6604,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3365,(R Z7576 u118 118),Z3365,Z3365⟩⟩,⟨⟨(R u15 Z759 15),(R Z4918 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1935,(R (R Z5770 u36 36) u100 100),Z1935,Z1935⟩,⟨Z2665,Z6828,Z2665,Z2665⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4012 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1087 22),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u44 Z2147 44),Z6016,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2958 113),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z376 u6 6),(R (R Z4572 u36 36) u100 100),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1375,Z5298,Z1375,Z1375⟩,⟨Z2329,(R Z6363 u88 88),Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R Z7488 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4811,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5555 u90 90) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6703 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,(R Z7766 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2013,(R (R Z5787 u36 36) u100 100),Z2013,Z2013⟩,⟨(R Z2697 u100 100),(R Z7068 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3694⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4086 u76 76) u102 102),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5175,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2179,Z6139,Z2179,Z2179⟩,⟨Z3003,(R Z7256 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z437 65),Z4672,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,(R (R Z5433 u36 36) u100 100),Z1410,Z1410⟩,⟨Z2358,Z6416,Z2358,Z2358⟩,⟨(R (R Z3227 u118 118) u128 128),(R Z7514 u88 88),(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩,⟨⟨(R u70 Z702 70),Z4846,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1762 u100 100),Z5647,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2539 113),(R Z6760 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3505⟩,⟨⟨Z964,(R (R (R Z5014 u36 36) u76 76) u100 100),Z964,Z964⟩,⟨Z2044,Z5826,Z2044,Z2044⟩,⟨(R u22 Z2768 22),Z7098,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z987,(R Z5037 u76 76),Z987,Z987⟩,⟨Z2084,Z5865,Z2084,Z2084⟩,⟨Z2871,(R Z7170 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u70 Z284 70),Z4248,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1291,(R (R Z5237 u36 36) u100 100),Z1291,Z1291⟩,⟨(R Z2238 u108 108),(R Z6208 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,(R (R Z7318 u88 88) u118 118),Z3071,Z3071⟩⟩,⟨⟨Z503,(R Z4744 u76 76),Z503,Z503⟩,⟨Z1490,(R Z5479 u102 102),Z1490,Z1490⟩,⟨Z2393,Z6548,Z2393,Z2393⟩,⟨(R u63 Z3272 63),(R Z7548 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4898,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1917,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1917,Z1917⟩,⟨(R u49 Z2610 49),(R Z6802 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3881,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1063,(R Z5059 u90 90),Z1063,Z1063⟩,⟨Z2135,(R Z5973 u88 88),Z2135,Z2135⟩,⟨(R u49 Z2927 49),(R Z7199 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4464,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1309,(R (R Z5276 u36 36) u100 100),Z1309,Z1309⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6264,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R (R Z3123 u108 108) u128 128),(R Z7410 u88 88),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z4781,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1536,(R Z5518 u90 90),Z1536,Z1536⟩,⟨Z2454,(R Z6623 u118 118),Z2454,Z2454⟩,⟨Z3394,(R Z7616 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4923 u76 76) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,(R (R Z5774 u36 36) u100 100),Z1977,Z1977⟩,⟨(R Z2672 u36 36),(R Z6883 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 (R Z1097 u6 6) 22),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u22 (R Z1097 u6 6) 22),(R u22 (R Z1097 u6 6) 22)⟩,⟨(R u44 Z2151 44),(R Z6103 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2977,(R Z7218 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4580 u36 36) u100 100),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1389 u95 95),Z5304,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2343,(R Z6375 u88 88),Z2343,Z2343⟩,⟨Z3177,(R Z7498 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4817 u90 90) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5569 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6731 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R Z7796 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z888,(R (R Z4976 u76 76) u90 90),Z888,Z888⟩,⟨Z2022,(R Z5798 u102 102),Z2022,Z2022⟩,⟨(R u49 Z2706 49),(R Z7083 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3704⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4100 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1185 22),Z5183,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R Z2183 u108 108),(R Z6163 u118 118),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3014 u90 90),(R (R Z7276 u82 82) u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4710,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1427 96),(R (R Z5444 u36 36) u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2363,(R Z6444 u118 118),Z2363,Z2363⟩,⟨(R u63 Z3239 63),(R Z7521 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z707,(R (R Z4861 u36 36) u100 100),Z707,Z707⟩,⟨(R Z1786 u36 36),(R (R Z5667 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2543 49),(R Z6765 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3534⟩,⟨⟨Z969,(R (R (R Z5018 u36 36) u76 76) u100 100),Z969,Z969⟩,⟨(R Z2051 u36 36),Z5840,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2806,(R Z7116 u118 118),Z2806,Z2806⟩,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,(R (R Z5023 u76 76) u102 102),Z974,Z974⟩,⟨Z2064,Z5849,Z2064,Z2064⟩,⟨(R u127 Z2837 127),(R Z7143 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4116 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1198 22),(R (R Z5212 u36 36) u100 100),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2188 u108 108),(R (R Z6179 u82 82) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,Z4722,Z459,Z459⟩,⟨Z1467,(R (R Z5465 u36 36) u100 100),Z1467,Z1467⟩,⟨Z2368,Z6468,Z2368,Z2368⟩,⟨(R u127 Z3254 127),(R Z7528 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4866 u36 36) u100 100),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1812 u100 100),(R Z5673 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2548 49),Z6776,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,(R Z5044 u76 76),Z1004,Z1004⟩,⟨Z2112,Z5872,Z2112,Z2112⟩,⟨Z2881,(R Z7178 u82 82),Z2881,Z2881⟩⟩,⟨⟨(R (R (R u70 Z298 70) u86 86) u102 102),Z4354,(R (R (R u70 Z298 70) u86 86) u102 102),(R (R (R u70 Z298 70) u86 86) u102 102)⟩,⟨Z1297,Z5254,Z1297,Z1297⟩,⟨(R u44 Z2246 44),(R Z6223 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u44 Z3088 44),Z7380,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4750 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1497 u95 95),Z5495,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2399 u102 102),(R Z6564 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3327,(R Z7556 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z747 79),Z4903,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R (R Z5761 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2624 113),(R Z6816 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3974 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u86 86),Z5070,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2140 44),Z5992,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2943 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1362,Z5288,Z1362,Z1362⟩,⟨Z2317,Z6292,Z2317,Z2317⟩,⟨(R u63 Z3140 63),(R Z7432 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u44 Z583 44),Z4801,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6660,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3408,Z7670,Z3408,Z3408⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4934 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1990,(R (R Z5779 u36 36) u100 100),Z1990,Z1990⟩,⟨Z2684,(R Z7043 u82 82),Z2684,Z2684⟩,Z3663⟩⟩,⟨⟨⟨Z141,(R Z4070 u76 76),Z141,Z141⟩,⟨Z1154,(R (R Z5155 u36 36) u100 100),Z1154,Z1154⟩,⟨Z2156,Z6120,Z2156,Z2156⟩,⟨Z2989,(R Z7231 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R Z404 u88 88),Z4634,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1396,Z5311,Z1396,Z1396⟩,⟨Z2349,(R Z6392 u88 88),Z2349,Z2349⟩,⟨Z3203,(R Z7503 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z671,Z4831,Z671,Z671⟩,⟨(R Z1734 u36 36),(R (R Z5610 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2532 113),(R Z6748 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3465⟩,⟨⟨Z940,(R Z4989 u76 76),Z940,Z940⟩,⟨Z2030,(R Z5811 u102 102),Z2030,Z2030⟩,⟨(R u113 Z2743 113),(R Z7088 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R (R Z5027 u76 76) u102 102),Z980,Z980⟩,⟨(R (R Z2077 u100 100) u102 102),Z5854,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),(R Z7156 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4202,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1236,Z5220,Z1236,Z1236⟩,⟨(R u44 Z2198 44),(R Z6192 u82 82),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3049 127),(R Z7307 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z478,(R Z4736 u76 76),Z478,Z478⟩,⟨Z1471,(R (R Z5469 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2378,Z6496,Z2378,Z2378⟩,⟨(R u127 Z3260 127),(R Z7536 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4872 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,Z5691,Z1817,Z1817⟩,⟨(R u113 Z2569 113),(R Z6791 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3563⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5050 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2121,(R Z5898 u88 88),Z2121,Z2121⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R Z7186 u82 82) u118 118),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4396 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1302,(R (R Z5269 u36 36) u100 100),Z1302,Z1302⟩,⟨(R u44 Z2254 44),(R Z6231 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3101,(R Z7401 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),Z4769,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1507,Z5503,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6587,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R (R Z7564 u88 88) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),(R Z4914 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1929,(R (R Z5766 u36 36) u100 100),Z1929,Z1929⟩,⟨(R u113 Z2635 113),Z6825,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3998,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1081 22),Z5098,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2144,Z6007,Z2144,Z2144⟩,⟨(R u113 Z2953 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z372,(R (R Z4565 u36 36) u100 100),Z372,Z372⟩,⟨Z1369,Z5295,Z1369,Z1369⟩,⟨Z2326,Z6347,Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R Z7472 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4806,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R (R Z5549 u36 36) u90 90) u100 100),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2509 49),(R Z6695 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,Z7758,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4958 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2007,(R (R Z5784 u36 36) u100 100),Z2007,Z2007⟩,⟨(R Z2694 u100 100),(R (R Z7051 u82 82) u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3689⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4081 u36 36) u76 76) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1174,(R Z5163 u102 102),Z1174,Z1174⟩,⟨Z2170,Z6131,Z2170,Z2170⟩,⟨Z2994,(R Z7250 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z426 1),Z4658,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R Z5425 u90 90),Z1404,Z1404⟩,⟨Z2354,Z6404,Z2354,Z2354⟩,⟨Z3222,(R Z7509 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4839 u36 36) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5623 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2536 113),(R Z6752 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3495⟩,⟨⟨Z949,(R Z4999 u76 76),Z949,Z949⟩,⟨Z2038,(R Z5816 u102 102),Z2038,Z2038⟩,⟨Z2755,(R (R Z7093 u88 88) u118 118),Z2755,Z2755⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,(R Z5033 u76 76),Z984,Z984⟩,⟨(R Z2081 u100 100),Z5858,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2855,Z7162,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z4242,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1283 u90 90),(R Z5229 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2235,(R Z6200 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3061 127),(R Z7313 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z484,(R (R (R Z4741 u36 36) u76 76) u100 100),Z484,Z484⟩,⟨Z1481,(R Z5473 u102 102),Z1481,Z1481⟩,⟨Z2386,Z6539,Z2386,Z2386⟩,⟨(R u63 Z3267 63),(R (R Z7544 u88 88) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4884,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1892,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1892,Z1892⟩,⟨Z2594,(R Z6796 u88 88),Z2594,Z2594⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5054 u76 76),Z1023,Z1023⟩,⟨Z2131,(R Z5963 u82 82),Z2131,Z2131⟩,⟨(R u49 Z2920 49),(R Z7192 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4454,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1306,(R (R Z5273 u36 36) u100 100),Z1306,Z1306⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6248,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3119 u128 128),(R Z7407 u88 88),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z4777,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1519,Z5507,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6608,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3368,Z7596,Z3368,Z3368⟩⟩,⟨⟨(R u15 Z760 15),(R Z4919 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1936,(R (R Z5771 u36 36) u100 100),Z1936,Z1936⟩,⟨(R Z2668 u36 36),Z6845,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1089 22),(R Z5112 u90 90),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u44 Z2148 44),(R Z6023 u118 118),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2961,(R (R Z7214 u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z377 u6 6),(R (R Z4574 u36 36) u100 100),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1376,Z5301,Z1376,Z1376⟩,⟨Z2331,(R Z6364 u88 88),Z2331,Z2331⟩,⟨(R u127 Z3165 127),(R Z7489 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4812,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5556 u90 90) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6704 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7767,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2015,(R (R Z5788 u36 36) u100 100),Z2015,Z2015⟩,⟨(R Z2698 u100 100),(R Z7080 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3697⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4088 u76 76) u102 102),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5176,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2180,Z6140,Z2180,Z2180⟩,⟨Z3005,(R (R Z7263 u82 82) u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z440 65),Z4678,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,Z5439,Z1414,Z1414⟩,⟨Z2360,Z6424,Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R Z7515 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z703,Z4847,Z703,Z703⟩,⟨(R Z1763 u102 102),Z5648,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2540 113),(R Z6761 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3510⟩,⟨⟨Z965,(R (R (R Z5015 u36 36) u76 76) u100 100),Z965,Z965⟩,⟨Z2045,Z5832,Z2045,Z2045⟩,⟨(R u22 Z2769 22),Z7100,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3849,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R Z5038 u76 76),Z988,Z988⟩,⟨Z2104,Z5866,Z2104,Z2104⟩,⟨Z2872,Z7171,Z2872,Z2872⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4314 u90 90),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1293,Z5243,Z1293,Z1293⟩,⟨(R Z2240 u108 108),(R Z6211 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3079 44),(R Z7319 u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4746 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1492,Z5484,Z1492,Z1492⟩,⟨(R Z2395 u102 102),Z6555,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3317,(R Z7549 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),Z4899,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1918 u102 102),(R (R (R Z5757 u36 36) u100 100) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2619,(R Z6803 u88 88),Z2619,Z2619⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,(R (R Z5063 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2136,(R Z5976 u88 88),Z2136,Z2136⟩,⟨(R u49 Z2929 49),(R Z7201 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4498,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1310,(R Z5281 u102 102),Z1310,Z1310⟩,⟨Z2300,Z6268,Z2300,Z2300⟩,⟨Z3124,Z7416,Z3124,Z3124⟩⟩,⟨⟨(R Z562 u76 76),Z4782,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u96 Z1542 96),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u44 Z2465 44),(R Z6624 u118 118),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3395,Z7617,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1978,(R (R Z5775 u36 36) u100 100),Z1978,Z1978⟩,⟨(R Z2673 u36 36),(R Z7037 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 (R Z1101 u6 6) 22),(R (R Z5150 u36 36) u100 100),(R u22 (R Z1101 u6 6) 22),(R u22 (R Z1101 u6 6) 22)⟩,⟨(R u44 Z2152 44),(R Z6104 u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2978,(R Z7220 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4582 u36 36) u100 100),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1390 u95 95),Z5307,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2344,(R Z6380 u88 88),Z2344,Z2344⟩,⟨Z3194,(R (R Z7499 u88 88) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),(R Z4822 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5571 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6734 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R Z7806 u118 118),Z3458,Z3458⟩⟩,⟨⟨Z917,(R (R (R Z4981 u36 36) u76 76) u100 100),Z917,Z917⟩,⟨Z2024,(R Z5802 u102 102),Z2024,Z2024⟩,⟨(R u49 Z2707 49),(R Z7084 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3726⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4104 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1186 22),Z5186,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2184 u108 108),(R Z6164 u118 118),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3015 u90 90),(R Z7277 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4712,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1429,Z5450,Z1429,Z1429⟩,⟨Z2364,Z6448,Z2364,Z2364⟩,⟨(R u63 Z3242 63),(R Z7522 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4862 u36 36) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1787 u36 36),(R (R Z5668 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2544 49),Z6766,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3536⟩,⟨⟨Z970,(R (R (R Z5019 u36 36) u76 76) u100 100),Z970,Z970⟩,⟨(R Z2052 u36 36),Z5843,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z2814 63),Z7131,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z976,(R (R Z5024 u76 76) u102 102),Z976,Z976⟩,⟨Z2065,Z5850,Z2065,Z2065⟩,⟨(R u127 Z2840 127),Z7144,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4152 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1201,(R Z5213 u102 102),Z1201,Z1201⟩,⟨Z2189,(R (R Z6180 u82 82) u88 88),Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R Z7293 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z471,Z4732,Z471,Z471⟩,⟨Z1468,(R (R Z5466 u36 36) u100 100),Z1468,Z1468⟩,⟨Z2369,Z6472,Z2369,Z2369⟩,⟨(R u127 Z3255 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z716,(R (R Z4867 u36 36) u100 100),Z716,Z716⟩,⟨(R Z1813 u100 100),(R Z5676 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2549 49),(R Z6777 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,(R Z5045 u76 76),Z1005,Z1005⟩,⟨Z2113,Z5874,Z2113,Z2113⟩,⟨Z2883,(R Z7181 u82 82),Z2883,Z2883⟩⟩,⟨⟨(R (R (R u70 Z299 70) u86 86) u102 102),Z4356,(R (R (R u70 Z299 70) u86 86) u102 102),(R (R (R u70 Z299 70) u86 86) u102 102)⟩,⟨Z1298,Z5255,Z1298,Z1298⟩,⟨(R u44 Z2248 44),(R Z6224 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3091 44),(R Z7398 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4753,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1499 u95 95),Z5497,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2400 u102 102),Z6568,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3351,(R Z7561 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),(R Z4904 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1925,(R (R Z5762 u36 36) u100 100),Z1925,Z1925⟩,⟨(R u113 Z2632 113),Z6817,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3982,Z88,Z88⟩,⟨Z1075,Z5071,Z1075,Z1075⟩,⟨Z2141,Z5996,Z2141,Z2141⟩,⟨(R u113 Z2946 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,(R (R (R Z4556 u36 36) u100 100) u102 102),Z349,Z349⟩,⟨Z1363,Z5289,Z1363,Z1363⟩,⟨Z2318,Z6304,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z7451 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4803 u36 36) u100 100),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u96 Z1644 96),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6663,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3410,Z7733,Z3410,Z3410⟩⟩,⟨⟨(R u79 Z793 79),(R Z4954 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2001,(R (R Z5780 u36 36) u100 100),Z2001,Z2001⟩,⟨Z2686,(R Z7044 u82 82),Z2686,Z2686⟩,Z3680⟩⟩,⟨⟨⟨Z147,(R Z4072 u76 76),Z147,Z147⟩,⟨Z1167,(R (R Z5156 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2167,Z6123,Z2167,Z2167⟩,⟨Z2990,(R Z7232 u82 82),Z2990,Z2990⟩⟩,⟨⟨Z406,Z4638,Z406,Z406⟩,⟨Z1397,Z5312,Z1397,Z1397⟩,⟨Z2350,(R (R Z6395 u88 88) u118 118),Z2350,Z2350⟩,⟨Z3209,(R Z7505 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z692 u6 6),Z4834,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1735 u36 36),(R (R Z5613 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2533 113),(R Z6749 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3488⟩,⟨⟨Z941,(R (R (R Z4992 u36 36) u76 76) u100 100),Z941,Z941⟩,⟨Z2032,(R Z5812 u102 102),Z2032,Z2032⟩,⟨(R u113 Z2744 113),(R Z7089 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z981,(R (R Z5028 u76 76) u102 102),Z981,Z981⟩,⟨(R (R Z2078 u100 100) u102 102),Z5855,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2849 127),Z7157,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4206,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1259,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1259,Z1259⟩,⟨Z2229,(R Z6195 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3050 127),(R Z7310 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z481,(R (R Z4737 u76 76) u90 90),Z481,Z481⟩,⟨Z1478,(R (R Z5470 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2380,(R Z6527 u118 118),Z2380,Z2380⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R Z7537 u88 88) u118 118),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4873 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1871,Z5702,Z1871,Z1871⟩,⟨(R u113 Z2570 113),(R Z6793 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5051 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2125,Z5906,Z2125,Z2125⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R Z7188 u82 82) u88 88),(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4406 u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1303,(R (R Z5270 u36 36) u100 100),Z1303,Z1303⟩,⟨(R u44 Z2255 44),(R Z6232 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3106,(R Z7402 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z524 15),(R Z4770 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1510,Z5504,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6596 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R Z7565 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z755 79),(R Z4916 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1930,(R (R Z5768 u36 36) u100 100),Z1930,Z1930⟩,⟨(R u113 Z2636 113),Z6826,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4002,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1083 22),Z5099,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2145,Z6008,Z2145,Z2145⟩,⟨(R u113 Z2955 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z374 u6 6),(R (R Z4566 u36 36) u100 100),(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1370,Z5296,Z1370,Z1370⟩,⟨Z2327,(R Z6352 u88 88),Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R Z7484 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4809,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R (R Z5550 u36 36) u90 90) u100 100),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2514 49),(R Z6696 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,(R Z7764 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4961 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2009,(R (R Z5785 u36 36) u100 100),Z2009,Z2009⟩,⟨Z2695,(R Z7052 u82 82),Z2695,Z2695⟩,Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5173,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2171,Z6132,Z2171,Z2171⟩,⟨Z2997,(R Z7254 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z429,Z4660,Z429,Z429⟩,⟨Z1408,(R Z5427 u90 90),Z1408,Z1408⟩,⟨Z2355,Z6408,Z2355,Z2355⟩,⟨(R (R Z3224 u118 118) u128 128),(R (R Z7510 u88 88) u118 118),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R Z696 u6 6),Z4842,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5636,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),(R Z6754 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3496⟩,⟨⟨Z950,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z950,Z950⟩,⟨Z2039,Z5824,Z2039,Z2039⟩,⟨(R u22 Z2757 22),(R Z7094 u88 88),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3843,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,(R Z5034 u76 76),Z985,Z985⟩,⟨(R (R Z2082 u100 100) u102 102),Z5859,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2859,(R Z7168 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z4243,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1285 u90 90),(R Z5231 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2236 u108 108),(R Z6203 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),(R Z7316 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z485,(R (R Z4742 u76 76) u102 102),Z485,Z485⟩,⟨Z1482,(R Z5477 u102 102),Z1482,Z1482⟩,⟨Z2387,Z6540,Z2387,Z2387⟩,⟨(R u63 Z3269 63),(R Z7545 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4886,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1894,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1894,Z1894⟩,⟨(R u49 Z2597 49),(R Z6798 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1025 22),(R Z5055 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2133,(R Z5964 u82 82),Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R Z7195 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4458,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1307,(R (R Z5274 u36 36) u100 100),Z1307,Z1307⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6256,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7408 u88 88),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z4778,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1529 96),Z5508,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6616,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3392,(R Z7603 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z762 15),(R Z4920 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1938,(R (R Z5772 u36 36) u100 100),Z1938,Z1938⟩,⟨(R Z2670 u36 36),Z6866,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1091 22),(R (R Z5117 u36 36) u100 100),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u44 Z2149 44),(R Z6024 u118 118),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2965,(R Z7215 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z378,(R (R Z4576 u36 36) u100 100),Z378,Z378⟩,⟨Z1381,Z5302,Z1381,Z1381⟩,⟨Z2338,(R Z6368 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R Z7490 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4813 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5566 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6711 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,(R Z7768 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4972 u76 76) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,(R Z5796 u102 102),Z2016,Z2016⟩,⟨(R Z2699 u100 100),Z7081,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3699⟩⟩,⟨⟨⟨Z173,(R Z4096 u76 76),Z173,Z173⟩,⟨(R Z1181 u95 95),Z5177,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2181,Z6147,Z2181,Z2181⟩,⟨Z3008,(R Z7264 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z441 65),Z4680,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1418,Z5440,Z1418,Z1418⟩,⟨Z2361,Z6428,Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R Z7519 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u70 Z705 70),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1765,Z5650,Z1765,Z1765⟩,⟨Z2541,(R (R Z6762 u82 82) u118 118),Z2541,Z2541⟩,Z3517⟩,⟨⟨Z966,(R (R (R Z5016 u36 36) u76 76) u100 100),Z966,Z966⟩,⟨Z2046,Z5835,Z2046,Z2046⟩,⟨(R u22 Z2773 22),Z7104,(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R Z5040 u76 76),Z989,Z989⟩,⟨Z2105,Z5869,Z2105,Z2105⟩,⟨Z2875,(R Z7172 u118 118),Z2875,Z2875⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R Z4316 u90 90),(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨Z1294,(R (R Z5248 u36 36) u100 100),Z1294,Z1294⟩,⟨Z2241,(R Z6212 u82 82),Z2241,Z2241⟩,⟨Z3082,Z7332,Z3082,Z3082⟩⟩,⟨⟨(R Z507 u76 76),(R Z4747 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1494 u95 95),Z5490,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2396 u102 102),Z6556,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3318,(R (R Z7550 u88 88) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),Z4900,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1919 u102 102),(R (R (R Z5758 u36 36) u100 100) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2621 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1070 u86 86),(R Z5064 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2137 44),Z5980,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u49 Z2930 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4502,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1311,(R Z5282 u102 102),Z1311,Z1311⟩,⟨Z2303,Z6272,Z2303,Z2303⟩,⟨(R u63 Z3127 63),Z7419,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,Z4783,Z579,Z579⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u44 Z2466 44),Z6628,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3397,(R Z7630 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4928 u76 76) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1980,(R (R Z5776 u36 36) u100 100),Z1980,Z1980⟩,⟨Z2678,(R Z7038 u82 82),Z2678,Z2678⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4064 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,(R (R Z5151 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2153,Z6108,Z2153,Z2153⟩,⟨Z2981,(R Z7224 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4584 u36 36) u100 100),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R Z1392 u95 95),Z5308,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2345,(R Z6387 u88 88),Z2345,Z2345⟩,⟨Z3199,(R Z7500 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z658 79),(R Z4823 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5573 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),Z6735,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,Z7839,Z3460,Z3460⟩⟩,⟨⟨Z922,(R (R Z4982 u76 76) u102 102),Z922,Z922⟩,⟨Z2027,(R Z5803 u102 102),Z2027,Z2027⟩,⟨(R u49 Z2719 49),(R Z7085 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3729⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4106 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1192,Z5187,Z1192,Z1192⟩,⟨(R Z2185 u108 108),Z6168,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3016 u90 90),(R (R Z7288 u82 82) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4714,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1438 96),Z5451,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2365,Z6452,Z2365,Z2365⟩,⟨(R u63 Z3244 63),(R Z7523 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z4863 u36 36) u100 100),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1788 u36 36),(R (R Z5669 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2545 49),Z6769,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3538⟩,⟨⟨Z971,(R (R (R Z5020 u36 36) u76 76) u100 100),Z971,Z971⟩,⟨(R Z2053 u36 36),Z5846,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z2815 63),Z7133,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z977,(R (R Z5025 u76 76) u102 102),Z977,Z977⟩,⟨Z2066,Z5851,Z2066,Z2066⟩,⟨(R u127 Z2841 127),Z7146,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z218 u6 6),Z4168,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R Z1207 u32 32),Z5218,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u44 Z2191 44),(R Z6184 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3037 63),Z7295,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,(R Z4733 u76 76),Z472,Z472⟩,⟨Z1469,(R (R Z5467 u36 36) u100 100),Z1469,Z1469⟩,⟨Z2375,(R Z6488 u118 118),Z2375,Z2375⟩,⟨(R u127 Z3257 127),(R Z7530 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4869 u102 102),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1814 u100 100),(R Z5678 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2550 49),(R Z6779 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,(R Z5047 u76 76),Z1006,Z1006⟩,⟨Z2115,(R Z5886 u82 82),Z2115,Z2115⟩,⟨Z2891,(R Z7184 u82 82),Z2891,Z2891⟩⟩,⟨⟨Z300,Z4364,Z300,Z300⟩,⟨Z1299,Z5256,Z1299,Z1299⟩,⟨(R u44 Z2249 44),(R (R Z6227 u82 82) u118 118),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3093,(R Z7399 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z512,Z4764,Z512,Z512⟩,⟨Z1500,Z5499,Z1500,Z1500⟩,⟨Z2401,Z6571,Z2401,Z2401⟩,⟨Z3352,(R (R Z7562 u88 88) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),(R Z4906 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1926,(R (R Z5764 u36 36) u100 100),Z1926,Z1926⟩,⟨(R u113 Z2633 113),Z6818,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1077 22),(R Z5088 u90 90),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2142,Z5999,Z2142,Z2142⟩,⟨(R u113 Z2947 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,(R (R Z4560 u36 36) u100 100),Z353,Z353⟩,⟨Z1364,Z5290,Z1364,Z1364⟩,⟨Z2319,Z6319,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z7459 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z586,(R Z4804 u102 102),Z586,Z586⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R Z2504 u128 128),(R Z6667 u118 118),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3412,Z7742,Z3412,Z3412⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2004,(R (R Z5781 u36 36) u100 100),Z2004,Z2004⟩,⟨Z2688,(R Z7046 u82 82),Z2688,Z2688⟩,Z3682⟩⟩,⟨⟨⟨Z158,(R Z4074 u76 76),Z158,Z158⟩,⟨Z1168,(R Z5158 u102 102),Z1168,Z1168⟩,⟨Z2168,Z6124,Z2168,Z2168⟩,⟨Z2991,(R Z7235 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z414 1),Z4652,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1398,Z1398⟩,⟨Z2351,(R Z6399 u88 88),Z2351,Z2351⟩,⟨Z3210,(R Z7506 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R Z693 u6 6),Z4835,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z1736 u36 36),(R (R Z5614 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2534 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3489⟩,⟨⟨Z943,(R (R Z4993 u76 76) u102 102),Z943,Z943⟩,⟨Z2033,(R Z5813 u102 102),Z2033,Z2033⟩,⟨(R u113 Z2745 113),(R Z7091 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z982,(R Z5030 u76 76),Z982,Z982⟩,⟨(R (R Z2079 u100 100) u102 102),Z5856,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2850 127),Z7159,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4238,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1274,(R (R Z5226 u90 90) u102 102),Z1274,Z1274⟩,⟨Z2230,(R Z6196 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3051 127),(R Z7311 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z482,(R Z4738 u76 76),Z482,Z482⟩,⟨Z1479,(R (R Z5471 u36 36) u100 100),Z1479,Z1479⟩,⟨Z2381,(R Z6528 u118 118),Z2381,Z2381⟩,⟨(R u63 Z3265 63),(R Z7539 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4876,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1873,Z5703,Z1873,Z1873⟩,⟨(R u113 Z2575 113),(R Z6794 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5052 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2128,Z5930,Z2128,Z2128⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z7189 u82 82),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4410 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1304,(R (R Z5271 u36 36) u100 100),Z1304,Z1304⟩,⟨(R u44 Z2258 44),(R Z6240 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3112,(R Z7403 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z531 15),Z4772,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1517 22),Z5505,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6600,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3363,(R (R Z7566 u88 88) u118 118),Z3363,Z3363⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4917 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1932,(R (R Z5769 u36 36) u100 100),Z1932,Z1932⟩,⟨Z2647,(R Z6827 u118 118),Z2647,Z2647⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4010 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1085 22),Z5100,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2146,Z6015,Z2146,Z2146⟩,⟨(R u113 Z2956 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z375 u6 6),(R (R Z4568 u36 36) u100 100),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1371,Z5297,Z1371,Z1371⟩,⟨Z2328,(R Z6360 u88 88),Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R Z7486 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4810,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5552 u90 90) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),Z6700,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,Z7765,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4963 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2010,(R (R Z5786 u36 36) u100 100),Z2010,Z2010⟩,⟨(R Z2696 u100 100),(R Z7054 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3691⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5174,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2172,Z6136,Z2172,Z2172⟩,⟨Z3002,(R (R Z7255 u82 82) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z434 65),Z4668,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,(R Z5428 u90 90),Z1409,Z1409⟩,⟨Z2356,Z6412,Z2356,Z2356⟩,⟨(R (R Z3225 u118 118) u128 128),(R Z7511 u88 88),(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨(R Z697 u6 6),Z4845,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5639,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2538 113),(R Z6757 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3498⟩,⟨⟨Z961,(R (R (R Z5013 u36 36) u76 76) u100 100),Z961,Z961⟩,⟨Z2040,Z5825,Z2040,Z2040⟩,⟨Z2767,Z7097,Z2767,Z2767⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,(R Z5036 u76 76),Z986,Z986⟩,⟨Z2083,Z5860,Z2083,Z2083⟩,⟨Z2860,Z7169,Z2860,Z2860⟩⟩,⟨⟨(R u70 Z275 70),Z4246,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1286 u90 90),(R Z5232 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2237 u108 108),(R Z6204 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,(R Z7317 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z492,(R Z4743 u76 76),Z492,Z492⟩,⟨Z1483,(R Z5478 u102 102),Z1483,Z1483⟩,⟨Z2390,Z6547,Z2390,Z2390⟩,⟨(R u63 Z3270 63),(R Z7546 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4887,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1911,(R (R (R Z5755 u36 36) u100 100) u102 102),Z1911,Z1911⟩,⟨(R u49 Z2598 49),(R Z6799 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1049,(R Z5056 u76 76),Z1049,Z1049⟩,⟨Z2134,Z5968,Z2134,Z2134⟩,⟨(R u49 Z2926 49),(R Z7198 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4462,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1308,(R (R Z5275 u36 36) u100 100),Z1308,Z1308⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6260,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R (R Z3122 u108 108) u128 128),(R (R Z7409 u88 88) u118 118),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z4780,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1530 96),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6619,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3393,Z7604,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z763 15),(R Z4922 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1941,(R (R Z5773 u36 36) u100 100),Z1941,Z1941⟩,⟨(R Z2671 u36 36),(R Z6881 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1094 22),(R (R Z5128 u36 36) u100 100),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u44 Z2150 44),Z6028,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2969,(R Z7217 u82 82),Z2969,Z2969⟩⟩,⟨⟨(R Z379 u6 6),(R (R Z4578 u36 36) u100 100),(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1382,Z5303,Z1382,Z1382⟩,⟨Z2342,(R Z6371 u88 88),Z2342,Z2342⟩,⟨Z3175,(R Z7494 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5568 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6712 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,(R Z7774 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u22 Z875 22),(R (R Z4975 u76 76) u90 90),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z2019,(R Z5797 u102 102),Z2019,Z2019⟩,⟨Z2700,(R Z7082 u88 88),Z2700,Z2700⟩,Z3703⟩⟩,⟨⟨⟨Z179,(R Z4098 u76 76),Z179,Z179⟩,⟨(R u22 Z1183 22),Z5179,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2182,Z6148,Z2182,Z2182⟩,⟨(R Z3013 u90 90),(R Z7275 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4704,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1425 96),Z5441,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2362,Z6436,Z2362,Z2362⟩,⟨(R u63 Z3237 63),(R (R Z7520 u88 88) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4860 u36 36) u100 100),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1783,(R (R Z5665 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2542 49),(R Z6763 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3527⟩,⟨⟨Z967,(R (R (R Z5017 u36 36) u76 76) u100 100),Z967,Z967⟩,⟨Z2050,Z5839,Z2050,Z2050⟩,⟨Z2774,(R Z7105 u118 118),Z2774,Z2774⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,(R Z5042 u76 76),Z990,Z990⟩,⟨Z2107,Z5870,Z2107,Z2107⟩,⟨Z2878,(R Z7173 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R (R (R u70 Z296 70) u86 86) u102 102),(R (R Z4330 u36 36) u100 100),(R (R (R u70 Z296 70) u86 86) u102 102),(R (R (R u70 Z296 70) u86 86) u102 102)⟩,⟨Z1295,(R Z5249 u102 102),Z1295,Z1295⟩,⟨(R u44 Z2243 44),(R Z6219 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3085 44),(R Z7341 u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4748 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1495 u95 95),Z5491,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2397,Z6559,Z2397,Z2397⟩,⟨Z3320,(R Z7551 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),Z4901,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1920 u102 102),(R (R (R Z5759 u36 36) u100 100) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2622 113),(R Z6805 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3885,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1071 u86 86),Z5066,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2138 44),Z5984,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2932 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4506,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R Z5283 u102 102),Z1341,Z1341⟩,⟨Z2304,Z6280,Z2304,Z2304⟩,⟨(R u63 Z3128 63),(R Z7421 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4799 u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u44 Z2467 44),Z6632,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3399,Z7631,Z3399,Z3399⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4930 u76 76),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1983,(R (R Z5777 u36 36) u100 100),Z1983,Z1983⟩,⟨Z2680,(R (R Z7039 u82 82) u88 88),Z2680,Z2680⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4066 u76 76) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,(R (R Z5153 u36 36) u100 100),Z1135,Z1135⟩,⟨Z2154,(R Z6115 u88 88),Z2154,Z2154⟩,⟨Z2984,(R (R Z7225 u82 82) u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4588 u36 36) u100 100),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1393 u95 95),Z5309,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2347,(R Z6388 u88 88),Z2347,Z2347⟩,⟨Z3200,(R Z7501 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),(R Z4825 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R Z5581 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2530 113),(R Z6746 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3462,(R Z7851 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z926,(R Z4987 u76 76),Z926,Z926⟩,⟨Z2028,(R Z5805 u102 102),Z2028,Z2028⟩,⟨(R u113 Z2738 113),(R Z7086 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4108 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1194 22),Z5189,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R Z2186 u108 108),(R Z6172 u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3017 u90 90),(R (R Z7290 u82 82) u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4716,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5452,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2366,Z6456,Z2366,Z2366⟩,⟨(R u63 Z3247 63),(R Z7524 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4864 u36 36) u100 100),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1789 u36 36),(R (R Z5670 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2546 49),Z6772,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3539⟩,⟨⟨Z972,(R (R Z5021 u76 76) u102 102),Z972,Z972⟩,⟨(R Z2055 u36 36),Z5847,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2826 63),(R Z7135 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24803 ok24803)
