import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s39311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260771) (lf 81371645739028) (lf 57349)) (node (lf 6509830173) (lf 13422133272) (lf 990907374527807570) (lf 6509830173)) (node (lf 1071978770998050958) (lf 963882482523619380) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946257) (lf 122607492825138) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1188963496839159814) (lf 13423370264) (lf 945846087204864036) (lf 1188963496839159814)) (node (lf 1466419) (lf 1117024657037197336) (lf 1466419) (lf 1466419)) (node (lf 5973401625) (lf 1008926169741606976) (lf 5973401625) (lf 5973401625)) (node (lf 140754200232120) (lf 1062964968028889170) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10035389081661512728588) (lf 981891933365026870) (lf 1062942977796407338) (lf 10035389081661512728588)) (node (lf 1515577) (lf 16643981356) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 9298140915524447191126) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 990866692597579784) (lf 8657838145) (lf 8657838145))) (node (node (lf 3959660571) (lf 85771570872336) (lf 108857020432452) (lf 3959660571)) (node (lf 118211393167559) (lf 138555109113976) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 122605479165972) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 8117540246923703418892) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1204359) (lf 3482023) (lf 6789149506826970382372) (lf 1204359)) (node (lf 1368227) (lf 100059853537304) (lf 1368227) (lf 1368227)) (node (lf 120410953375891) (lf 927853685638807606) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896947) (lf 122609640030276) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885902347) (lf 109964250284060) (lf 90167738957860) (lf 2885902347)) (node (lf 6863008549520194945170) (lf 109961632120860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1117015867454570696) (lf 1008919579651211342) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2072701) (lf 129757338304620) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 113263120769102) (lf 97863514849330) (lf 14161191059)) (node (lf 136351858475188) (lf 131953610063926) (lf 136351858475188) (lf 136351858475188)) (node (lf 106390194929471083827036192) (lf 1004396184519131144) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326211) (lf 738667310071709708) (lf 3326211) (lf 3326211))) (node (node (lf 10477894764999764770828) (lf 1134986279256424464) (lf 990907372917112900) (lf 10477894764999764770828)) (node (lf 13490503816) (lf 113254932676652) (lf 13490503816) (lf 13490503816)) (node (lf 7315742763) (lf 1062972117538930708) (lf 7315742763) (lf 7315742763)) (node (lf 3473729) (lf 8707601874500905631764) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 8707628904894762926116) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 119852807749656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7852417045) (lf 1080966172667019322) (lf 7852417045) (lf 7852417045)) (node (lf 8389566517) (lf 1004421477447696454) (lf 8389566517) (lf 8389566517))) (node (node (lf 80999653353768227677749252) (lf 1638563) (lf 828753598686363686) (lf 80999653353768227677749252)) (node (lf 11363716797751741530132) (lf 1134992876326354972) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138003407855771) (lf 1135043458961997944) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980484317) (lf 6567779555349635563528) (lf 16980484317) (lf 16980484317))) (node (node (lf 810733704834072708) (lf 123158994116704) (lf 7453376419664914595896) (lf 810733704834072708)) (node (lf 1126002723126591642) (lf 16912449600) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925349) (lf 747674510333100044) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 765688909446594572) (lf 3408153) (lf 3408153))) (node (node (lf 121506840682637) (lf 8265123208911926280208) (lf 990900775847329862) (lf 121506840682637)) (node (lf 129207314800843) (lf 119860458373164) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 972867685841567780) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195211) (lf 8707664924895688933396) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 878304191582781456) (lf 891802890871013412) (lf 4765048839)) (node (lf 59926403964965) (lf 131955086458904) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804250415315) (lf 138551887888448) (lf 135804250415315) (lf 135804250415315)) (node (lf 9150697582724241866934) (lf 122609103437898) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918820095354028164) (lf 16644333688) (lf 7969822195638356869162) (lf 918820095354028164)) (node (lf 93696104730989123407757334) (lf 8265123215508996046876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369885) (lf 1135030265090900064) (lf 8389369885) (lf 8389369885)) (node (lf 2056431) (lf 7969822176946659196936) (lf 2056431) (lf 2056431))) (node (node (lf 963870385950048390) (lf 1080983770423492698) (lf 101162855039032) (lf 963870385950048390)) (node (lf 1441222253865320480) (lf 123159127523406) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852597349) (lf 990868890211549196) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 76973599129612) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614215221262) (lf 12080021528) (lf 990907372917112912) (lf 86441664369572614215221262)) (node (lf 1062970472097464460) (lf 1117015860944044076) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135037413930598604) (lf 122606955561002) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3490135) (lf 972858889278619668) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548869) (lf 3211625) (lf 8707809040083765051412) (lf 548869)) (node (lf 4362346513) (lf 123151745122328) (lf 8707854113463434182744) (lf 4362346513)) (node (lf 62127843434513) (lf 9298086853637220974644) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084153425) (lf 1004413779926663224) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 79174032212100) (lf 117658683621400) (lf 1062939679261327396) (lf 79174032212100)) (node (lf 92484965266054652776169490) (lf 98966515908636) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8120967257) (lf 1135030259721961536) (lf 8120967257) (lf 8120967257)) (node (lf 8389615675) (lf 990910671653404760) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520417976457) (lf 109964250529850) (lf 7453313365971596410930) (lf 88520417976457)) (node (lf 35737953558553) (lf 13423247412) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 9150666042126304673878) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 6051198665889813790732) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361547) (lf 13422952464) (lf 111056043720772) (lf 10537361547)) (node (lf 118210990497927) (lf 1135006070465789996) (lf 118210990497927) (lf 118210990497927)) (node (lf 1108016365720617126) (lf 1004413777510744084) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375413) (lf 8707854071681992327180) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3277173) (lf 7969741127546529169444) (lf 1335435)) (node (lf 10773132750418740527108) (lf 981884780365135896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1089988771729391762) (lf 9298086854736732602422) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 122610311200836) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 981891931620196380) (lf 8707628905994274553894) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 1134992876326191132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 981902379933450326) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419804) (lf 6789032397843495747592) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161240211) (lf 119860190797914) (lf 990889782341763122) (lf 14161240211)) (node (lf 16644513972) (lf 13423296570) (lf 16644513972) (lf 16644513972)) (node (lf 1013431976714764448) (lf 945830694914506760) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178761) (lf 8707601870102859120652) (lf 3178761) (lf 3178761))) (node (node (lf 10478164980977407000588) (lf 918834389205827600) (lf 990910671452045380) (lf 10478164980977407000588)) (node (lf 58829979639883) (lf 136347495432236) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960235) (lf 765702102982148132) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 747678907372978196) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 8707664933691781955620) (lf 9463472261)) (node (lf 1035927981061849222) (lf 138546787123224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7852466245) (lf 1135019268766662714) (lf 7852466245) (lf 7852466245)) (node (lf 8121147447) (lf 1062972120894373958) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887652997285959254020) (lf 13825761358) (lf 91267250290726) (lf 9887652997285959254020)) (node (lf 12148170917) (lf 1008916278163537948) (lf 12148170917) (lf 12148170917)) (node (lf 9224371956933029609626) (lf 1117005970976735310) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 8117306057544056471560) (lf 1056879) (lf 1056879))) (node (node (lf 810733704834072708) (lf 963883583041880142) (lf 8117459206319666413624) (lf 810733704834072708)) (node (lf 16980025501) (lf 15034024032) (lf 16980025501) (lf 16980025501)) (node (lf 1925351) (lf 1004403881369075724) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 7305739392490930634764) (lf 3375389) (lf 3375389))) (node (node (lf 14832345237) (lf 85764859985944) (lf 945864781184254022) (lf 14832345237)) (node (lf 8043708269824413548682) (lf 138552156323884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788191944845590572) (lf 1062972118612672548) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440975) (lf 7453313349478921994260) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355786375) (lf 927848735286345744) (lf 972867685371641892) (lf 13355786375)) (node (lf 1351139264859291684) (lf 1117005965339246616) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 135804250415255) (lf 123158993305664) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306077753) (lf 120952655151184) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956875) (lf 13423108140) (lf 93463857627178) (lf 9731956875)) (node (lf 101717107859607) (lf 9298275991627431346204) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766861) (lf 8043744299713359953998) (lf 139103053766861) (lf 139103053766861)) (node (lf 1958111) (lf 828737106011947016) (lf 1958111) (lf 1958111))) (node (node (lf 48929945329673) (lf 1135030264486920288) (lf 8707809059874974351416) (lf 48929945329673)) (node (lf 614467) (lf 131955757547606) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1062972117002059788) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 7748542315054057996300) (lf 3162407) (lf 3162407))) (node (node (lf 1826977) (lf 1638424) (lf 118754235842640) (lf 1826977)) (node (lf 61028331806795) (lf 1135043453861691436) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584211047) (lf 1004418177033715754) (lf 7584211047) (lf 7584211047)) (node (lf 3490139) (lf 81371645640724) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3178861) (lf 8707836061681529323540) (lf 548875)) (node (lf 15100813469) (lf 819754091852234776) (lf 120954064535644) (lf 15100813469)) (node (lf 1513271052884099088) (lf 8855274924974350483510) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13577380161132323209296) (lf 108858027065412) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 109960827576454) (lf 123158389325848) (lf 945846089486581796) (lf 109960827576454)) (node (lf 100617462112403) (lf 13691486236) (lf 100617462112403) (lf 100617462112403)) (node (lf 12691900407449987498008) (lf 113263389507662) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16980599003) (lf 122610042962008) (lf 16980599003) (lf 16980599003))) (node (node (lf 720655664502898824) (lf 981891933633462330) (lf 8707691962986127622194) (lf 720655664502898824)) (node (lf 66524816023605) (lf 131953475846196) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 9150666044325327929434) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 666609716033650700) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 123154966773776) (lf 111058459639876) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 981884780365135916) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621357445551800420) (lf 1004418175557320724) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211577) (lf 6272631656766815633428) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 6789167521225479897124) (lf 7158066364012550996100)) (node (lf 98967120789636) (lf 1135007169977434136) (lf 98967120789636) (lf 98967120789636)) (node (lf 5973368901) (lf 9150566945342316298294) (lf 5973368901) (lf 5973368901)) (node (lf 1126035163082014898) (lf 129757338239044) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 11476885643) (lf 13087703092) (lf 828753595465138214) (lf 11476885643)) (node (lf 64325255864371) (lf 9150404801462079504412) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825607806998102042) (lf 1080983770759037018) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675347548) (lf 6567707497755597504520) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944596496403) (lf 123158725681248) (lf 909828284765208632) (lf 15944596496403)) (node (lf 12550824107) (lf 1638464) (lf 12550824107) (lf 12550824107)) (node (lf 843877) (lf 74773770788872) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 7969741114352389636108) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 1008885487811166224) (lf 120953259130948) (lf 121506572230805)) (node (lf 12175328519691862294538) (lf 117661166649388) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 891802892548751396) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 6789167512429386874900) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 7453313358275015016484) (lf 11074117765)) (node (lf 10994736873683535806474) (lf 119860189937688) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6241689621) (lf 9298167921729048674362) (lf 6241689621) (lf 6241689621)) (node (lf 16712130791) (lf 945866978798223434) (lf 16712130791) (lf 16712130791))) (node (node (lf 112710479093899) (lf 14631067738) (lf 1062940778772955174) (lf 112710479093899)) (node (lf 101716973625493) (lf 927853683893977116) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057755) (lf 1080981572004216918) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 747672309497905160) (lf 974959) (lf 974959))) (node (node (lf 5838675991) (lf 1135020368882270286) (lf 909828285167910968) (lf 5838675991)) (node (lf 16912957596) (lf 13826097230) (lf 16912957596) (lf 16912957596)) (node (lf 1990891) (lf 1004411577950584844) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 7969822179145682452492) (lf 3522845) (lf 3522845))) (node (node (lf 270359) (lf 112160655245336) (lf 111058459689034) (lf 270359)) (node (lf 130306960629963) (lf 1008923970718318636) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127639757) (lf 122606687125542) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244369) (lf 8117396136133673811988) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355901063) (lf 1135014318145765392) (lf 90167738662948) (lf 13355901063)) (node (lf 1400975) (lf 1080981565829988376) (lf 1400975) (lf 1400975)) (node (lf 9076798002144061571270) (lf 963883575726948416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 7785406544) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1171595) (lf 123158389325868) (lf 990885382684540970) (lf 1171595)) (node (lf 135801968418983) (lf 524332) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890863261) (lf 8265123242996786741326) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658067569) (lf 990866690986770440) (lf 8658067569) (lf 8658067569))) (node (node (lf 84626873552489231146975240) (lf 1135043458626453624) (lf 8707836081472738623544) (lf 84626873552489231146975240)) (node (lf 1728707) (lf 131956025983066) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1004392886789505044) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 972854491232206860) (lf 3162411) (lf 3162411))) (node (node (lf 1237135) (lf 14630469656) (lf 120954064437328) (lf 1237135)) (node (lf 61028197556295) (lf 927840484519837748) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194319) (lf 1062972119015325738) (lf 16175194319) (lf 16175194319)) (node (lf 3408225) (lf 891794097865015316) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 990873289667346452) (lf 1204357)) (node (lf 319523) (lf 963869282075574296) (lf 319523) (lf 319523)) (node (lf 6107619411) (lf 1080963973643763766) (lf 6107619411) (lf 6107619411)) (node (lf 140753663541484) (lf 5369266239) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1812045835) (lf 13087506460) (lf 972867687250853924) (lf 1812045835)) (node (lf 102816619585683) (lf 131951865233436) (lf 102816619585683) (lf 102816619585683)) (node (lf 136904298930377) (lf 131955087179888) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846250203) (lf 129749620686943) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 13423108160) (lf 97864320057394) (lf 5570453523)) (node (lf 11511308765289750364184) (lf 13423263798) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 106390194929471084095537232) (lf 630578720997998600) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3252619) (lf 666609718449569804) (lf 3252619) (lf 3252619))) (node (node (lf 8043618171440365453450) (lf 109960826814480) (lf 6979977284) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 1135007169977434156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1004423673115541524) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 738671708118220820) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 7748398213060121411620) (lf 2483101701)) (node (lf 1368103) (lf 13422297112) (lf 1368103) (lf 1368103)) (node (lf 7852499027) (lf 9150666024534118629430) (lf 7852499027) (lf 7852499027)) (node (lf 68727597867061) (lf 122608834707526) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1155085) (lf 524323) (lf 7969822193439333613606) (lf 1155085)) (node (lf 31339638464533) (lf 927827290380304412) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139083) (lf 1117015866312949856) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599005) (lf 7748299118475156291592) (lf 16980599005) (lf 16980599005))) (node (node (lf 3556974613) (lf 138551888207996) (lf 990893079265837112) (lf 3556974613)) (node (lf 16845856939) (lf 14630469696) (lf 16845856939) (lf 16845856939)) (node (lf 942187) (lf 666609717040283660) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 7305676342096147333132) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 1117004867438575632) (lf 129750157590596) (lf 88521223348365)) (node (lf 113813212455051) (lf 136352864600108) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224444023324234301610) (lf 90166329475108) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260743) (lf 765693308298412052) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006706695) (lf 10939924496) (lf 8117396144929766834212) (lf 1006706695)) (node (lf 15772115115) (lf 138551887888408) (lf 15772115115) (lf 15772115115)) (node (lf 103366625961301253300994070) (lf 119860189937728) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880247) (lf 111057654505546) (lf 16577880247) (lf 16577880247))) (node (node (lf 112710479093893) (lf 15033172035) (lf 801734199945347114) (lf 112710479093893)) (node (lf 31339772796967) (lf 1135019266753396764) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 1117012568046501978) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 8707628889501600137224) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 1117010368419266646) (lf 972878680488017976) (lf 14429642899)) (node (lf 516151) (lf 16107798640) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 945832893937762316) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 76971183210508) (lf 3490079) (lf 3490079))) (node (node (lf 221199) (lf 1080949679992307736) (lf 8707836091368343273546) (lf 221199)) (node (lf 129757137707210) (lf 1080983764853276716) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104127590605) (lf 972868785353195558) (lf 139104127590605) (lf 139104127590605)) (node (lf 3277139) (lf 891794094777991188) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271623) (lf 10939105304) (lf 891802893152731172) (lf 13745036271623)) (node (lf 16040419495) (lf 1135026961187029016) (lf 16040419495) (lf 16040419495)) (node (lf 9076798001593970114710) (lf 1135020364117164096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200477880) (lf 990907373118521426) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1695887) (lf 878304194132918326) (lf 8707809052178392956970) (lf 1695887)) (node (lf 1107986675685277862) (lf 14362001452) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1008927827197264028) (lf 9298167932724164952142) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8658034785) (lf 74774575972360) (lf 8658034785) (lf 8658034785))) (node (node (lf 84628054252200188107210760) (lf 819734300642705424) (lf 990893080876646456) (lf 84628054252200188107210760)) (node (lf 12027736550504854511682) (lf 136354475212896) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 1004400583371014164) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 76973599227916) (lf 3457325) (lf 3457325))) (node (node (lf 1318945) (lf 16912449560) (lf 8117540285406610391122) (lf 1318945)) (node (lf 131405532717255) (lf 927851486481334324) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 97862910869554) (lf 16040911055) (lf 16040911055)) (node (lf 3514795) (lf 972858889278717972) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 7969939277134040809492) (lf 90117)) (node (lf 2214797329) (lf 13690568728) (lf 115456506396754) (lf 2214797329)) (node (lf 1071978770998018190) (lf 1008918478797406260) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856913489) (lf 101159633674296) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1188963496839159812) (lf 13691543576) (lf 972867685371740196) (lf 1188963496839159812)) (node (lf 32439284441139) (lf 1135039055815114776) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769431) (lf 1080983764853276736) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 1062972121699680338) (lf 2056315) (lf 2056315))) (node (node (lf 10035389081661512728584) (lf 1008913531129298998) (lf 93466273841194) (lf 10035389081661512728584)) (node (lf 35737953558581) (lf 16912449580) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 8855446079352376918102) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 1062924286098735112) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 900805697044971536) (lf 945864778902454340) (lf 6107144219)) (node (lf 127007486189767) (lf 98960341893164) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 891794096455729172) (lf 16577781959) (lf 16577781959)) (node (lf 3277107) (lf 972854492306014220) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335431) (lf 3506545) (lf 747687702660694052) (lf 1335431)) (node (lf 1400995) (lf 109963377033240) (lf 1400995) (lf 1400995)) (node (lf 133605092909203) (lf 1008918478931623990) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332403) (lf 118753631862852) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033517067) (lf 112163273539612) (lf 1062939679798427684) (lf 5033517067)) (node (lf 8929061901273753084066) (lf 112160655376412) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136354476007624) (lf 1080977173689270350) (lf 136354476007624) (lf 136354476007624)) (node (lf 68727732084845) (lf 5460866824533992112136) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 113263121031246) (lf 97864320155698) (lf 12013723795)) (node (lf 136351858475188) (lf 136351656640566) (lf 136351858475188) (lf 136351858475188)) (node (lf 141302345474265) (lf 74773166587912) (lf 141302345474265) (lf 141302345474265)) (node (lf 3350935) (lf 7969732107153134878732) (lf 3350935) (lf 3350935))) (node (node (lf 85837127537679366701088780) (lf 810727102059282448) (lf 115455700910148) (lf 85837127537679366701088780)) (node (lf 118760746303624) (lf 119852807749676) (lf 118760746303624) (lf 118760746303624)) (node (lf 7449960491) (lf 81371645861908) (lf 7449960491) (lf 7449960491)) (node (lf 3506497) (lf 738671710534139924) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 765702104391434276) (lf 2483200005)) (node (lf 12282290311) (lf 123151745286168) (lf 12282290311) (lf 12282290311)) (node (lf 6241853509) (lf 981894682412531770) (lf 6241853509) (lf 6241853509)) (node (lf 112434676557187077582389300) (lf 990900776048754758) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9887580933094851559428) (lf 1638595) (lf 91264834371622) (lf 9887580933094851559428)) (node (lf 12416622771) (lf 112163609083932) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956933029675210) (lf 963883583645859918) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606910172) (lf 6789140484234552836104) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85771907383428) (lf 131955087138928) (lf 891813886658396216) (lf 85771907383428)) (node (lf 12550840477) (lf 1671368) (lf 12550840477) (lf 12550840477)) (node (lf 1990885) (lf 1004393985764278284) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 6789203536828359393292) (lf 3424537) (lf 3424537))) (node (node (lf 14832378013) (lf 9150593946049359642640) (lf 108858631127110) (lf 14832378013)) (node (lf 120410416439435) (lf 123158993305644) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 1004421475165995044) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 801722105317441556) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597689991) (lf 109962102702096) (lf 909817289648930852) (lf 9597689991)) (node (lf 59926403964941) (lf 136353133035544) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441748119) (lf 113263388508224) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 115455096930384) (lf 2039929) (lf 2039929))) (node (node (lf 918820095555379332) (lf 16644595832) (lf 828755796904312874) (lf 918820095555379332)) (node (lf 101717107957927) (lf 9298140883638609985564) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977997) (lf 1117024662674407536) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056415) (lf 8117396129536604045320) (lf 2056415) (lf 2056415))) (node (node (lf 31337759301641) (lf 1135026965952036954) (lf 7969939296925250109496) (lf 31337759301641)) (node (lf 1597507) (lf 136353267253326) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 76972794044428) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 7969885229540465754124) (lf 3260709) (lf 3260709))) (node (node (lf 1319067) (lf 12214255640) (lf 1062964968028782672) (lf 1319067)) (node (lf 129757137707148) (lf 1135030259721961516) (lf 129757137707148) (lf 129757137707148)) (node (lf 1135039063399366860) (lf 891806191083634730) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3293529) (lf 990873288056537108) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 90119) (lf 3228009) (lf 945837293393559572) (lf 90119)) (node (lf 6509830161) (lf 131948911886360) (lf 990910673062690904) (lf 6509830161)) (node (lf 62128917192721) (lf 8265105214304626065460) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323242088) (lf 101161445752888) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 900799099506311300) (lf 117660831105048) (lf 90167738761252) (lf 900799099506311300)) (node (lf 92487031301390908245950482) (lf 100066027552796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288921) (lf 1117024657037197376) (lf 6510288921) (lf 6510288921)) (node (lf 8255135803) (lf 118754235899992) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731940489) (lf 112163273785402) (lf 828760193340211250) (lf 9731940489)) (node (lf 66524816023607) (lf 13691682868) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 8855446081551400173658) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 6272559594774731063308) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550643867) (lf 13691387920) (lf 945866977925742660) (lf 12550643867)) (node (lf 127008023109831) (lf 837769590141796396) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 81370236452884) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359031) (lf 990868891620835340) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3309941) (lf 747687705076613156) (lf 1597579)) (node (lf 10773348923200854310916) (lf 1008906378532012056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1089990970752647314) (lf 8265105215404137693238) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315731) (lf 6980100164) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624254603) (lf 1008913529384468508) (lf 6789203551122010554406) (lf 13624254603)) (node (lf 1482805) (lf 819740898383806492) (lf 1482805) (lf 1482805)) (node (lf 104575551798932480008470554) (lf 1008923977697722454) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020102025499227619436) (lf 630578719991365640) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161436819) (lf 123158724870179) (lf 97864320352306) (lf 14161436819)) (node (lf 1531963) (lf 123157785346106) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005191840) (lf 972852292678778888) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211529) (lf 6272640659568023879692) (lf 3211529) (lf 3211529))) (node (node (lf 10478164982626875768844) (lf 9150404794865009737744) (lf 118754235842628) (lf 10478164982626875768844)) (node (lf 12175328519692063694914) (lf 138546787123244) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 1004400584444756004) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 7748380189865518874644) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 801730901410463780) (lf 10000343173)) (node (lf 1400875) (lf 13691846680) (lf 1400875) (lf 1400875)) (node (lf 5973254165) (lf 8043708259921224646714) (lf 5973254165) (lf 5973254165)) (node (lf 7986896983) (lf 108859436556358) (lf 7986896983) (lf 7986896983))) (node (node (lf 9887652997286160605188) (lf 13826023502) (lf 891803991053746214) (lf 9887652997286160605188)) (node (lf 12148170901) (lf 1080973872201596956) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956382669815962) (lf 1135020369486250062) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 8707601867903835865096) (lf 1056863) (lf 1056863))) (node (node (lf 98966516703364) (lf 981897981551394894) (lf 891813888269008952) (lf 98966516703364)) (node (lf 12483723420) (lf 16107765872) (lf 12483723420) (lf 12483723420)) (node (lf 1990887) (lf 76972189843468) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 7453313345080875483148) (lf 3391773) (lf 3391773))) (node (node (lf 14832345229) (lf 819740897712504856) (lf 990900777458040902) (lf 14832345229)) (node (lf 8634004080183119200394) (lf 1008919572671741996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314358828) (lf 90167738884132) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3490127) (lf 828743700665794580) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208351879) (lf 963877532305375248) (lf 990882084149559332) (lf 11208351879)) (node (lf 1351139264859291660) (lf 1135020364117164056) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 135804116164807) (lf 131955086458944) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305946681) (lf 122610311200848) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956871) (lf 13423370284) (lf 1062942977796112426) (lf 9731956871)) (node (lf 135802102669479) (lf 12080021548) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733389981) (lf 8265105228598277226574) (lf 121510733389981) (lf 121510733389981)) (node (lf 1153058960071049438) (lf 74772159954952) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 48932092846101) (lf 1117024657037197347) (lf 945857084602859576) (lf 48932092846101)) (node (lf 680003) (lf 136353804124246) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 76973599350796) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 7969903243938975268876) (lf 3211559) (lf 3211559))) (node (node (lf 1269911) (lf 1671192) (lf 1062968266563715152) (lf 1269911)) (node (lf 44535523139599) (lf 819754092523339828) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211023) (lf 972870984376451114) (lf 7584211023) (lf 7584211023)) (node (lf 3539291) (lf 891794095449096212) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 972858891157831700) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 98960341893144) (lf 129750157590632) (lf 15100813457)) (node (lf 12396716473473078771728) (lf 927841584031465526) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13577380161132188991568) (lf 122608834625604) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 109960827576452) (lf 136352529055768) (lf 8117540260117842952228) (lf 109960827576452)) (node (lf 133602945179827) (lf 113260167282716) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709622509769) (lf 117661436018774) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980598971) (lf 120953259155548) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 1008913531397734458) (lf 828760195756130354) (lf 1204243)) (node (lf 66524279119897) (lf 136351522422836) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843297) (lf 9298276025712291807322) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 7748299120674179547148) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 136349106503696) (lf 115454224498756) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 1008906378532012076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621361843598311524) (lf 972858889748545556) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3277113) (lf 6567779561946705330196) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3449251) (lf 765702101170208804) (lf 1089541)) (node (lf 125356406513826) (lf 927843783054671896) (lf 125356406513826) (lf 125356406513826)) (node (lf 7852466259) (lf 8855446061760190873654) (lf 7852466259) (lf 7852466259)) (node (lf 8121131123) (lf 7785406532) (lf 8121131123) (lf 8121131123))) (node (node (lf 13624369291) (lf 12215148598) (lf 7305739406784581795878) (lf 13624369291)) (node (lf 29140480991253) (lf 9297978754052024352796) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 1117012567778066522) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025498824900700) (lf 6789068426640514777096) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 29139004465171) (lf 131954818441328) (lf 101160439021624) (lf 29139004465171)) (node (lf 12550824091) (lf 1671232) (lf 12550824091) (lf 12550824091)) (node (lf 876645) (lf 1062972116733624328) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 8707610877302113878028) (lf 3195149) (lf 3195149))) (node (node (lf 10537361549) (lf 1116971880478670864) (lf 120954064437316) (lf 10537361549)) (node (lf 99740291233317385788735498) (lf 119860189937708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 1004411579561197604) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 765693305882492948) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 828752496758816804) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 123158724870168) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7852498965) (lf 13691846720) (lf 7852498965) (lf 7852498965)) (node (lf 16712130775) (lf 1004418179181199434) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321394720901) (lf 14631329882) (lf 91267250389030) (lf 86321394720901)) (node (lf 12148056213) (lf 963882480913006620) (lf 12148056213) (lf 12148056213)) (node (lf 53332555816989) (lf 1117010369023246422) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 747672312719130632) (lf 974943) (lf 974943))) (node (node (lf 5838659603) (lf 981902379597906006) (lf 7969903268128231079992) (lf 5838659603)) (node (lf 16912908444) (lf 14362968150) (lf 16912908444) (lf 16912908444)) (node (lf 1925315) (lf 909804096918732812) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 828739304229896204) (lf 3359007) (lf 3359007))) (node (node (lf 270351) (lf 927827290380009496) (lf 7969939306820854759498) (lf 270351)) (node (lf 121509793849485) (lf 1080981565829988396) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091621) (lf 891803992060379174) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293521) (lf 828743702276407316) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13356032135) (lf 107212852920344) (lf 7453376408669798318116) (lf 13356032135)) (node (lf 1958059) (lf 1117010363385823256) (lf 1958059) (lf 1958059)) (node (lf 8191327264458147414166) (lf 981897974504865856) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 14966227024) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13892706443) (lf 878304193998700596) (lf 93465468338218) (lf 13892706443)) (node (lf 135801968418967) (lf 1638444) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103322218653) (lf 9150566958536455831630) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 74773770567688) (lf 8658067553) (lf 8658067553))) (node (node (lf 84628054144109948558278664) (lf 702640708586242064) (lf 972878682367131704) (lf 84628054144109948558278664)) (node (lf 1459221259480481796) (lf 136354072559706) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676901) (lf 1004393986301149204) (lf 15906676901) (lf 15906676901)) (node (lf 3195179) (lf 990868890010124300) (lf 3195179) (lf 3195179))) (node (node (lf 1826967) (lf 15033171992) (lf 129749620686928) (lf 1826967)) (node (lf 43435743043599) (lf 1008905279020466228) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974511) (lf 122606955954218) (lf 1974511) (lf 1974511)) (node (lf 3440993) (lf 7748542319452104507412) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1062930883168501780) (lf 1335429)) (node (lf 352291) (lf 1008905279020367896) (lf 352291) (lf 352291)) (node (lf 63228026216531) (lf 1116992771199598646) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 6375997508) (lf 1990771) (lf 1990771))) (node (node (lf 2885787659) (lf 878301993364799516) (lf 8707854084876131860516) (lf 2885787659)) (node (lf 133603213631667) (lf 136349911810076) (lf 133603213631667) (lf 133603213631667)) (node (lf 123159866687688) (lf 136353133691000) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846250171) (lf 7785480287) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 13423370304) (lf 891810590539431986) (lf 10134659219)) (node (lf 11511308769138242387992) (lf 13691699254) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 106389051217826615441096736) (lf 1004379691844468744) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3285391) (lf 6789140486433576091660) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 112159850070032) (lf 129749620490308) (lf 1286173)) (node (lf 119310502125705) (lf 1008908577555300396) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 81370840555540) (lf 7449976939) (lf 7449976939)) (node (lf 3375425) (lf 7748371182666264117268) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 7969759141945038684196) (lf 4630585349)) (node (lf 56628540137479) (lf 13690732568) (lf 56628540137479) (lf 56628540137479)) (node (lf 6241804309) (lf 112162668806202) (lf 6241804309) (lf 6241804309)) (node (lf 8121131109) (lf 945864779774967878) (lf 8121131109) (lf 8121131109))) (node (node (lf 24740957888523) (lf 1335360) (lf 8117396146029278461990) (lf 24740957888523)) (node (lf 64325255864357) (lf 1008892084880932892) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733373595) (lf 1135030264822464608) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 8707529810309797806088) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3557007381) (lf 113263389466702) (lf 101162049634360) (lf 3557007381)) (node (lf 16845856923) (lf 15033172032) (lf 16845856923) (lf 16845856923)) (node (lf 942147) (lf 1004384090159480844) (lf 942147) (lf 942147)) (node (lf 3457297) (lf 765688907835981836) (lf 3457297) (lf 3457297))) (node (node (lf 10805813397) (lf 1135019265948090384) (lf 7748542346939895201862) (lf 10805813397)) (node (lf 129207314784459) (lf 138551887888428) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941613) (lf 122606553006116) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 6789203541226405904404) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 13087408144) (lf 828752498369429540) (lf 1543577607)) (node (lf 15771984011) (lf 113263388508184) (lf 15771984011) (lf 15771984011)) (node (lf 103367511432038939215151126) (lf 123158724870208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 1062960569982378058) (lf 16577781975) (lf 16577781975))) (node (node (lf 702640716170477700) (lf 15033983072) (lf 828755794488393770) (lf 702640716170477700)) (node (lf 65424767508531) (lf 8043708243428550230044) (lf 65424767508531) (lf 65424767508531)) (node (lf 8389402717) (lf 1135026966556016730) (lf 8389402717) (lf 8389402717)) (node (lf 2105583) (lf 801715508247674888) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 1135024766928781398) (lf 990893079265935416) (lf 12282159239)) (node (lf 1441187619047669792) (lf 16644669560) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8929278100447367282850) (lf 1004418175020449804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 945832893065232396) (lf 3522847) (lf 3522847))) (node (node (lf 778267) (lf 1116978477548142616) (lf 972888577971781706) (lf 778267)) (node (lf 120960038027404) (lf 1117012562409111596) (lf 120960038027404) (lf 120960038027404)) (node (lf 1135039063399416036) (lf 1062972118746890278) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359063) (lf 909808493555908628) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9739988966106397196292) (lf 13086588952) (lf 8707755005684329529380) (lf 9739988966106397196292)) (node (lf 130853293572238) (lf 1080987063388209176) (lf 130853293572238) (lf 130853293572238)) (node (lf 1777753) (lf 981902372551442496) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 1004423677276291154) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1187857) (lf 109964250497078) (lf 945849388021465130) (lf 1187857)) (node (lf 1107986675685277846) (lf 14630469676) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1135030266232520860) (lf 9150666037728258162766) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034753) (lf 8117513223126915891208) (lf 8658034753) (lf 8658034753))) (node (node (lf 84628054252200188107194376) (lf 79169132363792) (lf 1062950674377801784) (lf 84628054252200188107194376)) (node (lf 12027664488512300269574) (lf 138553498501216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 828743699524943892) (lf 7047274535) (lf 7047274535)) (node (lf 3506477) (lf 7969939272735994298380) (lf 3506477) (lf 3506477))) (node (node (lf 2214830105) (lf 98959536521240) (lf 8707836095766389784658) (lf 2214830105)) (node (lf 113813078204559) (lf 1008916279774150708) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958119) (lf 1062972119552196658) (lf 1958119) (lf 1958119)) (node (lf 3539297) (lf 990873288056635412) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 8117513229723985657876) (lf 155653)) (node (lf 4362346521) (lf 113254932512792) (lf 1062964968565866578) (lf 4362346521)) (node (lf 62128917192783) (lf 1080976072835465268) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186217) (lf 101161445654584) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 110510650499207) (lf 13691805720) (lf 990882084149657636) (lf 110510650499207)) (node (lf 30240126951443) (lf 1135043453861691416) (lf 30240126951443) (lf 30240126951443)) (node (lf 53332287348761) (lf 1080987063388209216) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615723) (lf 115456506216511) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731956877) (lf 1080971125167358006) (lf 828760192534904882) (lf 9731956877)) (node (lf 31339772813337) (lf 100067638165556) (lf 31339772813337) (lf 31339772813337)) (node (lf 778331) (lf 9150593984532266614870) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 74774576168968) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107389979) (lf 98965710602256) (lf 990900775847247940) (lf 6107389979)) (node (lf 113812943986823) (lf 981883680853491756) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781927) (lf 1004411578487455764) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 8707836057283482812428) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597575) (lf 3539313) (lf 7305658340891777351716) (lf 1597575)) (node (lf 1466531) (lf 112162400288792) (lf 1466531) (lf 1466531)) (node (lf 1089990970954113218) (lf 1080976072969682998) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 122610042732612) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 927848736091652124) (lf 6789167522324991524902) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 981870486713892892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794139) (lf 1117005970708299854) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 6051162634893771505672) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161207443) (lf 117661167542358) (lf 945853786067976242) (lf 14161207443)) (node (lf 136351858475188) (lf 138550679928886) (lf 136351858475188) (lf 136351858475188)) (node (lf 123709890961569) (lf 122604673859592) (lf 123709890961569) (lf 123709890961569)) (node (lf 3449251) (lf 8117306059743079727116) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626875818004) (lf 9297969740255699828752) (lf 1062964968028782660) (lf 10478164982626875818004)) (node (lf 14497161352) (lf 123151745286188) (lf 14497161352) (lf 14497161352)) (node (lf 8255266859) (lf 122605479559188) (lf 8255266859) (lf 8255266859)) (node (lf 3522881) (lf 6789149498030877360148) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 6789203550022498926628) (lf 4630683653)) (node (lf 15503646887) (lf 131948912050200) (lf 15503646887) (lf 15503646887)) (node (lf 7852499033) (lf 1008916280176803898) (lf 7852499033) (lf 7852499033)) (node (lf 2023543) (lf 108858631249990) (lf 2023543) (lf 2023543))) (node (node (lf 9887652990688889487364) (lf 1671331) (lf 945847186716393510) (lf 9887652990688889487364)) (node (lf 101716973740197) (lf 927851484870721564) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191345281055680184474) (lf 1008919579919646798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 738665111048454152) (lf 1056891) (lf 1056891))) (node (node (lf 98966516703378) (lf 136353133650040) (lf 7748524324844804292664) (lf 98966516703378)) (node (lf 16980074677) (lf 13826064462) (lf 16980074677) (lf 16980074677)) (node (lf 1876163) (lf 765688908842614796) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 801717707270930444) (lf 3490073) (lf 3490073))) (node (node (lf 10537312397) (lf 9150666003643397701648) (lf 1062958370958999622) (lf 10537312397)) (node (lf 129206509461643) (lf 131955086458924) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429734148749317144620) (lf 990882084351082532) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293515) (lf 828743699860488212) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134560903) (lf 109964250185744) (lf 90165322743844) (lf 10134560903)) (node (lf 59926403915789) (lf 138552156323864) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804250415303) (lf 117661435084864) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440295481) (lf 122609640030288) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1171471) (lf 16912769148) (lf 8707691958588081111082) (lf 1171471)) (node (lf 101717107957911) (lf 9150593952646429409308) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 1135039061183922288) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 828737105206640648) (lf 2023663) (lf 2023663))) (node (node (lf 31338296188949) (lf 1080987068958376032) (lf 8117513249515194957880) (lf 31338296188949)) (node (lf 565315) (lf 138552290541646) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 122604942589964) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 8117459182130410602508) (lf 3309861) (lf 3309861))) (node (node (lf 1319063) (lf 12482723864) (lf 115456506216528) (lf 1319063)) (node (lf 1695823) (lf 1117024657037197356) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 122606955659306) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 81370840334356) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155655) (lf 3309929) (lf 8117540251321749930004) (lf 155655)) (node (lf 6510092321) (lf 136347495268376) (lf 1062968266563846232) (lf 6510092321)) (node (lf 1513271053890756686) (lf 8265123228703135580212) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577312605488510992464) (lf 1004421476508172344) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 900799099506311300) (lf 119859854393368) (lf 7969939285930133831716) (lf 900799099506311300)) (node (lf 92487031319405306755432466) (lf 10469507100) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120901657) (lf 1135039055815114816) (lf 8120901657) (lf 8120901657)) (node (lf 16980599027) (lf 1062968266563772504) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715085) (lf 927848738104918074) (lf 7969822200036403380274) (lf 10805715085)) (node (lf 66524279136281) (lf 113261777895476) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 9150593986731289870426) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 6789068428839538032652) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698127515) (lf 117657408552976) (lf 972888576092618820) (lf 14698127515)) (node (lf 118211393151111) (lf 100059853537324) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044900) (lf 122605479264276) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424567) (lf 1062926485121990668) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3252619) (lf 8707610890496253411364) (lf 1335443)) (node (lf 10773348927598900822020) (lf 1080963973643681816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8929206034056095482002) (lf 8265123229802647207990) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 14966128708) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 1135014318951071772) (lf 801731998506172454) (lf 11476787339)) (node (lf 31339638579237) (lf 8264961085922410414108) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357961242) (lf 1117010368754810966) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619420) (lf 8707493781512778776584) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7748434236364146507923) (lf 123158725419104) (lf 1062947376379822130) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 131953878499386) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214564941984) (lf 1004421473286946824) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293449) (lf 6789149493632830849036) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 109960826978320) (lf 1062968266563715140) (lf 86322065875085)) (node (lf 12175256455500754599946) (lf 13691846700) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726091) (lf 90166329376804) (lf 15906726091) (lf 15906726091)) (node (lf 3227973) (lf 8707610881700160389140) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 828752495953510436) (lf 11074084997)) (node (lf 58827831877675) (lf 113263120072728) (lf 58827831877675) (lf 58827831877675)) (node (lf 7852466197) (lf 8265123232001670463546) (lf 7852466197) (lf 7852466197)) (node (lf 7986667575) (lf 122608835002438) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720907) (lf 14362632278) (lf 8707755006783841157158) (lf 86321394720907)) (node (lf 12416622757) (lf 1117002669220626460) (lf 12416622757) (lf 12416622757)) (node (lf 1810525) (lf 981902380201885782) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 738665113464373256) (lf 1007735) (lf 1007735))) (node (node (lf 1237015) (lf 1008919579315667022) (lf 8707755016679445807160) (lf 1237015)) (node (lf 16912957620) (lf 16644636792) (lf 16912957620) (lf 16912957620)) (node (lf 1892547) (lf 122604942295052) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 828739302619283468) (lf 3473693) (lf 3473693))) (node (node (lf 8117288054694580748428) (lf 85766202163224) (lf 945866977925791818) (lf 8117288054694580748428)) (node (lf 8634058123378647646346) (lf 1117005965339246636) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104396091627) (lf 122606553301028) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178833) (lf 7748461254658811691028) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355835527) (lf 981891930814890000) (lf 90166933356580) (lf 13355835527)) (node (lf 1351139264859242508) (lf 981902372551442456) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 118211661586583) (lf 136353133035584) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 129749620613200) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187983) (lf 113262784528428) (lf 8707755008982864412714) (lf 1187983)) (node (lf 135802102669463) (lf 12214255660) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766813) (lf 9150548944137946316878) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 945830694041976840) (lf 2105473) (lf 2105473))) (node (node (lf 31338296188937) (lf 1117024662070427760) (lf 8117540271112959230008) (lf 31338296188937)) (node (lf 1630403) (lf 138552827412566) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 122604942688268) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 8117477196528920117260) (lf 3309863) (lf 3309863))) (node (node (lf 1269903) (lf 13825064984) (lf 118755041149008) (lf 1269903)) (node (lf 61028331806791) (lf 9150404814656219037748) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194347) (lf 990885382885965866) (lf 16175194347) (lf 16175194347)) (node (lf 3318163) (lf 7748524305053594992660) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 990873288862040084) (lf 1106053)) (node (lf 123156108116112) (lf 112162266054680) (lf 123156108116112) (lf 123156108116112)) (node (lf 1513271053890756624) (lf 981884780365217846) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194349) (lf 111057050353732) (lf 16175194349) (lf 16175194349))) (node (node (lf 1138699) (lf 138551552344088) (lf 972867686445547556) (lf 1138699)) (node (lf 133603213615283) (lf 119857237147676) (lf 133603213615283) (lf 133603213615283)) (node (lf 136904298930391) (lf 119860459274330) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315739) (lf 1062970465587028060) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 1080971125435793466) (lf 97861904138290) (lf 3422724115)) (node (lf 66524816023577) (lf 138550545711156) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555800657) (lf 9150666047623862812768) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195139) (lf 8117234002149041668108) (lf 3195139) (lf 3195139))) (node (node (lf 14698111115) (lf 138548129792016) (lf 118753162035268) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 1080963973643681836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361844068098150) (lf 1004421474092253204) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3359035) (lf 6789140490831622602772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3506553) (lf 7305676355290286866468) (lf 872488965)) (node (lf 125355399856260) (lf 1008908577555300376) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973368853) (lf 9150593966940080570422) (lf 5973368853) (lf 5973368853)) (node (lf 8389566579) (lf 14966227012) (lf 8389566579) (lf 8389566579))) (node (node (lf 13624500363) (lf 13087719478) (lf 828753596270444582) (lf 13624500363)) (node (lf 64324987412517) (lf 109961632284700) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139091) (lf 1135026966287581274) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 666607516205088776) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 29139004497941) (lf 131954818703472) (lf 945857082321043512) (lf 29139004497941)) (node (lf 16845856947) (lf 13825065024) (lf 16845856947) (lf 16845856947)) (node (lf 876647) (lf 74774576095240) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 6789167508031340363788) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 1134986279256588304) (lf 129749620686916) (lf 121506572230797)) (node (lf 120410416455883) (lf 123158724870188) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250155) (lf 909817291058266148) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 8117333085738890510356) (lf 3211591) (lf 3211591)))) (node (node (node (lf 738671712145571973) (lf 107212047581200) (lf 7748461263454904713252) (lf 738671712145571973)) (node (lf 10994736881380117200906) (lf 131954818023448) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852302357) (lf 113263120072768) (lf 7852302357) (lf 7852302357)) (node (lf 16712130743) (lf 972888576562495562) (lf 16712130743) (lf 16712130743))) (node (node (lf 112709673787525) (lf 15033172003) (lf 945847188998209574) (lf 112709673787525)) (node (lf 828761849185206420) (lf 981896879422521372) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389369947) (lf 1135024767532761174) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 6789167505832317108232) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838921751) (lf 1008923977362178134) (lf 909828286778523704) (lf 5838921751)) (node (lf 532543) (lf 14631403610) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 76972189941772) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 8707691942095406694412) (lf 3408159) (lf 3408159))) (node (node (lf 778273) (lf 981870486713761816) (lf 8117513259410799607882) (lf 778273)) (node (lf 130305886871693) (lf 1117010363385823276) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 945847187588923430) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342673) (lf 8707691946493453205524) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7305658333200028598407) (lf 1335320) (lf 891802891542118436) (lf 7305658333200028598407)) (node (lf 1368207) (lf 1008926169741606936) (lf 1368207) (lf 1368207)) (node (lf 9076798002144061571222) (lf 1080977167783411776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956054201) (lf 972892974609006674) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1171591) (lf 1008913530995081268) (lf 1062942977796210730) (lf 1171591)) (node (lf 135801968320663) (lf 1671212) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053652125) (lf 9298140911126400680014) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067521) (lf 74774575874056) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054252200188107210772) (lf 9663873040) (lf 990893080071340088) (lf 84628054252200188107210772)) (node (lf 1630279) (lf 138553095848026) (lf 1630279) (lf 1630279)) (node (lf 15839568036) (lf 765693306889125908) (lf 15839568036) (lf 15839568036)) (node (lf 3244331) (lf 76972793921548) (lf 3244331) (lf 3244331))) (node (node (lf 1826959) (lf 16107044888) (lf 7785480272) (lf 1826959)) (node (lf 100949364644900102929465358) (lf 1116991671687970868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 97862910771250) (lf 16040943823) (lf 16040943823)) (node (lf 3473761) (lf 909808496374530068) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 81371645935636) (lf 1597573)) (node (lf 417827) (lf 1116991671687872536) (lf 417827) (lf 417827)) (node (lf 102158438020456222074355730) (lf 1008916279908368438) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 14965932100) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033271307) (lf 878304192388087836) (lf 990882085760368676) (lf 5033271307)) (node (lf 133602945163411) (lf 138548935098396) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354476007638) (lf 138552156946556) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846119099) (lf 14966227048) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 13691805760) (lf 909824989048946738) (lf 10403094675)) (node (lf 136901614297269) (lf 113261912113206) (lf 136901614297269) (lf 136901614297269)) (node (lf 106390194929471084095537184) (lf 1004384089891045384) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293443) (lf 738667309266403340) (lf 3293443) (lf 3293443))) (node (node (lf 51129237069837) (lf 1008885487811002384) (lf 7785283652) (lf 51129237069837)) (node (lf 14497161414) (lf 13422297132) (lf 14497161414) (lf 14497161414)) (node (lf 8255283307) (lf 122605479460884) (lf 8255283307) (lf 8255283307)) (node (lf 3408193) (lf 7969732111551181389844) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 8117333094534983532580) (lf 1409392645)) (node (lf 1324114369164140578) (lf 113254932676632) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 7852417093) (lf 927843783054721082) (lf 7852417093) (lf 7852417093)) (node (lf 8121131061) (lf 1004418178912763974) (lf 8121131061) (lf 8121131061))) (node (node (lf 24740957921293) (lf 548928) (lf 828753597881057318) (lf 24740957921293)) (node (lf 64325255864341) (lf 1080949679992602652) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855819) (lf 1117024662405972080) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050861) (lf 666607519426314248) (lf 17249050861) (lf 17249050861))) (node (node (lf 99516339626131) (lf 117661435977814) (lf 1062950674377506872) (lf 99516339626131)) (node (lf 102816351084699) (lf 16107044928) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 738667311078342668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 7969759128750899150860) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682645) (lf 7896134284241535614992) (lf 909835984165224518) (lf 121506840682645)) (node (lf 120410282221707) (lf 113263388508204) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722712109) (lf 945846088077295652) (lf 62129722712109) (lf 62129722712109)) (node (lf 3342663) (lf 801722102901522452) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 107212047745040) (lf 8707691955289546227748) (lf 2617319431)) (node (lf 1053944578863022218) (lf 117661435084824) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215052822) (lf 131954818023488) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 1062972121162809418) (lf 16577781943) (lf 16577781943))) (node (node (lf 918813498284261508) (lf 16107462768) (lf 7305739408983605051434) (lf 918813498284261508)) (node (lf 65424633258023) (lf 8265069172313467502620) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321693) (lf 1080987069562355808) (lf 6510321693) (lf 6510321693)) (node (lf 2105567) (lf 828737102790721544) (lf 2105567) (lf 2105567))) (node (node (lf 14429642887) (lf 1008926174237950042) (lf 101162049732664) (lf 14429642887)) (node (lf 1441222253865320504) (lf 16913105020) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1876069) (lf 972854491702034444) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 972854491232108556) (lf 3178789) (lf 3178789))) (node (node (lf 188431) (lf 1134992876326060056) (lf 990902976481296458) (lf 188431)) (node (lf 129756131049612) (lf 1135026961187029036) (lf 129756131049612) (lf 129756131049612)) (node (lf 1080994218402152652) (lf 122606687518758) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3408215) (lf 81369229721620) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188959098322862084) (lf 107214597963800) (lf 7969903257133114802212) (lf 1188959098322862084)) (node (lf 1974417) (lf 1117015860944044056) (lf 1974417) (lf 1974417)) (node (lf 6510288983) (lf 1008923970718318656) (lf 6510288983) (lf 6510288983)) (node (lf 136905708208312) (lf 115455701016658) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 44531361882121) (lf 112163273752630) (lf 8707836073776157229098) (lf 44531361882121)) (node (lf 1107986675685179542) (lf 15033172012) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1135028616763637916) (lf 8265123247394833252438) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8657969249) (lf 945830696323792904) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269787) (lf 1008885487810838544) (lf 101162855235640) (lf 1269787)) (node (lf 12027736546106338197510) (lf 136355548954736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 1004403881905946644) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 8117513225325939146764) (lf 3162419) (lf 3162419))) (node (node (lf 2214830097) (lf 100059182366744) (lf 972892976018292818) (lf 2214830097)) (node (lf 1071978770998051014) (lf 1080973873812209716) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1958095) (lf 97864320016434) (lf 1958095) (lf 1958095)) (node (lf 3162467) (lf 81370840432660) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 945837292588253204) (lf 286725)) (node (lf 6509830169) (lf 119852807585816) (lf 990910672257384536) (lf 6509830169)) (node (lf 53331750412305) (lf 1135019268364009524) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 122607895085112) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 110510650499205) (lf 113262784528408) (lf 90166933454884) (lf 110510650499205)) (node (lf 63225878454323) (lf 10469343260) (lf 63225878454323) (lf 63225878454323)) (node (lf 66526426882073) (lf 1117015860944044096) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615707) (lf 122609640308818) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956873) (lf 1135014320695902262) (lf 7305739413381651562546) (lf 9731956873)) (node (lf 66524279136309) (lf 12080119860) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 9298167937122211463254) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 1062924286635638792) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361555) (lf 9664200720) (lf 108859436351556) (lf 10537361555)) (node (lf 127008023060679) (lf 1008905279020367916) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 909808494965243924) (lf 15503777959) (lf 15503777959)) (node (lf 3326259) (lf 972854493111320588) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1204363) (lf 3178869) (lf 747687703466000420) (lf 1204363)) (node (lf 1351717) (lf 927841584031383576) (lf 1351717) (lf 1351717)) (node (lf 981902380672499858) (lf 9150512902146787754038) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880275) (lf 120952655151172) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403029131) (lf 963877533110681628) (lf 765703201487142950) (lf 10403029131)) (node (lf 8929061900174174208146) (lf 1008892084880769052) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398278219) (lf 1135020369217814606) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 6272523563778688778248) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 119860190535770) (lf 972875383832248370) (lf 12013756563)) (node (lf 16644513974) (lf 12482773050) (lf 16644513974) (lf 16644513974)) (node (lf 1153045214564942040) (lf 909801897895477256) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3383707) (lf 738667311682322444) (lf 3383707) (lf 3383707))) (node (node (lf 10478164982626875817996) (lf 819734301314039824) (lf 115456506216516) (lf 10478164982626875817996)) (node (lf 1663051) (lf 131948912050220) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1004393987374891044) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 747678906567671828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 801730898994544676) (lf 4630814725)) (node (lf 15503515783) (lf 136347495432216) (lf 15503515783) (lf 15503515783)) (node (lf 6241853461) (lf 1008918479200059450) (lf 6241853461) (lf 6241853461)) (node (lf 8121147479) (lf 1062958370959122502) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652997286160605194) (lf 1671363) (lf 972868784883269670) (lf 9887652997286160605194)) (node (lf 101716973740181) (lf 981894680399265820) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675162) (lf 1080977173957705806) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 7969732104954111623176) (lf 1056887) (lf 1056887))) (node (node (lf 98966046916740) (lf 138552156905596) (lf 7969885253729721565240) (lf 98966046916740)) (node (lf 16980074653) (lf 14631370842) (lf 16980074653) (lf 16980074653)) (node (lf 1876131) (lf 1004396184787566604) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 828739301813977100) (lf 3522841) (lf 3522841))) (node (node (lf 121506572181645) (lf 10469212184) (lf 108859436433478) (lf 121506572181645)) (node (lf 8634058124478226456770) (lf 136353133035564) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429788193594314407980) (lf 90166933577764) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342667) (lf 7305739396888977145876) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208302727) (lf 112163273441296) (lf 945846087204765732) (lf 11208302727)) (node (lf 1351104630041640972) (lf 963883575726948376) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311441649815) (lf 119860458373184) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077785) (lf 122610042732624) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5301739535) (lf 16913031292) (lf 828755797709619242) (lf 5301739535)) (node (lf 135802102669491) (lf 9298167905236374257692) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 1135043459230433400) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 8707691939896383438856) (lf 2023647) (lf 2023647))) (node (node (lf 31337759285257) (lf 1117015865977405536) (lf 945857083797553208) (lf 31337759285257)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1062926485121916940) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 8707754992490189996044) (lf 3326245) (lf 3326245))) (node (node (lf 1319055) (lf 524312) (lf 990910671452045392) (lf 1319055)) (node (lf 44535523139655) (lf 1135039055815114796) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211051) (lf 945849386612178986) (lf 7584211051) (lf 7584211051)) (node (lf 3391835) (lf 1062930883168206868) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3342697) (lf 972858890352525332) (lf 155659)) (node (lf 10805813393) (lf 138546786959384) (lf 1062968267100749912) (lf 10805813393)) (node (lf 1513262256791076880) (lf 9298167918430513791028) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13577380161132323242064) (lf 122607895478328) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 109960357789828) (lf 123151745310744) (lf 8117513238520078680100) (lf 109960357789828)) (node (lf 102816619602099) (lf 13423050780) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769369) (lf 1135043453861691456) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 1062972122102333528) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805715081) (lf 963877535123947578) (lf 828760194950823986) (lf 10805715081)) (node (lf 35737953542169) (lf 123157382692916) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827031) (lf 9298167939321234718810) (lf 1827031) (lf 1827031)) (node (lf 1157563659344281824) (lf 666609715228344332) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 12550627475) (lf 119856431841296) (lf 990902974870536260) (lf 12550627475)) (node (lf 127008023044231) (lf 963870381587218476) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196226605860044900) (lf 945837291984273428) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178809) (lf 76973599424524) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597587) (lf 3375481) (lf 747687705881919524) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 1116992771199516696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6241853523) (lf 8855419040162426601526) (lf 6241853523) (lf 6241853523)) (node (lf 16309182643) (lf 129749620613188) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 1335340) (lf 801732000922091558) (lf 13624270987)) (node (lf 31339638579221) (lf 8855256896282189807644) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 1008926176720978010) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227553884) (lf 6051198663690790535176) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1220629) (lf 123158724870211) (lf 891813885987291192) (lf 1220629)) (node (lf 11585104751532957843482) (lf 136351925076026) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153045214564909216) (lf 990866691188293640) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326217) (lf 7453232280287582666764) (lf 3326217) (lf 3326217))) (node (node (lf 10537361557) (lf 112159850233872) (lf 118755041148996) (lf 10537361557)) (node (lf 12175328513094792527882) (lf 113263120072748) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 122606552907812) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 747678909788897300) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 7305739405685070168100) (lf 10000375941)) (node (lf 10994736881380184383522) (lf 117661166649368) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7852499013) (lf 8855446063959214129210) (lf 7852499013) (lf 7852499013)) (node (lf 16712130803) (lf 111057050402890) (lf 16712130803) (lf 16712130803))) (node (node (lf 112709673787531) (lf 14362894422) (lf 91266445082662) (lf 112709673787531)) (node (lf 12416622741) (lf 1135017067730141212) (lf 12416622741) (lf 12416622741)) (node (lf 6510321755) (lf 1008923977966157910) (lf 6510321755) (lf 6510321755)) (node (lf 1007727) (lf 6789149491433807593480) (lf 1007727) (lf 1007727))) (node (node (lf 3691192343) (lf 1080977167783411747) (lf 891813889074315320) (lf 3691192343)) (node (lf 138550948823196) (lf 16913072252) (lf 138550948823196) (lf 138550948823196)) (node (lf 1892515) (lf 891789698409218060) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 7748461250260765179916) (lf 3490077) (lf 3490077))) (node (node (lf 270363) (lf 109961631989784) (lf 990902974870585418) (lf 270363)) (node (lf 8634058124478159274122) (lf 1135020364117164076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057873101) (lf 91265841004582) (lf 132507057873101) (lf 132507057873101)) (node (lf 3211601) (lf 7969822183543728963604) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208417415) (lf 1008913528579162128) (lf 1062939679261229092) (lf 11208417415)) (node (lf 1400999) (lf 1008923970718318616) (lf 1400999) (lf 1400999)) (node (lf 135804116066455) (lf 138552156323904) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 7785283647) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892722831) (lf 123156241842220) (lf 945849385739747370) (lf 13892722831)) (node (lf 100617327796375) (lf 12482723884) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218701) (lf 9298122896727891165262) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658067577) (lf 972852292208853000) (lf 8658067577) (lf 8658067577))) (node (node (lf 48932092846089) (lf 1135039060579942512) (lf 972878681561825336) (lf 48932092846089)) (node (lf 1663171) (lf 123159932829786) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 738671709124853780) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 945832893065330700) (lf 3326247) (lf 3326247))) (node (node (lf 1826971) (lf 14362001432) (lf 120953259130960) (lf 1826971)) (node (lf 44535523106831) (lf 112162266153012) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 1004423674591936554) (lf 16175194343) (lf 16175194343)) (node (lf 3375457) (lf 8707754996888236507156) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 8707854076080038838292) (lf 1138821)) (node (lf 303139) (lf 927840484519739416) (lf 303139) (lf 303139)) (node (lf 1728595) (lf 1008906378532094006) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 122609103093828) (lf 17248952557) (lf 17248952557))) (node (node (lf 1006739467) (lf 10940022812) (lf 8707836070477622345764) (lf 1006739467)) (node (lf 133602810945683) (lf 123155772080156) (lf 133602810945683) (lf 133602810945683)) (node (lf 136903762043081) (lf 123158994157664) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846315707) (lf 122610311397468) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 1135014320964337722) (lf 972875381953036338) (lf 5570207763)) (node (lf 11511308769138242404404) (lf 12214337590) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 53332555735073) (lf 9298276029010826690656) (lf 53332555735073) (lf 53332555735073)) (node (lf 3219847) (lf 8707529812508821061644) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 79169132527632) (lf 120952453726276) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 1116992771199516716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361844068098148) (lf 990873288258060308) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391803) (lf 738671707312914452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 765702101975515172) (lf 1409359877)) (node (lf 1026919682161262724) (lf 1080966172666970136) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6241804357) (lf 9298167919530025418806) (lf 6241804357) (lf 6241804357)) (node (lf 8389599349) (lf 909835982755938374) (lf 8389599349) (lf 8389599349))) (node (node (lf 7453250302387237781643) (lf 13087752250) (lf 7748461264554416341030) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 112160655540252) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 1080987069293920352) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599021) (lf 666607517010395144) (lf 16980599021) (lf 16980599021))) (node (node (lf 1946361877) (lf 136352865214584) (lf 972878680487919672) (lf 1946361877)) (node (lf 12550758555) (lf 14362001472) (lf 12550758555) (lf 12550758555)) (node (lf 942183) (lf 122604674252808) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 765688907030675468) (lf 3293453) (lf 3293453))) (node (node (lf 14832345243) (lf 112163608985616) (lf 7785480260) (lf 14832345243)) (node (lf 129206509478091) (lf 131954818023468) (lf 129206509478091) (lf 129206509478091)) (node (lf 15772246187) (lf 1004413778584485924) (lf 15772246187) (lf 15772246187)) (node (lf 3227975) (lf 8707628896098669903892) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 878287698908119056) (lf 7969822192339821985828) (lf 1105927)) (node (lf 12550758539) (lf 136352864600088) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 117661166649408) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 990902975072010314) (lf 16577880279) (lf 16577880279))) (node (node (lf 112710479126669) (lf 15033720928) (lf 6789203553321033809962) (lf 112710479126669)) (node (lf 1499191) (lf 1008918477186793500) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 1008926176989413466) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 765686708812726280) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 1080981571400237142) (lf 8707773031077955321912) (lf 12282159251)) (node (lf 516155) (lf 15034056800) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 122604942393356) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 828739305035202572) (lf 3440927) (lf 3440927))) (node (node (lf 221207) (lf 1008892084880637976) (lf 945866980207509578) (lf 221207)) (node (lf 130306960629901) (lf 1008926169741606956) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 1004418176765280294) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162451) (lf 828743703081713684) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122313) (lf 1597464) (lf 7969885242734605287460) (lf 1122313)) (node (lf 1958055) (lf 1080983764853276696) (lf 1958055) (lf 1958055)) (node (lf 9076798002144061472918) (lf 1117005965339246656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200477912) (lf 1004421478253002834) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 13892706439) (lf 1135014320561684532) (lf 93466273644586) (lf 13892706439)) (node (lf 828762948696850582) (lf 13825065004) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1135030266232520908) (lf 9150593980134220103758) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8658034801) (lf 1062924286098538504) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054252196339615170568) (lf 810727101253746704) (lf 8707854095871248138296) (lf 84628054252196339615170568)) (node (lf 56630687948871) (lf 131956428636256) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1004396185324437524) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 1062926485121794060) (lf 3391789) (lf 3391789))) (node (node (lf 999887088542466190) (lf 16643981336) (lf 129750157590608) (lf 999887088542466190)) (node (lf 100949364644900102929432590) (lf 112163609280564) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958123) (lf 122607492431922) (lf 1958123) (lf 1958123)) (node (lf 3490145) (lf 945837291111841812) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1062930883705405460) (lf 1138823)) (node (lf 1351843) (lf 1135006070465789976) (lf 1351843) (lf 1351843)) (node (lf 133605361377491) (lf 1135017069474971702) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 115455096930372) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885804043) (lf 109962102800412) (lf 1062939679261524004) (lf 2885804043)) (node (lf 133603213598867) (lf 810733698323677212) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354006221000) (lf 981897981886939214) (lf 136354006221000) (lf 136354006221000)) (node (lf 9298289549712696230074) (lf 129750157590623) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 13691846851) (lf 945853783786258482) (lf 12013707411)) (node (lf 12416630964) (lf 123157516910646) (lf 12416630964) (lf 12416630964)) (node (lf 106390194929471084095471648) (lf 1004392885984198664) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3318163) (lf 7305649320498383061004) (lf 3318163) (lf 3318163))) (node (node (lf 51129237020685) (lf 1116971880478507024) (lf 972892974139195460) (lf 51129237020685)) (node (lf 118760746303624) (lf 13690732588) (lf 118760746303624) (lf 118760746303624)) (node (lf 7315742795) (lf 1062930883168428052) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 8117306064141126238228) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 765702103586127908) (lf 2483134469)) (node (lf 1324114368157466630) (lf 117653516058648) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5570600981) (lf 1008908577555349562) (lf 5570600981) (lf 5570600981)) (node (lf 8389566565) (lf 972886377539240006) (lf 8389566565) (lf 8389566565))) (node (node (lf 24740957888517) (lf 1597504) (lf 8707691956389057855526) (lf 24740957888517)) (node (lf 64324987297813) (lf 1116978477548437532) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 1135039060915486832) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050845) (lf 6272631650169745866760) (lf 17249050845) (lf 17249050845))) (node (node (lf 99516339626117) (lf 119860459233370) (lf 101162854940728) (lf 99516339626117)) (node (lf 138001260109995) (lf 16643981376) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 1004392886252634124) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 8117333081340843999244) (lf 3375385) (lf 3375385))) (node (node (lf 10805813389) (lf 9150512881256066826256) (lf 945864778902536262) (lf 10805813389)) (node (lf 129206375243915) (lf 117661435084844) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129722662957) (lf 1004418176631062564) (lf 62129722662957) (lf 62129722662957)) (node (lf 3162443) (lf 801722104512135188) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 878301992559493136) (lf 828752499174735908) (lf 4764803079)) (node (lf 24741897609229) (lf 123158993305624) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441748167) (lf 136352864600128) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 111058459639871) (lf 16577650871) (lf 16577650871))) (node (node (lf 918820095555379338) (lf 16107724912) (lf 828755795293700138) (lf 918820095555379338)) (node (lf 93696104730989123407855638) (lf 8043744272225569259548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 1117015866581385312) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 828737103596027912) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 1008926176385433690) (lf 1062950674377605176) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 119860592590926) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 1004421473555382284) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 1062926485121695756) (lf 3195173) (lf 3195173))) (node (node (lf 778263) (lf 360472) (lf 972892974139195472) (lf 778263)) (node (lf 1062970472097464460) (lf 1080987063388209196) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135039063399416012) (lf 93464864260138) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3424599) (lf 945837291111743508) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188963496369373188) (lf 107214866432024) (lf 8707773020082839044132) (lf 1188963496369373188)) (node (lf 1966224) (lf 1135030259721961496) (lf 1966224) (lf 1966224)) (node (lf 8120901719) (lf 1080981565829988416) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315055288) (lf 122609640210514) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10035172900632860393480) (lf 927848737836482614) (lf 8707854088174666743850) (lf 10035172900632860393480)) (node (lf 1107986125593821334) (lf 16107044908) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1135030266232406172) (lf 9150566962934502342742) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8657969217) (lf 8707836055084459556872) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946378259) (lf 1116971880478343184) (lf 1062950674914705464) (lf 1946378259)) (node (lf 12027736550504384708614) (lf 138554572243056) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 81370236354580) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 945832895347048460) (lf 3195187) (lf 3195187))) (node (node (lf 4362346525) (lf 4295327768) (lf 990907373722501202) (lf 4362346525)) (node (lf 999912930287337614) (lf 927853685504589876) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 97864320278578) (lf 1974385) (lf 1974385)) (node (lf 3195235) (lf 1062930883168305172) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p39311 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38e347868d0ab5037e06f801701c54aae05583caa44f088491352a9830612ba928c51101f24942953c0ab07994a96281820d242a147c951c7a30fef1fe43fb52a180a208d294ec04f023a00c294dc69b253317b437552958a1a1a74375528f8c5e04ac15252838a7a4a742e4527f8aca08b291fc57d00c20dfa8a9d21d228f01f43b4c75f0e5720ec395422b845645ba389c10b01111a0608f871e8a73066c25286a109f908ae29c8ee10d02415c10b928322e615742a38543226e1c4c11682ab057e0ad47e7910d023e0a9c19890e104563d4438fc04f038a0502389c5391dc244dc941923f22a60da42ae87650e3e1ebc1b946818a723b84941923f22a60da42ae8573226e45c41b987a90e261da43fe86810ee242e493f9295228e15e4947929aa52b151429f8073074a0e5a947c21b251309bc870527fa2e615142a1861d25324a223b8c2190af6017411f46818a723b8489b9283247e454c1b4855d0ae645c41b987a90e261dc42cf91730a8e150c340928f25420a9c195927f21c2028c94a8254a5430b24340528f82564a3a340c5391dc244dc941923f22a60da42ae857322e20dcc3d487130ffa45cc2a3853f221a4a0410e861f253615e42bd9147244e42e233ec6810db219f2941c03b226d48fe91f9136a4fb4a443b0523fa47e45ca93dc17524e71f6c425873ea47f1154227843d1f9e45b48b1812124f5205635385c88f7f00d407e80c48a7344dc8b985390f67113c8b64539a2e61ecc013853924f6454a38cc7ad0c0e1c6440a85c48a77492c3d445398f6645cc91f861d22c614ec29c8095004e15742a2854324e61ea438987bf07621294215527b8a8a150c21e927aa47f48fc8b8913706ca15cc82b82170f660254013801f22e615742a2853f1c1a49cc3d487130f7e1ff493e8f51015602a48a990e10b4e14f41d883af0af612941f290b90af2451c1cc85470a8a150c29f8249085649b293ec55d22e61ecc89b92730f5e1c7c3b2857320ae085c94180270a8e150c95090e1045a0aac15a927d22194a863d7871f0eca15cc82b822b226d4a5610d821d252a438291fd2a120ae44dc3d9801722e6151c22a923ea54316ec1138574a53f14f494ec81110721ff23d9c7b3226d4a6e1b4859f0a794a6630e861f22c604ac8865297842e00fc132822ea51f10f48b1528d8092042c06e47b3a2e61ecc02584551f9d1ece3d991730a8e151401884551f9e10f40909162a517168413185c48f67151c00a87b3251644dc022923fa47e3f3a945c7b320ae00fc9468f50a50715cc82b8047226d495e06d81ad037207da3d9d28f21c24a2c03390b9226e495c82b8069228e15e41b38057004200542ae83730f521c4c3d9837d07ca15cc8b8821922e615142a092970b3e454c1e7854704620b4c94152978aba0dcc3d487130ffa14f430f9295a4fe4432949c7ad252320b440a528fa516019c85c913724ae415c2b991710b4201a48a3821906ce1574947928d1ea2026c1b987a90e261dc4128528d80ca018c00a8e0d251904260df810901b54a3e0328063002a38341318f51251b042c06d81bf036607da92bc067217208640328063004200548b9855d0a8e150c706822d05560afc15a8fcf221a0a9c198833321c207dc11581bb24ae3d42945c069228e015c01091370eba1c4c3d9857906ce45cc2a2854306fe115c21e92898852458a941d2831f9d4a1e3d7871f250b1d9490e528388a611048b684b322c54a0632f815f05f549fe2a38543059249f619882a6a4f7458c259842aa4f31efc41c87a8a4ef007c00b808ca4eb1efc41c875c8457010410d825f0ae208aa939c36508aa3f3c013801706e6113c020916d1ea249c60e38142a4df15bc15f822ea4db197c0af8474a4d708040f0851d0ea6212c3f752698c36156a933c1790ce249963a287f91069498e3c5884b105d052e34884c6828b052c00c8144812702a406d409181260054048525f8a1614ba2e5c36f24bd171e2e585330b8d498608e8140a4bf16dc05a83caa4bb14dc2c9525b859a3f5a92cc2c91f85495e0a08027023a043406d411d823a046c0fb52558efa20e441352538af6001c2c99247a48e1da2928c5fd0801493e03880308edf144420047238e461dba3ddc7ed0f75493641c87bea4971c4c3d94007800e00042bd823ea4931ecc923c839100d491641c8770a4870b3c19452418f6a1f02404c21f247d1f663c783188e371c6c3ec4009801200042bc837c8e2f1c5c404523f85a608c23c1c71b0f0548f601a803b1eb11ed638b87b4a477087c1688230a47317243df883910211dae41d876aa46f087c1185235823e05223e2c71f0f891dce3b5883b0ee508d610f8234a46720e43b447758f0220b43ba5231843e08da917c57b0b2548b63fa873b90421cea2f1c15902ba00c22efc5e30a82177a915c15b02ae00c2914c691031a131a913c0730491306e28683b50801291e3ca884b107928be1aa836081ff02f407f4a21945e291c18983071441291e5178c1b060a291a517c31106060c3c5174a738916122423e8a72a44b489421784432269489689b843722c5488e5318cdf090a334a910c189031a0f3290fc44f086e45aa90ec2170455486e49f9219883224f290bcc97081626da751d2171d4600d401c8f089d47485c757803f1d45485e01b803d00863a9290ac20d06bd) (ReplayFast.packedGroup 6 0x85c117428d843a0a321afc35506bd0d761aa835c86b70d541ad437386ca0dca1bdc36706f50df61b3837c883b0dac20e44ab8a0a12aa257c505095d0fd628483f48eaf1e9c3ab47a58f4e1e923a3c7a70e8d07863fc81e08e9f1fe43a747cb8ff21f2a3ccc7f90fd11cf63fc873c8e8b1fe43a240138f32004a3b3c7990ecd1ce63cc87388e5f1e6439747878f321e1a38ec7ed0e391f8e3f687e28fa71fb43e947378fda1cda40fc821103d1de641087788fbf20cc3ef4829908220fa3f3c8410fcd1e5e42087968eef21043bb480190962002390c84b0e411f9642587e48f2b212c3ca478b90961e2a40dc81b10511e4e40d87928fa320b43e847c3905a1f0a39ac82d0e691f3e41d87ce8f2320ec3c847fd90721ff2388c8390e211f5e41c87d68dab214c36a4849909a1b52402c8510da9200e42786d49003212436a453d900214f23ffc7ff0a791ff63fe853c8eb7201429e4759900614f20f0c75903c11d5e3ad81e08ea71d5c0f047218ea60782009c72100251c7638e80128e2b1c5400947118e22004a9a0c3e307990cb61ab832c865f0d5c19744b18a0a12c2256c5050959116e283845a88b3141c22c445d8a0e11721d6c36907590ec61b483b087570da41d5451d8a06147228cc5030a31146e281851a829714340a5532f841a4cba297c50b0a5d4bbe11092eea603088c98052fb86e24bea95ac587256908c610f8230a597082c96552158e024852959c36f256510b6317842ca54f0dbc95352978ad64a5a955c36f255548fe1b3923ea45313b4914523b80a648ea119c21f0465130e28684c2879f0dbc1e743c986de0f221e3c36f078d0ffe28883fe87fb14441fe44038a22100a212c37108490926110824884bb088c12e42a1844a0a82152c2250549109e1b88426872f0db41cb44798a1e11e223bc50f08ed11d628784748553089415442a3844a0a8a153c225054d0e661b68398872b0db41ca439186da0e421c9c36d07250f2e1b783ca879b0dbc1e6442b86e210aa238c50f08e111ce28784728a57142c29544cb8a1a132a263c50d098d131628684c489931434264522186de4882294c50b0a51149e28585268a5b142c296533786da4cda99fc57325414bb61b892eca5b7088c96d526d8a1e49b2947c225251d4cf60e48144a67705d499cc7f30e8720cc3a150c98c0e414a3aac75503c11f863fc87e08f1b20cc3c64fa79f4e43220a5c19502954cde039858707314cd607a80f100614cce9569314a66300742a28234a65f140c380851ca64f10145e650c58e02122c26e8137262a4ab49935003a00610cc22684491fbd400e8018441087a3f82801d00308aa467a7d5cb3113d20c2458c442986e210a27d3cfa71f5611548624fa7888210f47d3532d89ba4c0a995c21f009a4bbc994c53f04694c9e0ff818103494c9622091a0a647115422091a2a643065407481f6a63b1be4283931908321f943f3884b10821fbc3ee931d25a14c7e0c08507263210643f287e7109621043a487dd034a4c760e8845aa6371be424484dd262a08043fd81a50ea31e9c3a85303841a4c0a98cc1850d16106425652e9a5d2419c7cb843b20d51486281852094df1234244847f14dd17b62f785ed0ab54c5e3f98831906620c298ac5030402137428e5313a626279c18589e2a6270c541868b16a62321dc18a88bea61f22fc98188da98ff31fc20c8c82a61b019c985c04b01114c267f491af086a469a983d019236610fc90050d58db21b7c36144298c5e10a2591cb2313ed43267d790d5087e4322982cda51d0e10fc71a4429825610a2981c5030e0214749518a2ea6030dbc2db855aa5ff013c04952fd809a019c0444b23967e0c2459152fb824210aa97cc01d004a022297bcbdb25dd4bd6025814325e7008404452f18a1e142c24e52ef80ce0922976c50d0a1e10925edc5850b021baa145c21d05152f565ea841917b54bae1b8812108514ba69748f9b086e3e7a974c451087e423a94cc70525314b9e1b88428a5cb15cc11a52e38af2017c2c9807f25c32034396c7ed0e594b7e025808ea5bb0bf40ad808ea30f461c8c883e723394b6e2db80b504b94b6637786390d593c062b1859297eb17ec2fb855a97db086c04d82528a5f1c342974beb936e2b0c05e8bac9443121c2428cb8943b49143984a139daa3ec40b490e0942328845088a1317d60c545f64a1386120c345fa4a1194422874508830b14253bee36f86d70cfd08de10f82368f5f1fb43d7423180a208c211bc051046d3bc677d8f01087a3bc296bc5490a961a7a96ac5410a861a7a913c587244d4b4e37086df048a0bfc0f8827aa5a3122428e44018a1603bc20052cf89a627c21b0c355041a0d82966c6f506bd4b2e28186fd0816147a964c3650ad20dca3dfc09b0f7d4b1e2b585a10436026c94b8251258b49143ae52c381c61c0c37552c186da14442878398a57f09ec05780f907954af605182508efb20e43be47db9786170467047c981de0442393d06f0ace41c21fbc3f723361c962b691f687ef159c2b4919c83a7140c3ed87df0e4e1c943f787c90a3e074c1fb442d825610b216fc35905bd4aee39587aaa42b0d5490a52b980760dca95bc36d00da03e41cc52b585c6489a14ec03124560a7417d52b381560f22958c50f0bc600c40c381f6a55f140c28f81a3255b1fc43a5c8410e95)) (q (ReplayFast.packedGroup 6 0x529e04d80c88e6b1cd43b054a58cc60c8a1bfc57900be0dfaa51c5791e01528622f92eaa93f04840a3549d85460a842a180192461526e4f08309160d51f6243947ca9330d5c3448800a92f1bfc9d4c2092751108e2a58395084611e29eac62d27a9525634486aea9273f2c8b082bf20a50a5e14b82d4a9231c349af548f842614baa46c0af014a0f723b4c07f0ed208b2927c1f728ae493aa45c375074152260cb869d098d50ce3799432a90f1c2c33d548581d203ac01853f18e0e4fc207fc0ff26b34d641af54838cba0bfaa40c21324bd4f96105840727c951fe26f81a6a8fb0544323845aa8f710145025479a8ae00c2a3bd22b00620a4417d529d8152088c94e54759dce05a47ea5473997a10146525471880a2b2aa37c2010306134c9b4d3690a3951461869450a8db0c340a7864905c11f6e3ed8cdc9443294c5108caaa8d7122452b4aa9954a2f742698aa8954b134426f8aa4a8d34b6c11184cb0162064412e85530061312e34486871895310e3448c42a8cf1704359546582be11e29ddc2072775518e26889dca8c3081c0bc545fa8be32b42478a4ea8bf120c2428a56a8bb191c3374b8f829e05445c75451829e5142a2dc54904b951662479222a8af04a409281f6a8ab012c0a154538dfa4f6aa28c6f9040e123c9dd53f3840a1bd4187835e9a2b062c0fb49c581ee17c49f949c389b6122c98149bf937e34544e2840719f526fe4df840b081233da4dfc9c3080a26faa27c5fd01f2100a9bfc18901e64dfaa26c1bb0239512e0b081f6a8930cbca23c7970f39503ea078372a6db4db4135536b841a4daaa22c68b030a1e54197539f8d164e7a9eec80127b9510e02480da8ea71d4c3a18170a8830174120543f8b6a0972a1ec6870d5d1d063cb8740a877055c17b543589b6081ca1a5439823e0a82a1bc15f08ed50d624594338a3a50c69a386aca6931bcc9a4542f86e20dbc262542d877a06542645427876a509aa15c64102764062a14c19103ed509e36b86db284b13240f6876ea8474e8c0d354218e861d4aa0fc6870ff24e14357471d80ba15ec38e541d809e036aa0dc183095950660f684c88fff1c5c3ff54178f6a1ccaa0ac04106e6504e06294118e721ec29b0d36106e5503e2c9940d8e2e1eaa9fdc70527f5502e245932ea81308449e35407823a051aa02c04b262200c2a01c38107f950069888088a7ff1d0c3cf835ea7fb160c1cb53db8402122c09b93db26294fee2f893f98bae18629fbc04b028d4fd63ef87f2a7e70e1420153f189de14b29f7c13703454fb63f387f0a7d7084427893c6a7d328bc0d393e78e9e1e8a9f2c0e7020113ce38384f2a7c7034c9584187830e062401853e1829e05e29efc1f705de09ea9eec81d0c1d4f6e99c817aa7b3172439c8818a7af1bd49d446578cae1baa9eac6290dd54f4e0299230a7a3164c9e7c7170ebd4f363d187f70a414f2e372827aa7930604344832ea78f1c3429653c58dea4f0e51793c18d5e4efe414879ca77b1e642565367841a4d9a9add35b0c1d4eee290933902f14ee638b881287eb0e9c1fa53a78dfe4e9a9dbc70709de4d7a916d22d0a414ed61af935702f14ece91582fca75707fc26f93aaa7631a7426553af826e05d29d6c64d02aa11729d5c40b26cd4ea6517935902010a7e34b818f053e0d029d3d377274b209430753a38ea2211a79dc2651e754e860c2868b065d3cf679e826521f94e7e0c284aea73b05340fb539b8706156a9a4d3490a3d4e660a88178a72f1bd451753958ae608ca9c9c18d09914e462f583f4a71f11048c9538d8b0e0e5a9c5c1ed02214e260c184d9270f1a1c25753858f3221129c1c56b2703099494b927da4fa17229bfc3b9016d4df61da9250a6f70844278852c8fd70ed43a3c1970d3a1322364c1370349184e0b987470fd5183630986c90c194de6100851ea6ef07fc9bac6ff145d4dce273852ca6e317cc30c53598e7a1e8a279c4f326b14dbe517826d26db1de43d0536b8e0228ba9b4d2ad034d4d9e3808a2f2546147a9b2c181034d4d8e05580e0904b1e9441253618e221ea29afc2130a594d760d2874b0e814d6e4118520a6b3084429653578e8a1e8a9aad31101194d4e20c84aca6a3147c411c7f710454d3e34384aca69b20a4424534b8a3a4d26357934790521fc2952c15125494d1606b81cca687084492f532187c60f741da84faa63f05440ba531d90021fba98cc39907414c46031806503ed1c7638e8758a613078440252f78be2100a968c04901b64b3600f8088a58f17c430c52bf870211da95ec04d246d4ae637984df0a394abe095862f054d4aa600a802102914a963a18178a533135c98f5257809e495a935c50324d549fe323931ca4df088497b525984024aba8a9c36f257d2c8e01c915290a7400c98448518df24b4240ac5671029213e1aa92a481ff07f407f484d8a1a4c82425c505263121063479298907f4c44471483ba6262c8a41cc355259920ce13292c6905b0d9495c48218b4e4af23dfc2630f7d1fe628292a88fdb010c93747e9842e49fa084c04902111e9e1699258851308741444229842e08a2127c21b049d094e10d825284ab086c12a4251843609421d9c3690765147e281851e86f30d9c1bc437f86ce0dfa170c35905c1090610c8240847b086411e423f843208fa1d7c369075d08b610b822c845f) (q (ReplayFast.packedGroup 6 0x2f56ac38e5317aa39760e48e09859e05125eace611b3a1b7428786e70a1a382433c866917a937ee40495b89bb71ec43d687391a674a4406485c903365662168c2d1008238c2168d4dd1a66376c72e82d1013a0da46ce95db0f521ec439c87672aaa37240298dfb0292066c0644dfb8226047c388821d1bf5576e72e82d11b3a5774aed8dc8abbb014c918855d2bb1576e2b295d986e638c2a6ece5d00960b44a6e8d9d0096027404480fb018a1ce43d88e312baf158c1b942d1813a0da4ac38e831b3a0aacaeb82d1058e37246fd8217007e569408c875d0eca1c4439b80571bb634cc025808901f603126edc50f0a22017c02e8e49266e376aaebd5871d061b743738ea10cf210cc9788e8eaba35604adc95d12bab561c7418ea1087a38c2ae8d5b904ca5744404c0531011574e3248800aba3561c6d78dbf087a3732ae7c03f008200cc4048daeab0356e4ac095a8ab9b022468f55cb859e0d4aac0c50b0a1a5602ae4c2ab0fd1571e2b185611c695716019804125ca36baae1c5af04b957066d393371b6556fe57895bd841a1c041af92a3265d56ee1988d78ab7336046ce856300820dcc3d587171ae6164c3318da50cce4bc46ca55a9ab5256de6cc8da5089e36026b9c50f0a2215ec2bc8d73266e3612707ce0f0cd2199c7064e0f9d2219b470755a9ab5256dcac395b9089e3a1aadcd5a9086e56daac6c50f0a225632916c40701ce082c9168102ab6f561c71a84391c4156d628785110af615e4ad9cdd1266e384aad8d5771b5d56beac38e20ab5b012cad5c067011d377628785111bba4cdc72655a99d2e561c73d843d1c51569e2d785daab4b1594ad1c03f045d55d61e89574a5670f4c9594e2d80c215f41be4d9d9b3a38b274ec50f0a1a109c97680210a964b026cecd9d1d39568699d851cab3f150412e4e7f80d24b026cec455087a39fc6ce559d839613e2a77c53f29dd20561318814ab37143428885b7816a16dc1e755998d4213eaacbc01f01b539feac38e7eab2b10145305593a77e1aaaac8c3310699563e287850d2b05518e198834a94f3518cac78a7509be29e2ac7c4d309b229faac6c39b1aa1562e0c1925890471bf420592cb104618426b2c6ff06b9350e6a18d5f1aca562621895871ab535966a18d5f089634ea605c4871815350e6a18d64ab0f143c2868121084d5616331849cab070dc421655818d82072427d557f8ae655f61668232aaf301349724d43aaf2158c1b987ab0e2e350cabdc66325e155e602380451a7e34ecabbc57327a70b4c9e955758a1a1444ab9c5ad078d528e285850d0d8213da6a8c0690725350e2b1850f0a22528c6a89337245e350aab8c5df0bb616b41ed53c38dea1a1c9e1538d80e64e3298bc50309b618dc42893170cdd51c6a388ac4a8c72754a3189d6aadf1c2433f556da81a16429c5c1e3271555ae385935e9db3018411f4ec184be3b623bac28d0eea2fb2758ceb1056a0adc7574eb19d620afc76054bf813a167ca5f55618b5e5582942c737250955a6a4483ceaacf1c2433b95658dca1862ab1c2652a994a7e94f9542aac30cc412e555f8d825562aaec4990a5d556e34884c2aab316bc2f055578b5e1772aaac5652439554e2d683caaaa30afc3f4554f8b6e0f32aa6c55f2a064f3c90e55478946551c38486eaaa9713dc27f9549831a132aaa3c4a30ca6126aaa2c59f2a87181c2e25541868e0a9a7dec2b51f7954fe04e859f075d54f62bc805f06f953ee2bc94fa97db16841318becaa7715eca2055398af2164aa9bc4570cc6127aa32c65f28c954d61c8839900d20e9291cc09d0b3e48e41d75533804e0382a98c4b325f554be2b88047045954b62b7861f045a0a2c3be875caa5707fc37d93e8aa530e6c045552783fe4fa2a5ac16900fd20de3d288368f0f0f4ca5a475b851a1e1c3ad55258df619bc41b87a506bd548e37d835eaa43013ca8fc121028554763be828aa7af08249eb551b8e461ec2a8cc5370515545e4138642aa2b48cc11f55138032009c06e55118b421712a87c0490116543600f80dcaa1701740b3807aaa13150c2a885e0a4e3013c93854c387aa530aa83c265243920562d08814aa0b15e402f859100fa10241be54fb80be53eaa81c5792a03181c2c854ff80fa4b842c854fd8cda164aa7dc3e706f953e62bc8590a48349041d754f7857608b2a7ac7bb0eb153ce01d87b10f561cbc38b807f061a3c02a78c30d062a2e32a77c5490bc153b61f38c90a9d714fc2a485dca9d30544a2e94e7a4ca05d2a4dc5ad25552c16a4d8b04a9b7011ca6d822ca9cb017c03f54e38cd22c4aa70c04302ce1da2a6fc01529bb00840a354db8ebe1c5ca5154d9808e52ec11654d781360312a6ad24b0f520dcaa69c767243953463038c98a99f1ebc41654cd8fc22012a65c039056a1fa2a64d3cf0b2151662d087fca447488c667945914b9531e2d383aea447115c9118483090e297aa62c56527a21fa24bcc979061625eaa61c5ad254d5306034808ea97f1d743b28761249a1cdc94883af018a10242e254bd8ae2011c11794bb8eca1ebc1b954b9a7ce0692a5bc09d0eca1cdc06443798af20de2a5ac4b3254d52ce22f94b180d20e5aa57c0a30b4e0ec240dc7631036190aa56c663064d52ae095862f055108a611494a98e6a0312645cc8b061a30625cbcba906122e5a11bc573046d) (ReplayFast.packedGroup 6 0x222e269851c91132224445855a92e707fc104820512e5341624584dd201929ce5398a7d14e6120468242c185060b029b2c5f50ab54ca627183b5284e14b40f181e709921b843b752ed84021c049f4484f8e02213a962c0b309760f32960c0a904b94a7e36d86e10d854a0e38186769d071434a144e6b841e035c3e44e3d889a112c71a4e0788fa212c9f6851a9bf707fc9b24df386160c2453e4cc787ce331a6f8c61f051537be15f82b71b5537a62028bae9a8f566c1308d469bcb2a4c2028a969bbb0ae41164dd7842e1fb496288209ba311546e64da1804e0f3a6c4c50f0a2257026a4cd89137e143c28895871a92368499b8ddd087a384a6d0c9bf2b0e35246ee843d1ba1362628785111b12352421f95b29b13143c286842725da3774010854b08aa4b047094d8593e611f44f74d7da99208b26bbc1c5283935ce02682349adb0124085808c9aaf56d42bc857b1aae11546ee4d578af215ec4df95871a9210f46ee4d498a1e14446eb93371c79350e02781c50125347691987289a130b1c3404cfb850e348265ec1c52b95302e0e2814497ab1cbc3de476980ba1da250cca191816286a50cc483091e2862389c06700921c4a4dfcda5050e34ec5ea8da11b3a0b446b88d81137e1434a618d8906d2159410b8d73008e0dcc3d487b10ffa1d9c2cc85a71aee02a412e822d056a56ea5eac2d11ae236745ea8d808e331c641b94bd58aca35cc02383730f561c5ca808d8c85a334241688aa580a22f524dfc50f0a1a187430f8d912b0635e2168cd9d12d636942b08d731a120b4437486dd0a161b9c2888d7d0cf219a455283d307ae36246c08da10c32363430389bf1a8633ec06b8d1d07ce32f4ac68d84954b142c286959c92d73424168850b0a1a071c4b583d709f125ae1688d09038e142c28684f905a2342491d958712d62a9468482d124761ba436e8619038e1b9c33c92f1197b1b7437386791a120b4402884cd050e367428785111c1e32f41ce93292a6932f6285850d197a2b3465c8cb30c0a181cac54d43905a5034a8047ff8b1a167c3ff496b8dd21b7430c83d31b3a350cac386e71c6256d47038e211c2e3874303836b0b3e19e471a86690c3a25ac3fe88070b19350e2af85631c61328e1f38ca29a130a1c69d923b1a113446925923e9a1335246908d691b3a1b7437386791a12181c6ab4d099ada36743348d210dd21b7430c95871ab6143c2868d1108323422690cd431a99344e10d855f28b12f6616c823c85a320241684bd385a608c2353c30f27fe05d2168cd9905a236846d286a70dc61b743618bd3099e0a1c69d805117aa36946ce86dd0dce14346be86790cd2344a5e9c2871a7601445e98bd5859a48da5e9cda51b3a1b7428586e71afa19e43348d1685a30a1cabb933f1a750a1e286851105a20a1c5e985ad079e005c5ea95c517b2143428885ad079e007c04a80171b3a56c4aeb87b10e723484061819b0a1a14442d683cf1b4f009c00b81429a4303ec97295cc979f101c5e74bd997b203f4abb8dba97b314446ce850f2b8e55dc6dd8daf06e61ea43d887ab24961cbc38b950500fa36cc02e93371b4d2f569728d7097a70b446ce8bd317b23484acd8d770abe36040208bd49a4356dc5eccd9d17a60b445ec95872b3634846f78df11bca37a26f8d59b0c3a37946f94defab0e388430e8e349a43561c2af959b1a423784ada8e210436098c2d0836b253e3872690d59b1a423796020855f17ab0dcc2d08263013601045ea4d219a4237ca699d40d1e013486ac3843d1bd12f66acd8bd91bde3784ac384371bd12f666ce958717b238d46ce958717b23a5c21b8e8697b32f64227843d1cf52f662d082630436157c71095b51c520dac353861d25052f4eaea8da0954b3a0c21e8ea08b93014c91b428785a2367469082870aca566c6f2803f243a1d943d795d8850f37c4168959b1a4237946ce8565042e16842e48d73050e36446c68d9d0dd21b7430c8aa4885b017459142878b9237c41688d9d06de143c286842d1af236046b9803f0aca0d941b985a1042e1ea43d892450ffa1d9c5f68287252d2a961b5850f0a1a181c94f8bd308362f622e4cdf105a2566c6908de5007e36742b285c903362a922e4cdf105a2566c6908de5007e36742b285c9154b529c39b87652a0d17261688d211be2168404d959b1bca00fc6ce85650b9234cc6fd45c98b42566c6f2856529a6550c2e48aa51cd5534e01f856510321d9ca834aa58a16143426c8aa517ad37c6168959b1be235da6fdd297055605126f8d59b2b0e37a46f9843d1bc13796132825f1be1348601f8d9d0aca0b44acd850d0a2216b41e78017012a007c6fd825f1aee37846f283730f621ce4a69819b018603ec07e80891a41534e6ce85652b3637841b987b10ece143428885ad079e009c00b95c9029137ee01f8d9d0aca534c3d883731bf63872a69c03f1b3a1594a6954dd84fe175c1a94dfb8a1a0b4428885ad079e009c04a80171b3a36046fd87370eca569415581469bf756d401f8565018a37eca64921c9bf7142c288840908162f2a6edc3e71c590326a0880c897ab142c2868dda85a356a4adc95812ba20b445ea859f013a573c6ce855f1a66541cad495b92b0257446fd8bd52b9e0b446ce855f1b76551440b87af06e636ba699c50b0a1a1d943b087371a65394e02592f3028d)))) (q (q (ReplayFast.packedGroup 6 0x4c6ab16c30d091e081c37c962d0f3e4852b16c14f0c9258b2b77c5f70bf61b941b8887b17ea088417f56edaa6a0e72b75c8eb11d2156ab6ac6f32da95ba60ff835eadcf107c31856e58416101c29056c98dde18dcb6456e383061c82b70c1352d9707ecb65835eadbf079429656dd826e081427088392d971e7c3d187430e9e5b2ab4dc14f0c925a6ab6dc24b06815b661878b12ada35b4417f53a389c24e8ab58d6b1141a122c5f056d789325202b6ac207091604e426d95a0ada74ce428e56d183d60d0298bc207262d5b3e2d485daad9b088411282f8ad9759540ba52d9a5b21472b64d4990d125b1e41e86acad8b16a42ee53658bf24d92b61c1671f315b0637786370cdd402680484311fcd2e661848b98ad7f13c49af56bd8dd25aee08e8142ad73065c1a84bb99772123450056b7809e050aa78c47508e205741ca4b9786e20db423848f1a9e22e5a43dc22506e218bc2ad487990f221ec2ad48ef91de23c42ad56b585260bea065c30b01952a7e2458207026e4cec98a49c9953e27ec09d89c8ad67178c23b56b1891a122450456af831a10aa96cc7f30fe220c4414866f0d9a4b62b40c4772d0211c2b56d2e70995301e673863d180d5aae26581eb08f15aa6343818327471ab40d2d3a303495a9e0a893b4ad4b1904589548b80ee522ab47c83110525a3ab07c3152c1d5a3e31c968ead475a8c18a831113f55a8e4ff831317055a8610393170c6e1b3493f569f826e06a2b4ec4ed27255a6ea73866ead33124c297451ba676146ab4bc28f25015a560af82feab8f144cae3569382aa116ab48c1370c6e53a294cc13725312a7e09b8139153d58d6103820313214ab6956851c9f7b1be45be4bd59f7a422c7cc82b7208d0dfe02f837f17aa01f2758ceb12c695a3e35586cd0cdd5a3637e93baad1701a41ff5689ac363b62b43c6f309b6147261cc315061230e2b42c20f284d49ce9398178ad07124ca1b568182b210aaa64c0270312532292cc1d724b11cae0a782de8e2b1cac38a567f8992130c0c892e6acfb4d5ca06567b8c8e1172b3cc4e5099159de1d08497266d59d62029616ace715e4a625671823a0582b37c649061a19c2b36d24504a95086a108174acd7049c0fb566981de029c05594272c660ffaa28c40528a1599e0cb818f085549960bc92650cdd59960af82fcacc7125433f5661aa2a1d72877c43d21dd597e02392869db315f476c565d83ca497ab18c1272c61596e0ff8838acb31f9c3ce5657a8ae10aa943d2872bb5508e2028afca50b00fc94294d6a4eb060ca11943c9d63089c7588ebd05663b6a0e8d275076106ae19882d4835306a40e781aa82f7010c90e417782f607440bb565583ae0692b29c33106a159460e58352ac9f1bec9da564d966a101459d564b80de0922b24c9f5167a0c2459053b5840a4ed2b0ec0a72c39591e58489e9026a2a3ab22c2cd2579590e2e08c6eac83170464e563f89d21b0ab1ec4df2b7958ee0cb8340a5774aec041561980de5862b1cc5c116b958de02e95fca48f15ec3b892470b2158d67588ecc906f0d7c41b8670ac6701c42338396ac630ccc153546b891651aab17cb77279a2cf2b16c7430f1a20c416f8175056e19bab15cfe5202a4072b14c6ef0c7219bab13c48f17bd589600b801f011d588e033806505fd588637c8207091e1482acbc0152b2d587e1878af0ac3b06cc06d5603809e580a11fc773047d586e3b687bb247d58661748248ac2f08349e65615814e06cc07049fd861627f2b09c33704b9583e102960eac234cec290560f891e4f3293dd27b08b9583608f82a4ac172bb4580830d13bd58260e580dea79b1c049e69214ac0f4b8403e56058d164c72b01c1c50282580601380daabff2bf44ef848515f1032e3248670818f032c00180c6abfb00ec03e95fba57620b2afccba5080a2e82afbc7af2b9157d605480dcaac71e2cab155f382460a92af8c03b00ba1dc468ecd1d00f957be0348394800f15ec2c88807101a48cc3d7800706e557b630f8115051957aeab68372abd3546c1b955e7822a37c2af2c8012ac720bc337540f8ac6503a07fc20901fd53a624394e8853b155c14e4e07899e381aaa1c03f2ac554062af9500aa5b01041b954e1856a54b298bc6ef262d536e2af9542a8ff158ca6d546785725382a1ac6f128cd50ae100947ea4ff1bcca1a4a7389c250aa241c48324fd222e100888a94df29bc53955e38216510aa83c03f2a0d37760218ddcaa07157ca8155458abe5512428c50310a1576e2b895daab8b098cae255e1807255529b9c21126e5577e0ff93969043086c41047ed842e1fb24b5c12f12d5577607792f6a453143491455db808e0dcaaecc5790af6432aaeac225044657461a695cf86a657360c58340ab93158c41655c796a2101c5ab55c58136168412855c189660f32addc05303920b4c0a4540b899e502aadcc3b901e60ffaadbc06907364b7aa1bc65f286d4c5e244931685bf192416f55b589ce5022ad9c18d098d56c61088528ab3b1a54ace55a983d607940e6559d831a107c27584c6884700840ac8422ab3316c41e7558b89d610aaac0c57f0729534e03681f6a993051c0e654a7841e03ac0fb5015889e115480a54598af608fa7decfbd05660afc8914fbd9f7a4002a14d3d5054d509e28880ef03ed50361028174a7d308841b6858701c5) (q (ReplayFast.packedGroup 6 0x5ebe41d97adaf5a115421f916aaf5b44fc2209134af575c842ba575b8dd2007c01080712e1e07dc27481989d730c9cbad4eb5af563ad475c843d1d795eaebd58455087e3bf2bd5cef508823bb2bd4c43f21215d66372935b05aa5994bac579385fa20eaa99c0192a655c860868105084617f41a485d9074a0e842a092ab0dc21ba4b87973308ce117c0fb972101c20064b9fc3450d825cfa851d0671f2e11048385049883204dc7fb4b2996622d2c9d38a8e88472d0c9db86db0dca09dc21192a1059a19e425182c928d60be4bd3491b891628e2211c5fd021a2d0c06a80cf01ae41249db81050dc21ba436d86e5068a2ca494186c30aea11ec274849b1236428c2ac84232f252ca61a280b90dc22ca2bd3c83b04552ca636d86c3099a2d345988a8f2f1a2ca2bd2c8d711764cb444b57a3974e213c5ef577795fa4c0c578567596ee4c0c59e547985860b34bc0857517e94e0664a8c9b1586314c52586fb2df54d6e19382c32d294aee2fa92a7191544065988b4b168a59d45a450a9969a2cc45a58b4516921bec106935aa0931b9482492831686035c9db946b16622d249968a8ea09304345a193b704ee11ec06a80cf01ae176408283450936412448d90a30ab2178ca3c50a3a1462fd248dc909110224c448d90c51141428e4968919265a227a83fd3b7094541262fd96330bfa035406b85d9021a0db4ac0802300420d14bbb4ea79936122464b4ea59d4e09847524a278616289a820c5bf0b7a41049c08263206e181c81f50419e5609847608ea69e573c9c3038f209d834aec1308f2a8e2b3ab438a8ec12082427c2b090a2a0831594765c25f22013b0679485651f193ab67568ec11d951c5615597a320820b3c38a5041a0825e848544715806a086c04d9285205a41fc7d0805d06d20b0c03e871520915e8e7948f332f4301748a34f3d84c23cf2bcfc55f0ad246aa95dc05d25755e762b5855f21295e6e36d86e50cf54aee2b591478072451c116520f905a00ec95d5205a40a46b48dc843323494816907843108924812907d20f087a47eaba3c2252e8d433602f805d21995e6602093d8af2f099493e57958c3a190a4d5c62f135508a604d825f04515e4e2f19762af2300f49ecc5a104c6026c9ec80c48e2b045438a578fa1b60984826571789365c5c27c4cc78c0e331abadd75905a95caebad972aaf1b1bec0c09526a63731b498d8c68ad370c3460949fd91e227f450654e9826e53a2612cc2514c1276e186969a9397272c4ed531b94762adc61d818126355cbe5e3848f14055caeb97972aaf171ba4656d457084d272e18a89ca949f293c2468481195937ce106820514a530d66f98c35062a28aab2bc6e92cad5e2610281ff139d5e1e802843d1fc55dd662d977518b95e16a2b8630af07159494257818dc21b94318546ba8d65c34529565f8ae2597abbfc40519215df623b8a20944b0c2c18a8a24ad575aac24e577b8dfe183abbcc20502e530ce619830914f55aaeb5584f8aeef16a437086e9290a04440fb83d507ae033c0cc84c308be107ca3c85810ab55dd62028c54a6b710149ad57738dfa4d6a682c1371a0909ae3bb826aa7df07ec9f75771841a1c0429092a326d55dbe1eb8110aedb1bfc305576b8db61b9433c5769876a0ffabb3c82526e95d9606780d524554a1612f9284aec706640fb576183ca07c4088575f826e2802baec36d073d5d6eb97820503fe275a0d2c68903020692558c6e1031e5cec1a041a5834a1aba4edcab10612276abacd73b05515d5e10281ff13b530d66f98c34a8e71364a1e4cb9a8e632e2baac2df03ae0cb2a19c6370912136ca19575389de0f8aba8c40718a95d3eb5e82d4ae9b0a4c94056ff80c20902364c4e10d914f26b7f93c8a727139c9c9573d8df65cf2ba5d15d0cce45828f4d15923da19a48f45749841a1482ba3d73b00615d160df8214935704ac215497792ee26ac4d9831312f526ae187831112fd25de58989a3062a25da41bc649061620da4bcc9ab12f20c5418689a6935726cc4bf830913555d0e0f1852cae1b1234b865741852618c2b9fc4c303315aae37086e52d55272e4e6830b13955cf63778c88adeb5bd45294c2598d630940a7964eae771ba4091966aae731bfc1af5737894608aab9ac45f07415cce2bf8398ae630e0424e4c8b81de0ffa41bc6fb106d28b6516830b148930e661c8c8aae5f083410082071399293e527847f14ad5cb601382a6a8bf15fc1c8452b842614aa510d45f14415ace5cb96b2ae57290c0fd8abaae5346548ef843723cd5c9e6358c69080a318ab92c5692bf951e637486e500ea11e41b89478ae4716c41e557218dd25c7e05380a503ed571eae3898aae3b049c19982a0ae3701b41ca571985920d02b8bc41f08f15c560d680e0ae2715642155711882e5222b87c015003e0382b86c48b19715c2e0af887b05fd5c2602780e1004e050ab83c36f07b55bde18696f6ae0b1394a48527f8d1249fab81c6fb2e030c54b7d56fd862a5bf2b71d6e30e7d5bfe5239494adfb1234b6e451b8916137428d56058a06581444552d98c721be496c526b89a6060c935542b86e252244b152ad89be4ab4a1556fb826e135cb6554e7a9ce19c2b7cc06502c15bde37781fb091a04dc31b969aa75f07ec9d7534d8d0e4d32b7ac40514995bce0288092ade32a7c0eb931b826e) (ReplayFast.packedGroup 6 0x5f0e37f93b4af832504ade891c9baf097c6eb57bd82165eaa549ca932f67137426b8b6e9e4702ac1ea80e096533c8c59457ab8be603aa9c0c83b270143d679d90f4af27084c3e453a793d605445a94825904a5ce29a8ca3b090a3192538c47d14e1433637e93510c1d40de5988b4d06162c6279ecb31169a0c544f44ea589022d9a751c3272d2a1272415d3a70e2b3a8c5ac40eb8e2a084c07597b88e2b20ac75282cd253e133438a80eb0dca5dac13b85fd2f2640da752c0eb2f763a9275fcbb526ce2e72752cf3d0db61b844158ea50d861334bcd847b0e2a2cc49818b489d4b1c545798f3d04e609dc07582ab0dca433475280fb2f263afa866cf3d04e64332af8d30316f137a65db8de917694406bba9303176940de5a28b4b169210148204f3ba06e098479d50379e42098c81b50419662213c5a4503b8aca017c8a34f3d8e2a03ac2fe80ed0222084cbd983011e7a11ec8804f3d8dca4a0a38acf3d0e2a1b9413b903aa04727ac599830916353cf679e882b0e2a03b413b904101d603ec08882132045508e09b96caa0470d241a28f8f2ed64a7c26682d3074a0e8423d96750b7e127422f9022a6c32bc44ef831516013cf6820871501d603ec372827704e60d1407681110426083c79e82ab1f1e3afc7524f8f95e22bf44ef8a87218a2bba75fcebf1f1e40c450e8f1aa08309cc82050fd9dce42fc89e95f122f54106820882b0e2a0b4c16486e504ee03ac79e8f551dce439485f913d1faa44448bf80350436026c02e8365022a15b49b0504184e61c5413b85fd01da43f40758111042620ac8208aff1d5a457a87ec715219b03ac415827720823b06760905ca0831b9481dc0eb1e7b5dacbc94ec19eaa097c8724ebf84ca3b0228dc201026e146a38ac6e50e2a5ef2752cebf1d493c8e79e903b04c63c8a7c7cf8f04c6099481b4f8f9d823c8275fc26304ca3afa756d42315ed3a8e5ab840516a12ca687e8f8504be425a38ac0eb04ee1b9438a849916511c560758277105603ecbd982730e2928763df8a1d2b891c56166834908f64a7c26686a105565eacb3a904108f64a7c26683491d9a5e9416682cf1d460aac7568715219a01f439492332f823e3c8a357c1a13e1dc48164715859a17f424b929f2e6651e4010842709661c52bd7c45f02592ca6bb097ae90571b6c59486c10a561b9441592832f7f17f4854c5bb0bca42a2bded2832f655db65a28b49080a2d2a412c8252ed942a6a3590a8965303ac59497bb84265ee60768110af275d84bc9577baef64dd2bdbcb7d167a0c544fa4b2990562ca4bdad76b094558be578961715f94e9e9d3962e965320ac594847b276e17f41809100adeb5bd452a4b2981d616ec415834901da17f42f2811104262ca4bbfcc972efe3262bc0d77318b55dee412977aae0f4a0c19354c78146531a415c82b074940e68219033087a40e29e6c14b2aa53bf622784371df94e9e9d39773152d4e9ebb993a71675440e193815f09392a4e4e38a9715322a4c10384052ee52a562678a94905716a441585fb0bfa087c97293310ae600542ad83a12e66117c164978090571b9407582772ec220ac17e80fb0bfa03b4139811103f2084c8814d1d80ba3472881c2ab2ed611ec41d9103279a3b0c82d90212be241329e6d3cd1d52097c76a53cd9f1e5e84796825f214920ae16680eb2f6617f424b866304ee16a435082ab01f61b0416797b50bba5c1c2d485fd0bf603ec415510395e22bfc57b8afd080a4f327c7c5650ade3e3c12f9102a4d3026c0cf80c290570e84b998057004649a441557b58aba150c1d0973300ae00849738eb5228e4ba2bd9c0eb04ee5d84bd8c6e52f5f0c9c16182feaf0b0db41d0575b88624242ba7c56d21415d1e23e8b52ae4321d4466848511ad03ae2f980eaa61f27ac5ad83151665408e8118eb52bfa01747d35023a26a44fc2208fc49de73f147eb843d1f993b3698788db0847083445f40eb81d6108a764c6e10dd21b94018978517e9108e1d2842281d7108c76680d71d920d141d08ef3092e408c075810d2eb53bce76697212542035c06780d51d9209dc21183a106da0d14076810d2eb65d1c779974e9d933b2494f57ab95e22a1c9968afcaec715a42b1909eab0b15942b5902f8ae246d2766c3492e12108c7668349092e5c3c811ced307413c1602394c49d9b5c8495083492e1e09dc21180fb07423bcc16a8ecd0afe17dc43d8eb49d9b0d24b878ecc9de71b949ad8ed38bfa5cca766c3a10dca17f4b99845f08ce4d6c17e97ae9d93108c1d2972104ee0434b6292a10bfa108c08283d707aa035406780d7276e16a407d83a10afe0db435082ab2ec6117cb9980570046156c30d96bd2b0a20ae811882b1d923abc2298ecc90573b4c2b2882a9da73c1480a8ef2905720ac3218ef51da6011c768c57b298920ae413882b24661ebcaed94591da1408ebd5902f2046158c2b09070a05f428480a906ca047408c32190712be240ba811c827105648cc3d78771105a408abd5d1470aca15bc2b891b6aec70d141d0836d0dc2130cbd597632e8e5cccbc096bd2eb15d8e374802100e25d8abd5c57f06da5dac24b82c32e665e04011855aae431b6c37097210d8617f40868277020a0d141a4842301f61b94bd582cd05a60b241d283a10cf20be4bad973308be3ad4bd7c83b2f5e3f4c7d295f11f89))) (q (ReplayFast.packedGroup 6 0xd2408781071056589465c976b068a127c23d86e9033207dc0af938090f3052c41597b484531b6c11494811056052c30a976b2f7d08a60a5882b2ed61b6c11484a2829720acbb5891d10761b940a582c904ee0be20a5c82b2ed6247441d8879029615d457b928124da057c14996ee95ef0e742bf85fd2a69247643c814b2f5620ac04380fb2f7a2bdc35082d3046a15741158ecb04e6247475c91010c0e45243d587ad0e2e4a442e185350b42163433390e6a2934b2422580411e193e3e7ea845522fd2bde0a5882b2f7a1a8415580fb1f1e09cc48e855f2202181c57b85c70b863cdc2d094d920612bde40b88190f5e1d9c57b978f1e8e568c8264f8fa0ba536489e4879829620acbb586e504ee21e441d82f9059215d49b1491da27615a47c7487982965eac085882b021e09dc083839b2ed6021c35080fb123a4a7c16982350aba150c1a28879276e0f74274849d25b6595c22b8ecb1d7245247a7843f1e19452602092c927b234463d490dd1a224292880cf4d21be5e648994f8f9ea6438cbcc913a90f317cc43c4eb99e8e436cbc88fc4984b098c86f4879905617f4139814b2f56021c48e8235068a0d242a0929f010a042c08782770dca0b2417c9331043e041c1cd976b00ee133423d8c2510f25c8c1e384e5109a4c6c0a686ff2b7a4ed452f487988f63ae424993a710f13b2e7ea917f08aa44f275cc4f92b025aac25b80b6971f09948184af786e6576c0208f1a928b1be428e491d8be620ac36d86e102961b0cbd58087020e043c1a496bd05aa13342ba8085021609dc1cd847b2ed601dc13985fd123a4edca2882932cea251457b491d8bee17ec2ba86db0dc21b0c16a887b0bfa5cec1128345123a0f1c2728f8e923b1b9448e8c251d72155c01880b703d611e44a28bc714062e7c5c7964e928b3ddc76086071d952476b6682f905fa0a4c0a6855b110a2514b27891c984b3094671414b8c2a20acbb586db029608a610997a88297052cbde97ab2af2021441582ab01f60d1436083492202176413b8107021e09cc2fe914926c608a41ce973308da5f34be853638dca20ec41f96cd05f20a4c5fa5149af5617f404286e507b60e74be584752e6508a682b8f5121c200fc114510190565eac1a48345029655e404380850dd21b94b62854304ee041c087839d0bfa5cccb3296bb1d713e3e1a483451f1e1c5487acf4d21be097c8294a938a865b120a5c82b0bfa09dcbd5810f020e55e42dd8087010a1b041a48345073611ec2f286e5093a5f3422b966505aa5d6441d82252e76155c317803102962a4c85d968922913afe0e3970899730064010808e905717cc2fe86db19725eac4158ec904e609dc08585fb0bee4a7c26682cd0dca4d8ca408ebe9eef3cec87a8f7704be422275fc57525064e7459491011d7d4d8ebd5882b2c4a043c0768cb9068a0d2494f86e926c61394a3c808f004206649885479868a0d243748019003600740cc947903ee118cbc55363af5620acb12810f19725a349b1808ead1b0d141a4929f0dd200940118021262251e425b8198a6c720ac24d8cb9059a15d4bd5810b0bf617dc1a28349253e1b9400d801d28f2156c23197172f960f72415c5fd105540ce1e993629e6f3cdc132826320653cde79b82611e39512e5de8bc3080a2f12415c6e510564a0c13b97ab010a4d6cbe7509f92ae10644b04f2b8b620f1a415d7ab10564edc13b849908f60c0403b97b1029a21e2765cecb04c6099481f4ecb9e5609847a04ea3a13e3b2c7c6487996b62cccb2789ea90570d2465c97ab059a15d423d929f06023a8c24b831d058620ac13986e1021603b42fd85f7010a133403b86e5021e512c31894510e2a3cec43c88ef2f462e3cb46482b99723a8c16197ab063a125c166857508f64a7c180810b01da5cac042810f1056512e37494572f1612dca25482b8dc2179437286311056514627483dd06de56640148bf495ef2bf457b8aed1602277ca288afeab0313e424e972300621084b554ea38dca0b0c13b8ea2a73b0c9c510970b24d942a600d8023011d32e62fe8cb8926710144994ec980d2560265cccb9276e1b947649707250642a265cc3490bfa5b1407697072f5614fcaf785432e0e1b6c76486c10a560b0c372928306025eac03b86e10dd25894193946b2aa6588ca1b967f011e1094b94801918a6292c65c973f021e4e74b2757d789162912be8c8532006112c218900aae0f3b2437297d12e0d5f56222844323395f4e96d83daafa33b24bd58277010a1b9418e935b0bfa5f3eb99839caf9b012cb5e57c982f24d5c1ad57c78afe0fe4af74ec98d821b6c9af97c71d925eac2fe83490d820d14bde847b0602126c23197c907b65f2e07686e9021e515c0fb80b3097e0662be4d72b0b76179441557c786921b0476497bd0b761b6c9af97ab0bf617f4af7847b06021b842f286e52e56126c23c81eb02ba131c04780172b320f6c41554d98ae25362756cead15fd5f162208f5a9d933b2410986db2f531b0429657a5a40610fc80e4ec9af56043c0838087010a5ef413b86c11d913e6e99191b69d9b3b34bd48fa29d9b10f422a8f9a9d9311ec180834905865f1424b831d1d9a5cac37085fd0b761794bd28a93105650b42ec83db06de3b22766d72b0bfa16ec37485e52f4a20ac76685d907b63b2401380b328955f1616186e51d45) (q (ReplayFast.packedGroup 6 0xde4722c7b724961f0c3d483ad00060dca6b7d4a108aa35ba6cdcd351a62349c6b584cd1c8a0de422484551b3539162a0855d0a12141428187b724961f443e187a9081a0dcc3038003075a5fba6cdc5430a12140c6cd840d0c0e3a046cf8e8d2942391a6cdc5430a82157428485050f9a1f3c92687ab2b920dcc00183ad1b36391474c8e51294238da74cc5410f0e38ecadb8d289ad7150c28485031a7a15cc6b38607081a1f34925837908aa11246a0c43d1ac5349e6988d35044e15d46938d409a8b4e046c34d418aba011c1b997a90f5217fc919924d2fc2142428283d707a2354c1d6800b0146351413794591a81349e2ae8047087a150c1b98d6b2f521ea407e85ff249a371c6938e991ca21b042ef97ed09d611546c3804b2a3d5fb697d84551b0d5f8636085de9a4f349c74cc6c11cb30f442ef4dc78a121414bf04d319a6a371c6984d9b9b0e1e1c6c74d639ab234e46a794a11ab934c669897f30aba10f473e85431ac64bec22a8d9a9ac7142428285030966396441687a90f5649343e78da3075a103c2068e99013a03ec2ff8d6307ae037c27685de9b8f34d42a185012fda371c2dd8575009a113c22a843d1d26366c73e92fb2a3e12dc0de9400afeb0e04bf8c49307393916224844f1d1239d4a988e549b8f371caed87a92496142428384551b365fc402b806906f70dec72257f1887a39f4aed87a9249a5fc4bf9c44f1d255fc62a385450a861424282804b02424bec01884b3012a0eb472c4dc79d3215cc6e357ed81f6157428485032fda5f6ebed8372afdf3a546b38e5b0f0e3a02bf6c0410216358a938c61d0a0a141c20e8113022e49c46bf57eb9972050abf4d2df1afd360e22784551c864e046c14e33814a02ac3b74d359a6a38ca74dc5090a0e2d0c5a8838116a5368e28485050b3e0eaa1bcc5090a0e0de269acd351b46011474d85090a061eacbf3c7cf081a103cbf2c5ff2fc703ec13f57e1813a0eb274dc3730ac63a6abeec04d011d34d669a8e32afb304840184e9f8e1a149a725c70d258d372e0e28f229ad7142428197dc9a6b3a7c6e58e4b1a6a142428195db0f561f3c20780fb01fa5f646b54e4b80963a7c6e585090a06576c3d487ab24961f3c20780fb01121424283805700d20dec72557ddabb65f6ebd1840eaf53142428197a89d3f5f6c69a8e9b2fba35ac02985090a0655e40858e9f0c0e10343e687cf24961eac96480091c965f7e0348088afbb5f7469a80410a12140cabc8e9f25921eac3e7840d0c0e3a6abeec04100a6142428180fd081e1f3c3d592c925ca3a7abedc5090a065f6c20787cf0f56572474d57db8a12140c07e8d6b1d3657243d587cf081a4cfc3038e9eafb353641559602af9f189414557cd806a01f2a79c57b00ba1ea4a79923328815f2e4db8c97080e3242be1c6550dd5553e05a954eaf7f01cca1f57bd8ca619e2bdac70d0be214b40f384028053006c01480dca87f161c1ca4971867250fa47bd6a512e218f447b56a58c6e5a92313c62b0c4e1baabd8c43920cd5eae227908f887a423abd4d5db2f461032bd2ca47065d5e8e3e887acaf331a4c1a046a98d0e13543545791827a04fc99a4e0d9c1a07dabc7c6510c9e156abc5c5af2581183e2f584090c1d040e1048102a2c7458c8b9843d226d4d662fe92db08014afe1c092bf03e2100a081d35902055d8e0a886470df60d7c3cf87430fbe20c4a06947d088219bab3dc151090e59eabacc0f92e7f17f4b5e9250ae7b4d5cb9c57298dbe125c94145218dfa1482aeec7030d851b461c0944e8c231b4430845218416102c29052a78e0a17c49fc80ef2e52577495380692e1617c43b787050c32173491092df2e77083c36081ccae53042c953d70b01de17c43b795dd0a22083c0888e6b254e14442f89728a54f160cb9d9221254e07dc0419228ae771c142d68618ae1717c4382970b0c315ca638288410dd61a44953571788f60e92b85c7050be2174c2e685d72bba0e0c1c089c506da03bc3b785112e16156c071820f0dd64884313865903ee48a40b0802707995c2e2f895dd0bae03bc3b785cd070200a41e692290ab200b497356818e0a1862041c46d00e20e5a040c65308ed00060418001010153c629f854329e25a04215802107295c262d683ceae0f160c37556ef8c7a5bba901c437089e480ab77cb130c822e02b6bc22104f55af696d827aa7974f2c17f56bb89e256c2b5ac06d07255aae1048a2ead3b135420c9200852f155c2ac829700615a361b785530a8a176c1ec48ebaf4a46da474c8e911d600c2b3cc53f0a92176aa4bc409292d599612e827a87230e441cb806d0edd0236034808cab4707f405e9274ab0316ac2ed55218dc21b5c30c550b86524a02a83c70b24bd4e9637f93a506b951e637e86f3191951465b78b7b09b22a5a54ac4dd1529505ea0b80c6a7b300dca8553a78ad254b2241c4cf09054e762b89762a703071ca9053638df25cf298dc6912cf1493e32c96b48e570c34395514980721fa2880c56b2a0d3b2e38596d69d731a44b4e4af78cbe5992415c36d249d1d6e10e875a84535eac0a597bd045220acb1283e307ba13a443cc5fd2b3120ae43c86db2902052cbde882b10f25e6c11480fb261e51ac350916f1ea244dc8b8855f00824f6413990e0923b292c62997c3193121e643c86db2f564d7c272814b276e) (ReplayFast.packedGroup 6 0x34d422487870a12141428185e10bbe16642a885ad0bfe10343e6924b249a0de41d584551c6e39546c3843d29423942014ce2f092200a46a587871a6a104c3e6924d0e3636b46e38e150b5a1784abb86c11afe114c713471b88261f3492583791c220db43c38d350a023a6412f8ddf044616bcaab95592abe185430b86b71c4e1bac2c1855b0872189c70f44138e3603f46919579082636b238dc5090a06103a209c7870a12140c74c825f1bbe1c6caab40298f0e140420987e30bba17843828ebf292217c4b85802929820dbca6180ab24524a34313939b0741530675c8c9107f9524628485050a064aac75c8cf09d7f09f406f43b38a12141405185a707651f8e28485050a0616642d685af1c2a377c05183b30f821ed43e783791c221f8c06f80fb081d1f8e6488eb90fc5324628485050a0e140c67e838119e11f8e28485030bbe1c6e2ff840c88271e1c69a85090a0a141c38d85990a9216ac2d485ad0b5e38546ef80a307661f043da87cf06f23844209821109e64e4c2ef96992aba340431b8cfe8827142428180df2e1e03ec2008413073217fc24987b98bbe1c7e38394808e37142428285070bba178438684f301be5204a48849309ca33a4a6185f10801124671784910e364cfc6a5471b8f0e140c64b85090a0a1c6c2d585a90b5a324464a840127262faa38dc5050bba17842798c952e0a2faa248ce2f1a6a1e1c2808dad0e36348c24895e12292532c15582bf1bea35fc08f871f1a96097c6ef95570662185430b9428892336b401c8d350a0e1d7492583791c22124471187b91c3e117c64947b98eca1cb43ae87d70a0a141c30e841d087211040068e271afe01f407e8ebf1a9512463b287e31a6a141c2818667089a12446bf844502de389c72e8e048e3734d46d6871b1c4611346bf804b0cce1584ad68dcf0af6164c403924b06f25304708471b9a6a1c6c70f87b91afe55443ae924b06f2049470847b9824204949fb8e1105560de43de87670f7200fc6a5810b2a1d1ee62b0822c8e3734d42b085050a0e18742208d7f2b6e38441bc87bd0f721d9c38d841d000a044c08c93f729ee37d41638e04824b01a4a59845f0a96354421292e703220064092808b0936084ca1357df809a5302aa8c0432aa1368e28485031b461034be3c7cf0f815eae2f894598e121862938c7092473194c33b4e9b8042050a6f3d3811b3d36a61fd971a90271424281860704ca10343ea87cf0fa61d9c409880d252e17142e385350c721632693c4932b611e1e6d48d271bce1e1a74cc5090a0e140c5df8bad17865fd45de4e8983920b2c0a24de78d8238ac28485031bce38541e885df0bfe10343e6924b06f23a6c7084de78d82379c6e38d4b07ae58246f5c27d0bbd379e28485032fce1f026e9c5ff04fd1e1e6d48d271a6a14242818e2f1ba61e1c3e6840d0c0e38aa3c3c541249a1f5c6d18e150f0e49c470f4dd39a4e36a469a85431a96374c1ee85751baa388c71585090a0638bc303840d0f9a492c1bc8e110faa1ce49198de31a461efc6ef826f0ee2373a6f1c04d00d20e6c0474dd39a4e38bc69a85030a12374c20787cd249a368c70a87d50e721f5c9258da90a86150428285071c5615d430383791c2237547118dd91a461efc6ef80b52b82387c30e841d0882044cadd8d7e9bb30e6c64b8c992f8e148c30c4dd5889a10cc6bf95311c3d374e6938e2f0a12140c07d80fd1a4638ac2ba8607009a10343e6924b06f25f7c7084dcb802e02226e2d2390c824a5a6d4cd271c56349c6d48d349b7b10e42298e1f294235fa6dac04f1b9536a67138da9088a388a6d4ce271b5210e470f4db18f6a0de47084da98a86389c6988e2f0a821424282850308a635fc97d94a11c220de43db87d10f86103c20685ff1b5238543a38dc7075a352c05192c11bbd36a62a192fb0242151c2a28501097e36a41ea83bd1a9603f4691804b280a06eca8f4da981f604846d48d4b01fa348c02593f72a3e0d242ef4da98156013c06e4d3d87aa02ac06e4d318a12140c3038439081a387c3e6924b06f2384422984451afe52847114d279a6a34c46938d3d1b52011422785431d2a365c6ba84490f9a3a2492583791c8610f4a508e789b5334f42ae83730f561f3c6ba844f1d2935d628485030c0e103269ec5730a1214146b587a9249648cc92683791a7a0e9c1d6800b012a028c6d48d751bc609bca2c8dd29aeb10f42248db11aea379c13794591ba936c66f5826f28b237626bac5430a82528422f84250e8e09746ba82bf29b136a628485731ad61ea492583790892150428285071b8236c4bd58da908be09743a3925119d135aeaed844f1b8934f669e844f1c8534f62248e991b7a366c69e843d1b6934f620b855d089215cc2a185090a0635ac22f882d0f621eac3b387cf081e03ec69e83d52a264b9a69ecd3d1ac60afc8a44e998aba11242848503008210f41b987ab0f9e103c07e8d9b1ad636d26dec44f1cad36d62278e789b37113c7444d6b88be150c29f92e700420e5c1cd844f1a5d349e6988d350a86157428485031a4e35ac0208449087a0dcc3d487ab249649343e783791b8e10343038e990ae636f46d88db51b36370274cce811c8e396c7468d9b896635be22f84249ad734d421e8d351a62349c6b585430a82157428485051b3615cc6de87871b6a11246e08d6f1b62))))) (q (q (q (ReplayFast.packedGroup 6 0x15b401485090a0a141c2818a75081a01dc416938b195e1ea44e08c91249601e41bd440d8a0a140c1d98a750296076c0f5847b005234d40ea81df0d961034094842b08aa05cc3a288350922125c686863d0e3659bc6068301249e30b2248c5050a0632ba206c3b306f2052c0ed80b3079e07b40f5836f0f0e34d4206840308ca32441c585030a0a2574280849108aa10f40d88d8e82970ecc1b787871a6a142428285010a0607940f3852512ba33c40a5840d08061194648838b08aa10f46c781bd09211c6e36981d503be1b2c933449189f64b0c251440d8dca0fe423c414b87661414281852519ae0ecc28485050a06149467881e708be100c69a814b092e32ba0a5c5050a06149468684a30c6e18f46878c0d09ea052c10a41db876610344d5846306f2133423d8d350a0a14040ea81df0a0607dc05795c109221154657849714ea343431b8d0f09ea2b840ed817506020c349408c2c83b7076c0ea935c8923141420ec493092a13bc209ccb50c6e32ca206c0291cfa10f469a43b39a6a00a41db84b307650f0600d802d02850eae164923086f334d41bc83bb07820eaa1dbc0291c550eae2848503198a139424a8ccb0c6e33221bccd35075616c42d98378875714242828503076e33c424a84ef19e618dc67a4379805234d428083ab0a460de21d9c43d1cf90eae282850319ad0de63758461024b39f421e8e2a80db117c25995c10aa21092014c3b306f20eac69a802900da1414283840d1a96104c70a8d750f9a1f5c0928e1f0c3a10740e5844102265adc6bf412588be0492209c6071b4510361bc83ab1a6a00a403686070ac21424281840d10261f543e98dad0e7220346f18d230f7e377ca80857b04de373a1d9cd35005201b47138d35005201b421c8e1f06f20eac30387870a12140c698840d0a9618bc3ea87e31bea1d9c69194cb1b5a114c9e98d7e86f334d4014806d1c2200a430385090a060de43db87d108190eae69a802900da181c2b083ab1c2215e41bc87bb101a16343338e22875734d4014806d0756388c2198e1e875734d4014806d0c0e158428485030756199c6d1840d0fa620342c6857b089a111470a8e271afe373c6ea84b3267a04849138e5d2e9a109a1d5cd350052388c036c6070b7615846ba97a91b4611243e687cf24961eac1bc8455259220b4227843d0066010468c871b06de02ac0368dc11c7e364c69583ab1ce901b621e844f105a140c03683b31cf234a41e98dd8876702ac1b7844f105a115422f81251ad6365c69783ab843e04840348030824b141428383d309663332036c43d1b0638ea014cd350ac200a40368e2f08923a342278455087a3a546cf8e810756117c7238379249604943d48e5b06e601046a243ab8242109c259938107b901b6014806d07ae35742098e2707aa385469a85090a0a0ecc2cc8551075636f46d887c0876700a46ae806d082634d41eb8e270872387c2298d7f02420f5470a87870a12140c6748ddf07661f043da87cf06f2103c2068e1101f617fc6de845f0bb618ac2138eb9285a5072209c3d507ae34d42b0844f08aa10f472b8d971cf204941bc8e432942152c2a887e319d234bc6f6882d24f20eca092c5090a0a3912036cd5d005234d42b085090a0a01b41ed8125082626f41bc87b724961f0c3d48373000601041d68d52882734d42b0843d0826115423d85090a060dd422f84910bfe10343e787ab06e620b40208d18892334d42b0843d082611543c384911a8234e46b181210aa2109c27485da892334d422a87870922361c2ed812109d2109a209cd591a823942092cd4b1c2a371c3e087b50f9e104c69183791c220e6c03481251c3e1104bf449bd9a9e350471b406d9aba00a469a83d11ac2389c21c8e1f08a635fc0908d4b0a12141c2818d9b081e1f3492583791c22117ca5084270a960ed43f189bd19d6084c088806d0731366e090856101fa348c9fb95791b5a00fc0928e1106f21ef43b394f7059e3812092c39b024935862b085090a06113c22a8d611b2e01041b987a90f56492c3e783791bce103c721804b00d203eca944d5d805234d472a8d5d07a2366a6aec5610a12140c1ed8d5d0892352c70a8dc70f821ed43e783790826103c22684331c22348c07d8d7f1c3e012c034951f011613ac2788c909cab0f5c6cdcd9b089211147134d9b9b36388a6aece231aba350472a4de79ac234bc209c5090a06104a674c5090a0a141c28192c10e8e49446748c9f092633c26b3c7d10f6d104e07e840e805334d42b085050a0e00a42098d67008211246a0843d06e63a3472d8e810f52113c9258e9506f212cc723845f1999359e01484131a6a10f46b38e81089e3a5422a8de69a8b0e9c7408e952fde12cc2a892fb08aa367a6a0c0411b8e49e41b94ad3af460dca248c44908aa10f42484ad18c2a1baa209c7871a6a142428385031d32104c6a2840f081a03ec2ff85dd2d8a16642a885ad1d7e037c6a080bd17d62b44a018ad29d7f141428184f31d72335a6a0c4490a1214146a983ab0f821ed41bc84551a8135162b084490a1214143e687cf249649343d5837906e620b422a803300060104227843d075a12442ee871b1a8a346668c8d589a8b3c8c05592ab254e037268ccd631a9e34642a58d5d0fc70e6ca59471b9aa6395c6a28e50892315442d68e511c6e3954a508d868827) (q (ReplayFast.packedGroup 6 0x1e8439e881f0202183c05c85bb07bd195e287865699eb4f541544cf388de0e62677c333055133b610980ab08021b6c2fc966929010e7e1c0839e99d730e4540467180965f62308c6f70f3e1e84418881f0c2219c252dca5f2b2a296a674c6f503061364a934ce781ce525a28fc65905fa0bfc1498328895f147c9f684ae99b34ddc0c0944899ab098c8734cd3896a1092666cfd5087e44f2663d7ad1de532d631b8b14980f5a946034885858e0ca2441c885110600c2659d779040a1d0c3cf8a2e94c732ccb6c8a6299670c4418a8a14995305dc532c20527fd289608c97ce93fb16b41e647bb840a5d8a248d67103ed107602083732822030a206c3db2e120f8a1bdd5b103921eecad884f10422497c36c840d06f61bb4266948f2a0e13cc2858513195212440af810b029a01dc07d819b0bbe27f45128c6d18de31ac51d85c1091a425c7c291eb235a15c420e4a25944a338c66c8a6319ce0814530c5c127852896512835d0f3a20a46598a6114ca18dca1a49fd973e2f1c50189fd196712349da4ca98422497c36c837b172e103410f8ca903d6061c034847699530844a83840d06f61eec2859645020e07dc11a815f02b2150c41d842b2fa208aa248cb9708ea11dc034849102525c4c0c34c918ae2159489d4c7b8ad2158c2b6921292bb158cba7437bab6213c4a4784f30bbe0dea39ac43108923dfa060c03f045e1cd4060437bab6213c43dd80fb0336144c63d837b23d648348d685631922107602083730f621eac39c87cf0186103c04a809d07ca0f248ec437b92ba56c427882112a0e103420e8c7b261e021407d85132f3e042c1bd9159226e45bc7a8860715a70104569841486f703b41089507064e0ca41a182ab0422142c3dd95b124be32b4bcf836d0db613c4a8384f3123a061c0fb82e904f6553c9ac95350a7e08d41bd4c9182163e1263dc2112b6213c4a838a5c883b0e744ae437b992231ec654837b1ef610747c3437b807e09941bd4ca9a13210748464c91a3da10748ef4a5d94ba334c2408a6294bb11fc2468a5c98f7474c20e91da8923041c0fb441d883a1064248495da91e56c427884f304221eec285895d084e041ca2b495d8392177c5d68c99193a17044ae491d84465b5a206c21124be1b6cad884f1291e1eeca8384f3002a005c00c80d3010e012c02680ed0bbe10345278427123a513c1e48c9118f6420c83e9095212e331c83b4c919ee23e0ca688f8498f7177c5d6826512b91036108925f0db256c4278950709e601dc63d8477286e103263dc21124be1b6c36c95b109e21eeca8384f300ee142c63d9251287e57bc13d85490a9609742158d1524da1036193840c98f70f34aa7855104f610ac60ad26d244d24761c98397080215241e6440d82be103441d8495290d10362ef81e5123a541c20691731eae417c8bf8265177124760a6847b123910360f295070819303638685f30dd52b7e0ab966b14db195417d4a2985220bda4e0cf3721d641bc12f8f5e937b15ec2c8495d92ba25f680891ad087e47ea4aed009089610d48d24209840a08244be48478af60b642c9880724661df4120800d05151e263c48e288437086c04d87108f131e2474b483587ce2d12417c01f1b951e2622a843d0f1236623c5d41310591e26ac38e7a85831bd418888390f3e5a3c3ce423f858214cc298823f04a10b0690e82c10eba14d492282508583598490e42838c721a243778283060e1e2c41e86ad0c9220bc3c482c1088e58a23c5c78b0f2a5d52409c52125465ce23f1c4cf28164fb442547dd89aa212a3ebc4d728351f560f28b3316861bfc38086fb16b22d5caae8b5a88e3194c23847d38fce1f723e6d6e302e91f062fd86ea8f7f08049b447bb89ce56c20c8c19503211a56251849d07021a52294c2130a511ed63da8315061628a23daca41061a30523c3c6ad277e548a34ac69508051d1642387a5145d1c6e1d084a2824b30cc64240798bf20e2c20140299a6a00a403c81248da71b6c36c92be8323064401846cb841e1f220edd3c106bd049674584491c5501e628485050a0601e409281db24a233c234cc3fd07fe1b9434ac1f108f1076e0ed807924a1104e1fe83ff0dc250620edc5090a0604942838ceb1a6a076c67c863719ee125c650437ba97e4a5a1bcc1972761076e2848503024a00a469a837909d23312092c0291a6a04942928378824b0494385852d024a12640ed84e30826141c64941db824a126420981da824b104c23d80291a6a1414283837b19fe29b431b8d0109e62b7c09b8125062a31ea1bdc41300f234d4283850106f64ca420e437b8a12141c1bd45018e0e140220eccd30c6e3352209cd350052124c24a841d0d2a14141bc84e308251a5627783788a031394ba1931a883b124c20e80291a6a14141bc84e51929124666c863719b5107624984951a6a103664d863719390ede34a86990ab5077e2f8876e824b1b4c0ea81df0d96539a03cc07900523a4c0928d34876703bc20143799d2604962278e2a80f334d428285070a0601e4092837919fa13bc680863719fe126465443798a12141c28184e3076a33aa092c0291a6a0de4259812486f733b431b8cee86f301e428285071999076e2828507195101e603c83b682971d9c880407987660de469a85050296076c05983cd083a0ecc1bc814b03b602cc1e683d31a6a) (ReplayFast.packedGroup 6 0xd5c471836d06e2141434585211f0e25644008805103a1e64745860f120651944aa84190fad183e282896712b2238c7c38801103a1cfc449860f11220c340a793ae8faf1f5c307d39b115625341b7916707b221bc2dd860e90471064b49452192ce238c44985211046433442f85eb0906133c45f88ff10d30c2cade485f92ce1484411885f080a1a2c282835711c6224c24184cf0a321fbc400864926d1217e866835711c6224c24188ff0c9258148b388a490471a2c282835711c60db41b78371090621ac42f8649104620043f78f37080a1a6443448238bd63a2c4344521830a1a2c1ab820b0816381c47188930a421fbc28284cf285a208c32488010bd63a2c4a44823912614843f7820b28a220044118665102622faa16c8930a421fec3f7820b06da0dc4a1694511002191423c814d0eae039ca1f54518bd650fe74588fea85b224c10588bf0616204a281c96706ae238c1b68371287e25044a191d3127e219c2418503099e1a2c965942d1279512699688bea87f433449d850912ce0d5c471836d06e222fc4a0894323a624fc241820d099e1a2c49e8851285b51943f795d311f93f661f38fd8a8370dc48c9845523c95066800843d1fb93f661b68ff1087a3f627f6c36d06de0dc47f98ff707ce3fb27b4c4551ed2071c7f9541382864002a08c43d1ef1500e2e093c4a7ff16ec9e253ed8056007427993b701b54f0610396109d2f101474b493590ca101c205892320ee24d299cc6f91115251699c8944a4c72154866888685bf517493182de90af07ec1018856a7630db41b8864727613a4e1b78371100252643438e92a5471bccb5592a32dc94efe83b89509f0f0db41b886470c923e1a4a9c5070a0a254a43fc36f06e221fa47fc36d06e223fca32894890bf0db41b8885ea7770db41b88151029e46929d8c64923494da61b68371119e519445a4ebf86da0dc432386491d7d4d76268893ea2d70db41b784051916248a6cbcd97089210c48b5531b86aa22fa749c95f06f2244a4acc5eb126f3a2c4a64893926e4da449b889309022202449c47f112611ec9ce493792b211ec749931b26ba499c498848f126d4d761b6839d110125669ae895508f6155c2a285530a9a22242468959124a4e767658ef2a6bb155c2a285530a9a4d729cdc8ab09ea2502477c5570a8a154c2a688ee91271204449536988fa1204448535d891622229acd4b92d554cc601780250056007443984f111054c6e23d8b970db20db41b88473acba11ca873d05f21ce097c7ab52fb8d0e1bd435652bf817a549a956c1ef0dd53d766c78f5ca55709947a852a7a6624834594810b25f14a36085827ea4f3195417c5275a46615f2939c37909f949c688682b522e523a6015802f004a0074474926786da0e72909c6f325594836bae88c2a3a717ac745893aa31b0dbc1b8918d087a474a8fcc56904c61714949882ca3bf57ec03f51d9894e52ba2bec57d2dfd46b6809843f23f94696483946512b5459e875802b09ea035c20650eb89d23a62866c36d06de322a84bc47b2fa142562788e78a0ef0db41b78e7aa0df1014866500986de035c27a83e09ff30bac124488d890a4eea43fc88d06f221fa484c36f06e224241bc89289f0f240ca3289549ef7519447e4f5f8b82525242fc85f28ca21aa79bd62110a93c8e3c6946c9de74be4bae496d89ba133c42b8e7d10d9259e77989670dfa25b2779c6f70df2259275fc89b28ca229a74cc36f06e2556a74bc5eb2ee53a5624b8e938ca62e5a273c4e71cf93a363298495172d3a2e2fe836d06de0ff2740d1f9235210f49054e7d831a50ba73dc5f107f939e69f5968c9ceb0a3c5364e5d8fca5b1a72dc49724e1395e0a887430fbe503421d84589cab38ac5ab4e5189c22b5a723d58b03992a5654a94509c8b1bac25e8d0c9c871aec35a86ea9c7f0f443b74e3baf46104271bcfd3227610fc8b34e2fac7a2a3a715ca912c7a2d72714c28f0651389e2c1865f2961388e2028b449c3f46548f684551ff13856800843f23c9384605983ce9c0b160c32994b09beb12d434f4ded8426541a182c30f060a2c5a2d4c5a90b561baa6f3c4db16b9378eb1e89809bbf0c4c5834dd989122c3a6eac6d70c61373e25984fa9b97277c57e8af1150e2c04581848f2c79371e9288c149b835cbc5e14dbd825649b26d8c7ad2522171a6d6c70b2685340e2458d02878b03cc1e24727ab0a4e743934da3a12a19a484c4d9fac4e282a6cdc0f1016607da6cccb5713d6123c5ad4d97a26a10cc89f4d939fd211147f14d8f8e6a3dec21e8f869b0f02d41ee4d838b06194c1cc4d7f8caa0bfa6bac3d5293535ae02283729ac745bc224917c9ac315b42b1917c851b187c14640078ac6001a6aec0411ab3158c2bd95ea9aa7416c333905e8e631c1c2778526878b0f143b745338082026c06287310e7249143d882510a660dca6a7d281266d352e243815124e659ea6a2cecb011134e62f897329a6b1c2c24a9480908f187c15888469a67197cb4a4d319a665722697c4b3135534ae1c083b299ab45fc66a8f569a531a6c1a04d238af653f260acc15266d34662d984b907993436313842a9a030aacb774cffae22116a67cc4d924e933de18493e08e231a841a6423b8efa086430f81150ffa1c4411d8df08e7b154421543f58f461f2c20485eb01ce0fd407384090f46))) (q (ReplayFast.packedGroup 6 0xfb41b6836f06e2183c3ee83e90422502429686db07fa21141f391c9086e472a422d68d12750fa630788450fba39f41f688e306da0dbc1b8886712824c6c4af83d909aa5a742dd920112aa0fa434c886c90cf183c42287dd1cfa0fb4471836d06de0dc426d91cb24020f9c436907719161a6484f840b2d1a219a436c8870832252a422c36f128e0f6c06b8e7910e25a344b48407277d1f761b088e30c6e1f7448b460f8336129c47184cd0fae183c27888450c6e10f422a8969112a4ec4449836d06e2081c9dd88510fe61d0c3ef817508b60c348d2484583361f5c30784f107da238c449836d06de0dc442291fd23920f9c24e84570d32221a422c19b0fae183c27884a707da238c21f884510da106447f484586da0f9c0e48ff087d30fa401484a9108a4ec44b486f9263a2412422c02911261bbc3548845107a1fdc4008f87265e22fa307c3ed0052238c449836d06de0dc44a384f7127e1bbc31b86870c1e106449e94650d3223f449d933106b2192418683e92bc9183e01488e306da0dbc1b891c91d0a0f9c49d90770d32250c49e93310c1e1f84a3e47d786c20dbc1b8887c894f0d841b783710fae129c43e84a70fae0fb4471836d06e2243c31b894712c613c44b4896123060f9c4a890cd20ee21c4205896e92c318dc2668441083224044ad490f894e1f5c1b6836f06e2461c8d3886d0832243c49d86991279243e1b891a70fae129c1b7836d230e21b420c88e309e223fe47f9077110d23fe471890f110f254447f894d12a6221a487c36d06de0dc4866869910d6243c4aa486d86da0dbc1b8893f129613c486690770d32257c436890f8816427a253c7d707da0db41b783711cfa25943ee91b3230e469c253893f129641dcb4647d787da238c1b6836f06e2243c4b0896512ce18dc456942b09ae46848c2841907ce1f5c4ad496786e246cc8d384a711521384a15496586c2238c48b89110c6e13548d9496186c2238c1b6836f06e20de42098917121a18dc8c3490f86c20dbc1b8890f12b349cc485490f91c600bc00e8371121e469c31b88ad0286225409b8fde921f0d841b6836f06e2243c8c3895909f60de44868913122b433483b886190c2102c48a4959921e0dbc1b6918706c2238c017801d09c6255c4b084191152050c4ac887e92c3155c01785450aa6153400e88a7028622244acc1371fd1255e1b6836f06e2115c34c88ff12a22294b7b8886921f0fb41b088e3005e00741b6836f06e218dc220891706f2258c20c895b0d3225440a18fd887db0d84471802f003a0dbc1b883ed2316464431b84390882245c4a3890f1fb60de44b1841912b6050c480c36d06e25194483889309e225a444a8905040e4eec186933a87db0d841b7837112b2255c8eb8437121e0fb443ec4eb06f2242a1f6c37106de255c8eb8437121e224c8ed895907da13c449f891f0832124c49e43ed86de255c4ac837123ae10dc487843f1fea071c1b691bd1cbe224c8ed84f707ba16ec01488e306da0dbc1b8849d28ca1a644b086ef10fa3e1c4af83ed129921f647186ef12ca21f448082070d524d1c428496591c61bbc01483610c92254c443887f07db0fb49a686a892a719244a94961912625a444a89070df2081c4ed495792b2238c449836d06de0dc431b863b089e463421e8947121e46ec278895712d254b444a849d0f52115ca3289052496241c3f9923f1e452566017801d06de0dc44ac843d08aa050c7f94959805e00741b7837123ae10fc0a18ff492af0dbc1b8843d1ed1243e1b78371231e475421e91dc8a331be428c48f986de0dc48c4843d2399231e1b791d090df46748f2843f282519be324830b0cdd21a61b68371121e519447c47dd868623da211c143260d0d8646383610846425443444238fba108a401c1cf2f49108e43788e312ae108c45547dd92ae200c73e896112be13543ee48039006255c4718637128200bc012802b003a49fc4414953861a4c5a401c4cd09d6238c4ab84230fbb255c47186370fba1a241ab836d1f0e257c4818505030a254c9c3880312ca41dc4a696c907e20fa48e348039f0e1bbc4498959100620c4b60830d1121254e31b86ef0d1239723eec36d06e251944a988e312ae1bbc344835706de18dc4b089551f0e257c3ee84190f32475c8e4880507e225644a6907712c925864ab88e308471a24211943292af0d84473490590a2081c44a489b92a241dc4b7486f833621a61b0885f86560d423ebc69912a10d861b090eb118d140e102973886c3140c1b084f309061f5c45f47bf8df61efa3ebc8e30df6224c017802500560074451970111051efe18a94228e7f3d64a088f6e8c1f1bdc1b6837123a6201432386490a433dec49e450386c224fc241c36f09de4fb41ed436191c60d84241895f0df2224c1b7893f0bae41dc4a5850310da0f7480483d9017222a426681810f7d140e44996e50ff622fc3d296aa8907140c29088bf099e238c449836d06e2120c49e946510d223f2290c9410a070d8447185030bae06141b783d907ba13349cd80b92a5622fa281c5d706de140c27a83d88a07133c471848311260db41b88503114e519444d8869117d140e449944886c3238c1b6837106c225944b08483099e255ca328905117e224c43443618a06259c290895f06c23a2c4a54361880a22fc44997490ff61e941b0452192ce) (q (ReplayFast.packedGroup 6 0x740a381390c1e3f647f644ad86da0dbc64582ab02a600bc00e870b1d1a12649af89251102248c0a38633027212b4494463b82720dc4a0c8ff68c67126c271891e89870fc4202840b24c6130c2abc949219a21aa261c3f10dfa074c449820702a204e4ad04413a2d624d20a4c37106de130c36b942f03c614b474c8e7d06da104c1bc82ab07e200bc00e81490aae18cc20288a514e62542319c2ab003a00bc0a4896914e622aa2abc5570556151400e802f02920a9c9188bd48c1f0dbc1b88ff31fb610f47fa454d83a6224c9f0452183a6224cb0b451980ee5e1446144e780ee5e12257c7090ced12b620c8fec87e3237c13e83f11185129e266896c88471954ab743f38c9a208a1f8c36d25f20e820e9c87702a6074c1f883f3094e48341b68371084612a6a32849a894f009400e808f07e7074c18081531d9622fc1f988db0caa11644e188e689071b041ed41d3a5f2074a239ce9502a5074e0e9920c88b31c0c33c41d39186054c24c849703a6224c45f88b7119e236c86287e31132234c73e84cd2605108e45f83f3861222d20eec7910ebd074e45f8309116a22fc18788b103ba074c45f8153060239d40a6834506e20d541b783791126234c42d88e70dea0fcc46d926b068622621f9c15307e33b2c46141dd82a622fc18780fb03ba22c41a292f911ce48341f888db0932230a1f8c8932545077674588ca83a73a2c0e980e71195074e45f8309116a22fc1028e8b07e20d1446588e710b61bd413e836d06e25194467836f06f2234c1a288e711be230c2f5868703ba07640a988931d96236c2688405095e10641f981d308b10fc645f830f11610fb632a82fc86c71c843a481a086c31bcc28e415386c622641b0834702a50d861b1887707da081c471815306c2224c485889d07e243ac48884cf10a21fcc3a1883f02ea04e41a488f287e321dc1b0814f02a221a21b1c8e310ee22fc18a88e307da1be443b836306da4f6c03b871b24190fa628283e887db0d8c0a9894121d6257c43b83611226238c449834711565c0c45f43a98076477a1b1c36d06e20d8c0a987070752124c23943e9826e1f321d4c1530906247a1b1c153090613cc1b18e8b1276228c0178025005600744418143026e3fb21b1d219094d054e1b18153115a108c1f4802f003a22540a1813728323fb20a9c15306c625a484a894686c70d84256836309c20fb41d484a7095a0d8c270909511510ea625488e30c6e1bbc211850907d20db41b886870d52231c1d48e6f107a0fc440086470c92148447183e90c6e13548f888e307d218dc256802f003a0dc4278886e895b12a447186370dde054c211850907d20d841b6836f06e2244c98d8f8706f2257c35491c7107a3a4c1f891d089530dbc1b184cd0b7613541ec84a687db0dbc1b8837909ce22721b1c8e30c6e0fa4449836309521a1c1f684ad092647b2256c361121112a61f488e30c6e0d8c73788c708460ea41f886ef0a120db41b886ad107a2004322864907da51945cb849311f50ea61b691c686c7236c0a9c3e911c6224c37c815311ce136c28c87f110520d8c45f889311c60fa447384db0a321fcc41883612d820c541d4868710fd0ea6471889311ce0fa426d85190df2054ca1843638d9a1ab20a9c8e30df2144c211850907d20d84449836d06de0dc431b863d0c7618cc47b891727620de44b184cf0a321fcc3fb87df11f20ea40a9890706b2208c4ad8363087a12a48c083f110090d8e1b8836f06c2245c1bc894707d2238c8f0941b120213ea0a9c37106de245c1bc896311260d8c1b69465051e256c20c91bf08b6447c1bb81530eb5129e1b0836f06e2242c1bc893e8847108c1f4836111c6224c1b78371094e12b48ce91e523da10dc21f91f128321534377860f121a25341bc8519129613ec3f881c710520f742dd86a88c1f0db41b783710d3212722a6c36d06de0dc448b895106f21a644b1841912b512b647186370c1d129e1f4836111c60dbc1b8890b128e25041bc863709b613dc8f8442391c60db41b7837107da1a644ab893b27d613c442243ed87d20d84471802f003a0dbc1b883ed0c6e245c4a3895b112a0de484a89630286412445643ed87d200bc00e8371233a479421f8437283247c40a187d709e2486a1f4c8e307da129c1f48423099a1f7443684ad087e219c271886107ce255c2a686f70dde226a2a6c8d30aae15142a9854d06da0dbc20c895b1292229c4448c8b10ae5aa2430c43f005e00741b6886090cf129c256843f0fba108c1f483ed06c200bc00e836d06de0dc427d83791226245448683e710c3050c7f844ad8fba108c1f483ed06c20db41b7837123920f9c25684fb06f2244c486907719162182256c8e310ce129c1b687dd06e247241f683e707d2108c4368957095921b61b0836f06e22562256c371005e00740a1900b008a238c377836d23920f9c74284cd06c2138c438868710da12b43f2883d0d524b243d4924b249a38b4a638fa704de43ea438c8a9026e21fa436c6ef00520db41b781830d0e22944398ebf114e0ff4a3e85e52999219e1b687dd06e247241f683e70c1d1f761f488e30c6e129c22a843d005e007430781431fd9183e745895088470fa4253802f003a0dc430787dd086e108a3eec02f003a0dc490084510286402a307c02f003a0dc4227843d08aa050c80243e9894e) (ReplayFast.packedGroup 6 0x247e30e861f1c42563c6fb4919a7fe186248bc50b0e0e1a4c2ab44e589ca4d7a48ac61715a1244e2e785d50ab5244628682290e061a4436186eb121f17442ec88ca921b0124a00490b9216122424589f6921727cc2468b78921332942478a4c920f06fc049490587a65822481c2bf1f752406348963e91ff089410f822321b20ab482148f9a4661c5ca9d82d711f123f624396a691f71c2c9bd48df89b2237a47cd4a50b25165e0a781510b2d239e275818d11cd23de27580d1077a0f6a47ac07129a523ce26c95a291df1bf49bc48ed915a0732474c1870399239e107934491cb4c0c59b40f781ee00c2471c2432795237e0c1934f2cb2596a46ed2512f7d236ea7a837c91a7029cb8a48d182720c3c24081512cfa0d6a467c0cf0221165eb0d857c8b2b165c29885948ce300dca5a45578afe5c1a1f9c55707e5007600e8670876f00741db4191803a0642466c01d27c5061e00e818691970074bc748c9803a5e42463c01d2765230e00e9764917f00749b248b7803a521245ac01d28ed22c600e929c915f00745fa48ad803a50122f6c01d0bd922ae00e92c29153007495840e3803a038a453c01d2455178e00e85e280630074018455b803a156a452ca19162522360a887011119006e016801b028d228e9dc858c91430ed4409489faf36516244ec6d92901226e49089331259226626992ec912f13649e14895840a5f22411c82307b9224e6998326912312741d144458402484a0e9c44503a522260778e3e910f1594a7b429d8ab20a72256c18f0959220e18e8e749103160c679487f8c56334a43ec12719dd21de2b8895c841b15946ee4209841a0822439c50b181921c60ab8a2890df0f5cb04486d8c9e4a0a435c70128f117d60548970878b17d41e248698052362a433c0291c3521960148e6890c700a47054861805236e242ec0291aa9216e0148e6c90b300a472748578052398a42ac0291ce1214e00e808b2669214695d83b28d9307ec36446f98df25bc2425c30f2dc1211618a964e853b196414e483f8bae5d4a065c6fb0195208e1f184eb079d204e077876e90070894110814f02a222cc69988cc8fc714b40f282fe8fbb00a46fc47d789a61fe23e9c6890dea525440193c48d631f0ca63460f891656f22a7c1ff278903ae699849c8117153c04580eb0fa6101c42c40eb8c1e09f4464840511b9022e2a7821f04461f5c42c827d01da247445788bb11ba1794370820d01165dec79d85c1118a042c06b88e501d60d2a045c08b0d62234444b84d326cd1f5e45d854f2fca1f4c07388dd0e02087c11188af26ce4ea405c88c51eee175c26d88e48fa7183c464454f8a9e235a3e6c4892d0d1e46bcc834a8da71c149fc410381ce040a359c4db26cd1ac611282232b991aa6106906e8c7b08a41a5454f918a153c31e93b701da247436d935f26f6133427186a88d5b042c1ee46a9912e237445d88af11ca23440ff8a608d3334cc24f464d844a088c0f181e70c9a0d02301c6030da91936370891c8c7b23142a7827e8c77138c1e7454f8c1e15642a385550442153c111827d0be61c349f5827b03ce4fc429684e30c7618f4b758863113e249c48c8939017a33a231ec0230a9e5a6498c463b8046006c04446338e1614b2307c0f90bfa24722abc7d31095154e106977a8a9b11941cb45458de2170435545218de23d7a045c197011514662fb827a895f12bc33e8655063d139e35986c50d61130e24792d8895b0a641a044a78bfa5c8a241ccdf19921014671447388be4e32217ccbb15921364657441388a210fc8b243f18af615942c943e98dca1b6c33b43718ca216221b7d00310a6425c8d641d3889210cc8d04153888a110c21791a68293135c27084dd1a1d022e11282230d3a0d02017c6d3258d00ae4b9835a803b230c0e9802b112622fc1f8820d1026007442e90cd005e23b2015c01d11d2054c24c88ee803b0074273802a803b00740a488be805722fc045801d040e0fc40e988930a4248540a48813080a1e7c23992a50aad0076045802b003a0fc40e981531186126447a851906de0c7445f8903040a5cf42a6436f8a32022c1f881d311260dc4bd688bf0dfe32a21b6c2052e7a5032045c02b02a6022c44884991101022e1f8808b24c6101429088be811703ec105808b117d05261f884130a41022e1f881d3112656f440984a680570fc42ff827f0a8a0fc42ff855301161774015920d06de042c241408b82a648341f885ff06de3a2c45f827f021e042ca8383dd128224ec017c4050a4100ae1f885ff0a8a00ac2a9836f06e2176c017825d06f215142a983f10bfe176c449920d03a6054c1b7827f021e042ca8383dd1282251c9ae97c0805f224c9534025a0ae45c413090e0803b007404588911126074c0129617117d007601282ab005e00740a3863a8117054c04584992739022e00e802f0556051c012863b110100960a98025003a0524906836d1bda3bcc045436d86da0524933436d87e2104c498414987e2074c0a9889306da0dbc0a484ad0e163a3424c89252636220443281510812080c491891f26520ffc9bd892901ca0fa445044ad89860524256860f126d130e0a483f10826102c23984a7098512b61f88855081622420a4c3f1095a0524202860f11210526256836d06de322c491894d08e6130c26684cf0292252a307c2ab005e)))) (q (q (ReplayFast.packedGroup 6 0x3f7a514c43708723fa250cd787203126fe07c92f6937302c40fb499d975a590464c467f8ca6125c33f497392e605bc0b48f9492e73b0c0b58eae91eb2d7c2688b6483d307a447a496f83d25002486c1e91219155e0f4855691db07a4476491583d224524b6c1e91b3516a60f485a892d707a4722496983d234324b3c1e91c8512460f4849092cb07a4a03496383d233d23e0c1e90f8125860f48ade92bf07a4656495d83d250a24adc1e92e3d189e0f4862692b307a49aa495783d25f0a4aac1e9294d25460f49546929f07a49ea482b83d220aa4a6c1e9289924e60f48d14916307a4458492583d2515a456c1e91159247e0f493de915707a4988484183d2495a408c1e910811f160f48bda8f1307a493746eb83d222aa36ec1e92535192e0f49260823b07a408e450f83d21baa0fbc1e903ed1436521847d147d142e6c2848b1d49116e0f481ad24c10f860f488f507290b46385849524710a1e01f803d1f2907ce01b80fd24d107a6287828703d107be29a83ae83d3143c0f981ef03d234ecac48d5f25e2198c6ce82d11aae3c1469f41e992a2143c22d81f306ca07a41f087890a1614346ce89bf05a2158c0e384f907ae5adc08f864b1b6e25346e48dab0f8a1894ac686dd1b651f1628781f3129a10c46e146e78c0e4a2a287c1f3008a143caeb8d9c8a1f143c3d587170c9607cc6ce8d570ac616446e68d9d03d2116c30395791d41143e32587ab0e2e204437381f308b6142c2878d9d1aae3c04a8186630cce12743e281e8902307cc2b6845b03d2563473f85771b3a16442c986070cce1f1674795791b851b9e0f9856d0f561c5c325845b03d236cc6ce8d570b22181cabc8e488c9707bca6c81f288b724e473381f308b61b9c732445ba5e2198c0f48d9d2b1a38e40f981ef28fe36ec21f82d08837106c325845a8dcf561c73984551b19144666489b9080e337a0f9c3e10f1207cc3e283d703d224e4712958d1c2638743738e1707ce367467d88110a2236ba46dd4a92b4914466ab89391c6a07bc1f0850b0a2224dc3348b612b7a2cd2408c1f32af207a23e2c1f307c2528c3c447598092042c374d2cd01b907ce0f489391c4a56347098e1d0dce385c0f98e35123e38c42b386dd8b3e0f9c37486dd0a22367430c8d570c0e253c3ac88db0f8a002c1d746e79c3a07a449c8e252b1a07cc71a891f07c21e24acd957512a237847188d4d04c616846ce8d571a262044a6d467ba52e00fca5441e983d219ec6d7892503d219ec69f8dd1050d19ee33d80390dce07bc6ce8d5712a919ee6928957124a19ea4abc4551a6d2496373892503d207bc6ce8d571c3a36ec0238955aaf653124a8c3e10f12143428892b2924b36746ab81e9124a347c6d7803b12a2158c1b987a90f56492c919871712aa10242c8495583d2347ca9e87711b1124960f794d90aca355c0f783e10f12142c2888d25124a45243af87172a021644718840b08120f5c662492583d207bc6928daf124a451a4a8c563124a57f2373c6e71c4a07a46e181ef29b1252e3af871729f11b9e373894a929b36fcac38d70927338f449c8e351b4a10c4ac38e86927338f422484332b5e3602373c6dd0dce19da496c03929891da601c876883eb101c59a41e983d2142c28781f512d612745378d9512723a4469680371b3a158470792e31c82110474e8e7683eb07a436e86e70cf107a6552957f0dd207d436e81e90c32044413f41f386ca0d9c70941ef83e60aac9ca81f303de0aac37481f50dba07a430c827f0462591408841f385560f843c4933d03e624b44df82bf260924b64968dcd088235c24a4c2652cbd19ee1438d1a80ff00e402e807e83e7105cac3892c83df1b9c36e86790cf6143c0fa81f30a1607a40f78a6f093a383233dc67b05a20abc15e896b0a1e14347009583260919ee18086e70dba19e497883010dce1b744a4867b1297142c2878a6e92933a4415d8dc28d030b2c340494393d20c3c598493983ea07cc0f481ef127124fe00a82488297052c3de478b81fa1e2a498cb85170e13445c4492d8a1a143c49695831262364249cce0d1a5a059c6ca46e3a9e657221f0c3e1099a1b8c36e850f0a1a144436189392e12009c213893f129a3a1a49fc43912850f861f0850b0a1a052449f84cf09aa2b9a49fc50d0a16052457184db15c124e61f08939129624fc4a484d70a1614342888adb09ba33c249fc3e7127e10e44a6c4371c69252e730844f1c2d24fe4a5844f2b5e24fa4a5ce871d3a39324a4c50b0a1a144456e84cf15b524e649c8e652b0e39cc49fc453137d24e621c8e72926f010ca6243e187c226fc22984511c690f8649f896b038a04bc1438d3f1272133449b83e11a8e35a24a3c017004e051a4a1c44f1c4124fe49f894909aa250c49c84cd0dd2142c0f481ef0a22073405c80d7133a2f2c5f18ba519ce1b4c5ef493f928604bc0e29587127e251a4a4c9430a1614345eb4947850e356a4a1c4cf0a1a2bea4a0c4db099e2f7249fc50b0a1e14345e8841917ad24f620389ba927324e42858b569277298c6368a3b06262fba49cc50d099e2d5249bc1e903de0734690812f050d24d626d84cf19b524ce0a893c092633a1c15f8dbe925b24b46d28d71056a35e2496cdef1c020acc6e6492989ba133c56a49278aa2150c2ee492580ba017c6a449238c62156a490c0152a19) (q (ReplayFast.packedGroup 6 0x46b608e96b6a35706cc1998350a34b0b2c0a34e8585963a128d0c9ed16c6464618a8b34a31f2bec1a8518dab564b728c5d35b065138ee71d92c8a30f0aaca6c51858ae258da8c1c8a7064d45ae8a384fa9a1b376c1f38d0ca2cf043465681e91101447e2d3911ea28f0d4c1a882c31d29447e05183e72482376a88bced704c23b1287dcc971926121452548b3861222ca876d13d1e8e098c86d50eb8cbe1272866c61f211543161f3953f2f8e104284fc9e713e64cb44e34f71a10647ac1328f70a137099489e509796625dc45a4503f9e4e098c81f509596f65dc45a0507796ae5dc4599506f85923a52824d0e122e2098c7a8504385da07da81ec9e113ce0c444fb4ec196262c1c587960f13c12e3e760903d04c62e3a81ecf1b04c23cd281ad1712556415a804c9eb16ae2d6cb078b32a00b0b2416682faa007057c32f828f05fd3fe612180309fe717342e980e31cd9344e38486b70ba635c47504bfb9a262fec15d90009fdb369c6bb4fdf9b5e0bea7edc3512e320d4a7ecd19d271e3f727c3c049259a3dba7bdc0b12c2520de10288369edf04247494f6987c6138c2db4f5f86620a8c2a892c09e7736bc17f4f3994ea4e8451a4e9d86a63a741a84f3781620972792cb2b0d122dea791c2f910751a6e1a086970d353c7e223901891a7013c4694f0582ce3ffa77fc28f06a129ce2e08a729b7b36f49404ef38a1e1b7636e8e1c9d871a5c1a045b98dbe16e275fc9e9169234145474ea5a26619a48ce4ea1919619da74ec2c306813a667e5916108aa44ca2d4c5a90bb5233606688cc8b7316e46d74e958d3a58ea1ddc3dd07c60eec27d4e93809258744864e918bb217446d74e8f831e07dc09183409d1b15542a385da9b23007c6c84e8b83d20e62743c62725cd3a161a083509cff0ee43b74e7d8692175c06f4e7997e618e464344c397de28ec6368207098539de0f483969ceb083c0e64dcd8d723732739c5f3011639c62e687051cdf174c35b8e6d9b5e143a734c6df066a0bea733c34d0536573a732c31d0cf101ae03582488c7b18f41a84e63826a2c2a730d05f208a0adc7ca4e5f81a6347a722ce450741397617e82ff05860ca2727c54b25cd38be5108b31169e38bc5a44e4d84625bcc9508d9b8686366a724cb312c2e2d226ced05d1b3a3f52722c3a5092e5cca721c655063a1162720c70312ad34fe91b8233002a34fa71fc5f301161c24465850e9c7b0c2459247c58f8a092271cc50f0f8a36bc1244e3585d6143a718c215064e0ba40fb4e2d9c5a41ac22990709c5b114422a909c9c4b114450c4e23943211549834e218b56387634b855a9c37195c32d855a9c2f46bc89b91172356211c8634e1389465ef424d4c63880e318a286c50d0916120463e4e0f89aa3202706c0512be9359e60b8d67190d382e103897a8d371a6c2ad429f853e0d0434e84249c0f47dc33491f29a6f34dc75d816b1dfd38061db96e69bf312cc2db4df789d20f8a6f7c49b0e065ef26f0c43f08aa3dfa6eec6271ba324949734dcf9e1e3c6421e8f129b9b1afc2874dc98386149410a4dc38396024a6dfc33703660d426ddc4ff1b9e0f726dbcdb71b7336e42288453227d36e689c845522f136de92d8fc515d3113c7e84ae595d2136c5724db388aa114c8d444478896113422391b29b5f197432c855a9b5706442644da588ca4cda2d9c5b30a1d367615991109b3715049604d958cc2143a6c8c02702c13636246813902ed3616045825d0bc636124a6c94d037606bc67d4d8b8672143a6c4c3370162570a6c2c33703ed36060f681f110a65ebc95b4d798d6e1af42874d718ce619d42874d6997fa07da6b3c30d1485357e11496ce88df01c42374d5b8e12355e4658678908f19a42b088469aab16a44b385e09a9b0e8423383a481b71b7c22c40a7814e036a6a4c6550cf1351e2b995a69a7f14fc1244d3b8b0a3fe269bc16f02ce4042696c94f05e216a42ad4d25862a5c9a690c18f03ed347e1248187114e07da68dc6df0dae19e268ac46905ea0582298c03b00ba14c2689cbfb1f3114c603e95fd0e5214c4a8a4d0d9ace104267dc16103ed221e44393cf0b2933d62bc8cee99e7232c3754cf1808e1594a7c880d101e1cb43b394e502724522677c5632bd533ae2b1956d2a59339e02e857b29fd338ea6a8dda99a7256c06e40098ac60f9c00483729993061c0fb4cc5823e00c2656c10d020a07da652c0632d1504b60f681f1025930e607186c297eb0edc5ee499997ea2662613c3532ca60b52606c191098d2ff6091816097f70ae415e908a945b30e45168cea97f331dc1848c2697eb2ebc2038bb48cf7099433d41d18b3e07425efc94f05492e165c28bdf1ece097c8764bdf84c2099479c4bdd8b660f3a260c4c125592f6e4c48407168926b6ba889ac97a324040cc4bcb83220ef405b4b97877a13125c2cf1f20f6098c81a4b61a07a3c94131909a96bf2ff45fc840517f52d5626f84d1158d2bee0c9818f00612b9e19a82a888df11bc9fe4ae181660f3256fd13302d63f7256ec157025922de45b811095b7083c49c4ad5969626245a483b31c452b4698085af07b929ce0c186f109b250f49c2934e89cf18dc27084e694c7214c13d4a6180de01ac0fb478b80761e2a51fc561245d2106032808500c62102514c2b72bcd192e025864a94332864514900b089e) (ReplayFast.packedGroup 6 0x255c18f5429a506177a533c04714cd4056b15901508a24842a0dc6cf2789355e3818d56a0fb41f40608f6aa833386c24e4e3d9c7a2d02a09c65511692b462a485410aa22b429ffc49d250234bca324effa89e172a681ceff05a929c66818a7114f5340e2408d02a3bb37b49ff4f0f80824772533c03f00863c3a23ec48b08fa101453354118c0e2dfc5bb8b3d2c7a2a62a03c74706a1501636f86d70ced50065e38a03173e583c5e153ff9b760f8a398c73114b923f637788fc9bf30f746fc83e28c7718ec1f151fd886e47f258ec9ed163a0c2459a53fda8e22b229fcc7031d414c362a185daa5e722fc20152b9a36e114c8d841a583f604dc27081a49fc30d0c27592d49b67055c72e4d9f80324bca600ce9117df08a46bc4be59b3e2f92442d30d110922365f78c011806223450a4d1583e2147c4894885905e012c04488c7110a588a037c06f1a29210600f88408dcf157c3734933890a24ca47ec31511f936361028fe09abf11346d948cf86263632337c27d1abd18b637d866e81d303a446742a38c5a0a8a5cbc201257106560ca8b9689cb1c1c27249138116244a440c07111014fc616483310a861504b96825ca6b3174c2e6808b0ab547e60fe93589caf120472b51a98b4247e2353c2050d4d3f8623f97628d5317ac35447bf891a1efa45ad6cd11693056b5c91b8883f022c2c39337182a107c4894c63935e318c6344f1fab8e2d5a49bcbc313362e7c5de84072c2d07062bd8936836b07040da890c9b2731b431b8c6e8c634a04122887a8887110c78f43bb9b7613fc31883bb0ab5111e7f084471b253f868d491af08a63f8231dc63b07b93c7e2248f1e97f72feca4953ed9f9611548b0530789b64c1a9d1c0770fa9323e09b863727451bce9b186f3191d469e17d96cd114d3f7e7ef822105ed389621d8e25234d4ef60c193bca7c70c5454653e1a61e395260ac39b1829333e59d8b79062a27ca52fccdf199e31a447e8a5e9287250c58453df8c5e599c9574e799cf232223c3c6ef0f0d231eb6688c69acf335ca228c46986b30d46b353db88f65df261bca7f061230da9eacb572c2e2cca9e7d31120814f0638486789c7b38f44fc53bfa4fe4eca626d43d18994eee0ff81daa77329fc5218a350d12076a9d9cb7b13e62cecb6e8a9683b71bd40ed5349a7ce06a2992c6f52b2620e2983d349040e28ea711d3071c464c9450c53b18bc6117c03a53af924a25a29d4c4db09ba2b62682cc6f14762adc37993da949b11ec5268d0515892ea6b518a0d2db22ea270dce1b0a1d4e7610282c095530b541a282a885470cd415143c981660f22553d38726762aa4553539b819a034c018538f866a0b0c4ae5387a67656f45534adb86a62b6c1a64bb188f650dc5d8538586a60d34ae882e5127133261078107010a021c664413d827a04fc0184be98df61bd45f4527b841e035c08846c782a2081c54f81370d8e49ea9bccbc32ee22e7a5d8ca01176a12145d847918f220d4a9b4c03f11b51eee5788b0113be1eec57c518f830e463a9b2c3a515e54d7602597eaa6b72bc44ef830915d94d56a4484291d29344e30a85cd1a254d460d98caca69f155c73b534d977628045ce96dd15414d2e5dd8b9d154233a45d9531d899a06dc98e81f6a68f18649639598a6374c6c0e6531d829a4c7499d4aa797c628245f096fd154d4d160c38e7503ee13340a6931ca6772e945d489ff2d422eaa468c20511a14cd65018bbf090a2f0a997ca03177e05449975331816600c2997ca03112a2e7a98ed5bd2639352e5018b9f177e2f1c1028d4aa63b2254504531b899a4c665e19303173d4c5e22f8cc6852b0a5414d831ea6232d3c5a484df151d4c161098110898b064426252f9a7d6127297bc1eb016e229a978c3152be14b767198398a5b310a41b752cd8ba6173430b8d56a5871a74b5652bb914e00c40fb812705fd4ace6c881f6a5630474a2a52ad89721a7a732c6551cc94aae0a796d4a53717542e78d5694574a6c51552a78de64d2a952c0d718574e2c73a4a2b9456474c615529d86864a5427d529b829e2252945c3a5168549fe4f98b3b06122c7a939d35118d12db65b689f9090a2dea6b4c0b323b600c243ec87d1ad149be08e8142a4d73d6412f90e8a4d30cec1a8818d25a9499e973836e99f722ac67d4ad789ba136c54e49299252335c26b8ad6a4c72d5c930c4dd1521495e59d8b7916565e3454b52418596239a91cc8c32ec148c632f815f25025b342ad924f245f0a6c1a6507386a60d447349072a457353424e521b870e127290cc351252a13f2745c21327165e4c745521386760d42906c49d074947967a78a251e85477e8718f5304be416a8eec0451e11196e32d858891c322ec43a831511c1130e98184c318dd1f560a687d516664ed44f551db830e063c1a851d7816e061c0c98350a3ab436c7a3825f2099474e0a888949cdf185c30a85cd1cdd3a165ae8b3316b627ac5a986ef11f9395672a8b3296ab13ec20643e183d239141f04acf838a3a141a9442f885e2d5426e8ace95c7133c57151d1859a0ca28e6c2c92579472e36c9564a39315241cc51b986a20d4c839c28f0681409657b883a9c530bf471482fe8fff15848dc42858afa0a143f44369a0f24094839855f043215ec1b487fea37f011c6ac4f4184c209947a051bd86222cc28ddc2e9064d))) (q (ReplayFast.packedGroup 6 0x178c329838704b6248a7fdc39b07d201a42ba827b1ff621b6941886d0ca24c046c14ffb80d20e6c04383e9123a463c7fd882b06dd3fee0138d91109a50ba7adcffb20e110ce2198f5a9ff741a4219906695b30edc1cd806915b2041c087808701163fec878831f244e0b3c1f4827b0b5e48642ec93f8a433041c087922704fa0fa413d8d8903ee569c2a191cf1ba20dba8e7c46d06dd43c60458655063a43c4a38928323930d3456d825702be3b4c13d50f185d209dc20f8ada9ff709f42ef94290dca360c69d86550b5a454c96d8345063d2b661db839b011609fc3848ad91c4b17542e78ea095b301a413f83b70116344c9858d9f0736542472d9266876f01a419383b704fe041c087808715b20e6c1bd852929021b6436b86db0e0e022c71583511d3a07dc6a5c257114d348696b855695b30edc193839b00d209fc0858107021e021c0458ad91a9638941ee8ffb04f602d496d88a71a413fee04586e51da64aec0af896c9c4b0ca4193808b04fe38941618d331da609ec20f80b52cf2204cb764d4b95b20edc045827f010e043c083810b064e01a413b8d3b05d207dc6a583e31c5737348c74d4b85d207dc045841f231d3416aa7925095b32b641db827f010e041c0858329064e0e6c0348375060201dc1618d051a663b4c13d8e2b068a4b6c40983991a96488ca418f71029a375a715c27f020e0c9c19482c31a66022c0878301231e07dc53793a29baf5c9c44a8a5a9a0b2b641db827f02160e6c180807704de37041c08d051c5537065378b29265d341652d944b090612345944ad9876e09fc087810706520c9c2ef8a5f8452107e6bc82ed05d607dc6c4827a876f0c9c1cd806904fa022c4178d9f0112012452f83b71d3e14bc38684e303ce2b621dbca5f076e107a553cf712eed107e19482c300d209f40448049261620bc193839b083e29bc70f4a5f8736297c29782110e1a3a7c034827d2616367c0458329064e17cc30c82c31cde54245538d3324cd2a9e2f98619064e022c7378d3b2431297e13e85f3076e01a404480491b3e0ca4193839b060201dc1618d052a4218643828dd71ff6297c193830104de30547bb8dc1154d3fee699826f1c573ddca004dd79a0a472c19482c304fa17cc1db8069011201244178327060201dc1a18dd71c560bfc0f894929c6349448e44e2b860209bc7bb8a6f265d375e1c08d3304de3ddc6e089369a0b09f42f9882f01160c9c1cd86171cde53bc682821506a2375c71592b7252a065c8214dd7864e09f40458e6f06a2185c19482c30be6197c69989151de609d49348e309a0b0c9c13e808b1cde53bc19482c30be60edc034808900924c2c6cf882f07360d0cae18d052dda4adc928827b1a76521a682c3432b860e040af8d332aa609d4a4288f32faa387a479cf73210a3fec8e790f11bae47c21dbc06904fa02240248d9f105e022c193839b076e3a7c297870d03ce23cc2718ad995b218542ea85cf07a225a47368dc719b725c413d4ad9a68e0f724d7c3510be6524430c48f3876e01a413e930b064e0c041cd852f04221c3413e8d9f011617cc30c8e6f2a120d44933870d0be614bc0fc8e9f099a0844936865f082e21cc94a86830c3216ec13e8ad919b626bc6378c6d18ce1bbc4798b9e99b700ac9e287a3277a336a56ccad912322ada255c18309550ede682827d0be61b4c034808900924c2c4178329064e0e6c161841f076e0d44a4883e31b760dbaa48c5f30116185c2ea85cf1b5e39b4779897125a50ede13e8069011201246cf882f07360d0c1db83dd07c645ae602836e876f17cc04586170baa173cae18e6d25a60edca17441f8be61b4c1c0815f1a6609d4137841f290a45aa20fc3e3083e1032a3fc407174125ee4bd84071479462e92893369c5727f4a7792512dd9341613e8d9f064e0e6c1808077292251fc8c58a5f94de17cca4a86190dda1c1452f8e2b1a0952562f9808b1cde0d4427f94ef2a124adcb7692e704f64944a44954ea92309f42f98069105e0ca4a3f918b292207c41a1949384f64b6c92891c904b952461948327058639741a1948323964adca47d5c32795462e193865f231551fe13e85f300d20224024930b1b3e0e6c1ba830100ee34ec137947f266e29bc92894871652352aa43c61712d60dbaa3fc38128fd52160e181b703ed51fe13e8f1ea8a72b0c64c8a4b28a6325aa3ec6071a1951e60c884caa8ef07141e041b5905e510c37481b507b11ba602486e8a8e3195495d546da4fe59242028b1ca8bb06fc0d981f6a8af1b942dc4d219a4200c2a2ac123006151462f18475073611e28edc46d08c60e72748d26d07365192712d183257600c40fb8e9123b5388e1db850e9433388c50c84531c494f4632a86768607278c18189e6869f0ccc0db834ea37b46f45844371848a0dc29d7c56527a24872093c4c1275d048e093812303ed4ae6271956aa02b58ac80a92b88b6728f45228405148516c62d885b28e7b1cf41e74f9b97ba56644ab4c058966109a601cf9b1fc92ffe5ff8c05080a300aa26d61f13bd18c6318946482ef05dc10396d2a8932c3c58684051621337652d81392e4e296c65487010dfe3372a22cd51296217e4409503da07a377e6ef943f862a5b626efcddf167d50ce720831ea863255c3e25249a4920fc26c1c6e51026360aa17c42706dd50b6ba38b56a857) (q (ReplayFast.packedGroup 6 0xda41f986ad08fa1afc2498d3326f209bc7bb46bf821e041c80484e512be3f6433bd4d914bd16e68438f7504ca47ca23ec71f1ee24de21f9c47b286e1c7c537425b81020c9c1618107076e0ffc3758087010a043c085827d060201dc0458369068a08a41f9847b07ba15d423e826f1a6616e40fb814d05da229c2c4825b01c639b4383861bae4e296c42284828b7311ec79381910c8a16e455b8c651476319c94c8c3a8b7301dc4f591d316a511f6045827b0b720914071850f0e0e1c521f9c22901020c9c1618107076e0ffc3758087010a042c13e830100ee50dc1f9826f0e3e29bc23e84cd07be4354b938a5b05fe053444a447d82161bac08383b701020c9ca1b871f14de0214043822907e61a8404582cf0556043c07d847d03ee0bb44538dcd012a3e04849867b241111f6a1b8a6f04de022c7bd80b10b3200c446d892511ad0fce0458327021e041c085830100ee4bdc13d81f71a7638ac1ef85291b810da60458ffb06a2463c12b918303ed0d7613e94370926197c0af8e911a661c3c0fb8277024d056624689ee81030b3c1558107076e0ffc3758087010a043c085827d01f60c043318ecb01020d0c1a4808b1992061c474814d099a0fcc22b84970ca611c44548159012a02dc125826f0cee1bb41b48aa708fa07043ed84eb09f20d746428c890b822e920e0d0d123e642240e08ffe89f31e74414879b0f2a13e223ec84f0916279a1b4c0770e2a13340cd84eb1c8e186c23e83690d7e25f41ae88950f3a29fc53d8a351052148235fd5bd0d7e320c6208a4527421d04a3046bf880a31e451e8c4b0b82081c953447d88fa0d7435f8ba512fb32046428c3f19124e8452385208d7f1afc20297d68d7f122c51e447d8f361e743ca882908fa13e627c86bf12fa313c9d08d0a92fb17042908c4c8d7f31449d08d0e89f32f5c9d08b9a88fb1e74414879b0f2a11f42458a77274228da23ec40509162814535852114650fce0438081059e0214085810f04fa022c664814d06920d0c18e8ecb020e0edc37583011b225be449284f9049609bc13989711ae25524087810719925be44928087010a042c47484cd029a0ffc03b897d11d2133413e80fb08fa236c51586bf182e320463e83f3187d1afe47484cd268a225435f8a7f146a09943e94a2bab7a1afc5158405174e31fc13291fa945731c46398c1307e630f223ed5ff14e2143437f8d650f3e1e743a1882908fa28ac1028a7f14ea1704a1e4a2b945629fc2e093b8945705c4240844d1a0e4bec67e44f9811623a41ff807707ba133427c8f77266a4c6227cd72714b650b444a4081810e0edc040822309f2125c32996b304ae4a0c1a844f9810209f4139824b1d960c7408383b707fe1bac0438085021e042c18083dd145607dc67d8d91124a25c42658d7109f25774494942d240e479ca08920889f35cac26684ff068a13e2515c2730496088cb958301066e3dec0c8918f0d1e35c4aee84cd09f301dc27c8aa724e60d6c4278d670f3513e6b938a5b06b613e43cd87951456311c9d08cd6945712146688405198525f62858aa691af1afc9c1897c8d7f42347ce8441213113e61ad95bd0f3628ac3ca8f3881033b2c083808702160c0403b8081029a07ac05b84f90bc622ec43a88d70916225227cc08103d60c7416781070dd60214087810b19f624941ee8a191d9613fc35f82290d7250c413d4081876e13e424b808089f3042c0838085010e1bac765810f03ee0f741678f2f118a0644018892509f22862797c10f109a042c08386eb1d960f74167810f09f23ca64af8a189e4f07ac13782fe91b73e147c188db1ed5202e866904686d30da4405979d0cf641f47c188db9ec651f4798480b90163d9c7998f8d249248fa405c03f0182236c81743699e520da48158f271fc241e21b4c6070abe0da42bc858d100e2034405924b0e6e4a4491f80c72a8a3cba794d07b205a3ca47f0d417247d32a637d8ca89cb3152497785188dd7021c042810f020e042c1db86eb0116332472c82731fc20ca418f839d1ae2107c19c834c9fc309f4139808b059e0d2447485df2b4e13c47f0839d1ae2440a72cc6eb04fa022c6648087010a043c083810b20720c9c19492f7059e0d2472c88e8a0731bac042808704fa022c0c38cc9021e041c0859039063e259497b88e92e76396281cc3b70dd609f40458cc9073a125c3318087010a043c083810b05560b3c1a4831d11d2177cb3c96f907a24bbc4928c039f4e40e453394d91da2300a81cd0391d9a4194830911f20c5419e8ce82b52229297e840843d21151bae043810f020e0edc375827314be0e746b886b706720d4252fcd8903ee022c1939183083e095c1a846eb8116513c0438085021e041c085839d0dd60c9c19482c314be3fee0458351231e0d040fb8ad98dc20ba413d46eb84fa3b2c24b867315b22fbc37585de95b30c7c1a9834b1af21adc13b8bfe8dd70c745f7918f228e07dc6c88b5486e30dc437549d1827604e44e8486da6e209fa1dbcad9076e0e6cab3827f076e0e6ca0283e910da0c7c7208069020e021caea8ffb19920ba48e488a69ff70e6c1db940507d221b418f8e4106a52ffeb68891d85ca0ccc0fb488d97fe2232436c39b076e2b64ab3827f076e0c74913839b280a0fa456c857500d2041c087808704f6247416782c310da463c0fb8ffb08da) (ReplayFast.packedGroup 6 0x34ec3c48dcd0d2225a450c41c1895e0b0c18e80810122043c0838cb92c4a42a442783510382381491383c724a221e44b8833704b233ec0fb857500f211b449143c7838212bc4278351059e0c74040809104fa043c083810b2c4a354476483c712e20cdc6b891cf03ed0706257884f06a20b3c18e82ab0cc60204048827d021e041c0858cb92c4a513c1e3826f12e20cdc1398d7119f611c40e043c7a28e39645aa84fb078e24a4bbf88f2909f0b3c18e82ab01020244083834310a6489cb9f96252bde516c42748538cc60204048827d0216513c427826f25b60f740e0d77f133a0702427c091020e042c13e96251cb2208c5d6977f1eed12be167831d0556198c040809104fa043c083810b1972589442996790bbe211442792ef2ad64ae46f6870b092a12bc1e8842b19f63624601485384521c0c1a286b72b861e2413d484f859e0c74040809104fa041c08596252cf2177c977884f10a60f6c43c897104e635c475f487984f6451c43c48538602020418e82c3059e213c1a8809104fa177cb3c80fb07a213ec9288e952bde09cc56a93ce909f024413e85df2cf24bbc42282ab0cc6041c0858cb92c4a0d0c47395c3085609ec72c85fd1d920f3c60148458aa24c32401cc9d1936292c62988fd19251f6e64b95bd18a50e5e69083968fab2f54446473da3ba0dba238d1dd08e11306b7a813527f912be034935f092a51141cb83d11a32155a1dbc5f30116173c4898daf048a16221a7cf6907b906d61ee83e31c22148c2d84081810206d419483b7069e1c2443643f39e3e4f521dbc3b7036a0ca418f83ff01020d3c257849906520c7c7298655122a18543848d9f105e022c689938f12e20d349698ef31d2a1754213835d89ee28620dac0811b3e20bc1db835d07e60c9cb418e91098209fc2f9873d00921c4c0da944310a60d0cb5e473d864e50dca27847b1b3e20bc18087db0e7a12cc1f189371dfe1f523edc327286e513c32f847b02be0c041ee89371cba09bc3eacf1f1eed13061f9832701020d7432f8d9f105e0d3c30a891512e2130428cc0490e26298a260c35d07e60c9c32f834f122a3a440408d9f0c2e0edca1b861512d21a4494a896b07fa12d44428683098216ec23d9683060214641a881cd03f21f543ed8c6f260e31a23edd77119c21eec66f47d598c614443dd8ccb127a33823ddc63726490fce1ae80811cb609fa1aec34f06ba54848e5887307e51d064bd8a4286bb0d3c0408d9f105e18541ae80490e26510c429827b06865e2a375c77d14510d761db834f01020d7428c832701160c0403b8e6f1d091ba676690a28d7f15942f7c57b1af9146630b8615064e20bc04585d50776173c6d78e6d289e25c428c827505d20b8c12289af17ea52141ed451984f6162468a44ed8a46388c27e43f386ba0edc24e839c86bb0204045834f0e120d74689886c86bb0d3c384835d063a198c0408d9f105e0edc43694ef2a12513c2f99553073a4bbc9738d71059e1ba4155882f12e2300a1aec3b706ba12641ce435d81020d74381886d0777175c13f435d85860d7416783b7010209fc3848d9f073a3e1c33985f307b60da64b58a1886bb02046cf831d2df2198c155882f01160edc167834f0e120e74339835d03960d0ca4284eb10da570c13a842707a2300a1aed5e309f60d74a9086190aea17bc1dd435d922a25c48a3434f810209fa12dc04b037a06c44b74081876e0c04083810f010a021c375808106d20ca418f8ecb04b60fcc1a7944f06ba07dc17482e504f6146435686e11e560d341a584ed2bb91ab674a8371078e1b841d9434f820e043c042808701020da4194831f06023b2c12d83f30caa1bac08583e3069e373435c84f504ee2ffc1a5434f8dd6042c1f183690652041c0878085010e020418f83011d96096c1f9834f15b62b64ae8434f85ca0d3c0fb43f3816a09bca384371868212b499843698102021c042810f020e0edc1808371064e0da4a1b849302be3a4412d81f7124a4cc21b4c371064e0b3c04086eb010e02140878107021609f41db830100ee513c04583f306d2172c1ae81f7029a0ba413d86db0dc208a47958e9d26e64c6c6eb8f7686d30dc419382c30dd6021c042810f020e042c35683e30d7e0da4398d3b709391afe278849c8d5b1bac040837107e6021c042810b06021ab41a292db16521eea356c08b064e0b3c161810f020e042c180807706d20d0c474837b25b62ca498e43f3858611ec1938087010a043c08383f306d21cc4537437181021bac1db8371092e0e721e4c65304521c0cb94850e86e3022ca27831d059e021c042810f020e042c35683c90686332447484eb25b636441b846ad8116172c1ae8e5903ee36441e543c9863a3b2c0438085021e041c085839d0cea19cc1f183c908fb08a46e643c9811635a41a8929d19f609cc55843719cb20f3a1aec191079102063758087020e042c1db830101020ca418f8ecb04b60d7423e837107ff125ca1b43718caa3b2c08383ff021609f418080770aea1ab41b8932f111a09cc66e8f7688fb195423d928286bb2b6c1a68d4b25ed096e03b8221044a22ec43a8d3310065c8444a4081876e1bac18082c30102096c1a4808b06ba3324085807707ba1f521aec107021e0c9c1ae83f388f60dec537425b81020c9c16782c305561bac0438085021e041c08583b704b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x520436d86d90a5204141d2808b01aa033c1e9925116aa09ecbdf96b31e7a293c0124b55860a2f5c13f80cf01aa1c7c29481cb06a25944a4086d9020a084c1d2826f0662096417c8d851076293c5aa493d81c202a449e4bdb84fe2f5e3869370979b3a7c13f46cf8d9e442a5dcd1b9244d2ec6904909304ca3e0256ccbdb16912ade1c4807494e702d44b84a719b0e00c2182c30526c9267e82b94bd226d24fe504947b1415213e5f0884f133d049e09381f690a725f47e2844d227d1eceafc8ba6860b19f418246eb838a037a182c30510a629cc56c8ab7074a3cf489b86eb0d821ecc8b946eb85563b848b7913714e2572416982c9127e1ea48b98fcf221a0b5c3754ab790a62adc770916f217244dc5cdc7712bee1db256cc85315b22e6c1378ab720912e6e4298b9b01f62adc7709171226e42e402e979f2bf92b6656c8853060a2adc5aa4b9b94e609fa5aac2ab1dc2415c8b79171004a4524137875f21721c5c2bd950122b12a9e2fe8a5494e719f413e885314e62a9a571c3a514fd29ce5398ad990a64a841158ab7874a3cf2558c97304f52a9e1d28f3d14ff3b848ac8f5114f703f44c44a73860a214c15583a51e7a29c682b94d9226d295607c827a942725d44c98315130d25ce57b81f1256e197417e4885910a284c1308972948f143c2ab8660946f007c0cc8a60927f59e449f92e4946b005474d4a339b5e0be2515c27f01da09ea502c5630ad245ea4d7c03b008a3aca4bec44908963f5a4bdc5c1150924f613f810504f524de0e288da924729542e08a5891fb083c08848f3ac8631aa154c1230551236e0278fed02860414086811c867b0cf40cc48d78152038245fc5c11975223606a8054910b34dca3a487981da49ea429c67d1215213e2038bcc904b51741a948039bb22c4a28fc91328b10c161d2851e86070c14181473da1be457c13090528d9f458415a90528d0322fc40945b18b82209436781da8a3f19f425f946b04563b848b9823320ae2bcc28f91710b6209f48ac8b0913120afc93880fd1f9e1a047a845b1845608cc82b917316120afc9388fcf023e1a047a8825f21c2569c19886bd04e6257228fd46b15e608ac119905704ca3d4428f96031f9e0afc584451f84fa45648b784ed8c0e2d2a25fc67d237a2d3223ec9e909162d22238c70904fd110e09182a6883f51345754419ac722d62205cb790816264a03cd64500f105260a484db15c507062218446836b4b6c9284081883229ca03cc1c106520c9c0408091021e041c0858cb92c4a01e411481b50e3e51ac20f82cf08e2197c0af943708ea07dc2d89251097e10ac2a88dcd268111c638f827d08e208a4a22938d068a5af2238d44f06de387c4af8df72efd107e0408091065208a4193810f020e107a0dac4a3093e1c1c27284f30cbe057c28781f70d26066203cc1c1064e0204048827d021e041c08580fb19720c0423880691c4e11f4047803300f206d40af847503ee16c409383e524a21c3c25f851306f614a427e842b07a2147c393826f09da2ee44e097db1eed13b6594934c836b01a4047804b197252c42a5926680f302042388069011e012c23e81c1064e389c0488107093e119c22f873d0b6201e485496251972024408581070946127c08781f70aea06d450c948509d916c623e8e270122041cb1295ef2f7e15247149664836b0f8c1ee81b509c613c429185b100f2066470e8e6c8e7b01a4047804b08fa024413e96790bbe57bc257c889143111c60e0832701020244085830100ee513c25784710e7a50dc1bd8a4f269a2ca41a788028e7b0204048810b020e043c0e0944f095e11c4193849f02be197c0fb8b43036b0f8c1ee84bb036911c6048827d064e043c083810b1972177c422868d093e11c2346c15f28ca07dc21584b7896e12fc1ed44af81020244a2781c106520c9c0878107021632e4251946b286e11c4167827d06de387c973895f2efe18ac4738df9182911c61948327012209f40838cb92c4a42a442292e706de012c16395ad26ba460c1a1948e86770f8c1ee84b917b9070619d808101221c2c6f6849503820c7c083962508e211f49c68cdb12ad11c60408091067611c40e0831f02165894a278b430e164ae4257447186760204048870b26be070436080910e1609f42ef937b06a50cee0408cb903824fdc18f809104fa042cb1290a9067611c439e847d1c821a343478693054e0974969857519e51cf6a27873d109e5dfc1398f7717624de2427c6551c82373434686910fab10ac50c473d8e062404257cf9b07b911c619d8081197207049fb831f0122043c083810b2c4a11c423e84af06a62b6c4b8815f2b5235c48b59444895f0c7c13d82e915b511c69fb827d060201dca278471095e5dfc56d815f05ca1f52257c3e307ba37e42db946509d6126c39e447195b62b649c2433b83820c7c32a80810122043c083833b08e235e423ec5fd1d9111c638186552506126c0af946503ee4f7c093827705fd0f1e3498e408677020465c81c127ee0c7c048810f020e09f42ef835315b6239c0af895f09360dba0e0c0810122043c083810b1972589418e84af038237b438584950ce64d7c67d847d036e0d4419d8197066e1e2427e887907b907060e08345069202040488229095e09f4083810b19720c0403b83c725b60f74a2943c78e060b3c18e827b00ce) (q (ReplayFast.packedGroup 6 0x379c5ab4c219b9e3784be28f6097e72b242038ac497c3175c4364bc789c22a5a5ded54f29124b6a5d5d3f5275926a66118c21080e26a25ccd3a91ca233825aecbe115e52d4e5988b4f169226249518b4495d30d441658e94937343a487790f6931b1374ade40ad815a26e24c0c2611f6525d67bb93788d3f0064b00429792b6507207ac11f12b903c6078870d052e1a7c07a86790caa3eaa377c6532cc51a7e24c83a48bdb2e7c5018aa317925bf45e3429781ea0a5c98742c186660bda14bcae901ea03c404585d5107640f414b85ed0d3d03d607a8b53058103d65a98ae901e209f42ff93eb0bae03d40128981131225d44ca81fb0932124c4c9898d0dde5a425a9cae901e209f45a980df10de50225a9c0f115d20f5c1ea85d727d602e45a98b31151e2d3c6749407168d2d4e078870d15d20f5c293852d03ce09f49f5959707aa124c1d08d390ede09ec1cc978b0672155a58dcb3316862d6c4f584931b1a2d4a574cbd701e12aae1498a328d3f20ec81e870d0116175c2e782971cda36bc4a7828f0d3e0bf427196de92d711844b549879f863fa415694d881e32ba40788aab060503c607887091a92261a582d2e7198d261e5558987011603c4966870925362c2c58d89eb16ae4aac5ae4aab95562ba607887091a912aae0788709155619e4328864f130e244c8114abfaed61862555c98701e21c2413e976b0cf2193c32889130582037ca898343038a258c16a8e4d1879272e5078b99175526b65a0961716f5263e61b8c889317262c50445b59cae1e7a19fc33f0b69262e5d283091725261e0788973aed6516247ac9871322378c4ca48d39b723f142facae91fad145e05e84c393962aac4e6830d157d0c164d68c5a81eb03d462040f181e2128c18243f3a5260dca160c27d0bfe310407a898a852f022c987883b0b9e28ca0a4c1f125ed03c61d2849d204a03c207ac14901ea03f476e8d5d1d9d03d67548f47007603d479641499dca03f47a940f191a60e9430b86150116052446980f10bfe0fcc62083a1074a16ec582827d131e0d3414b84c316162d745ad8b330a2e0b0214bc6170c2a022c2e785d5093a09661c38e211c3503c646983a50c2e185404580f102931adc2e685d3283103c61d083a501e2202462340f58af617d2078c5ff07e631041d0827d189e03c44c58f1f01fa0e0474240f1960a234c1f983a1074a185404581490686096413d80f101ea232402a829684b30e9413892db07b652146a692f882930aac13e85ff042a0d446e5814904b2477c8ea800729b2408212cc5d50c2e18540458d8904e209640f48491035517d67a98cef1e8d0fce13e88d310de0e841d28b050bfe25cc1f98e730bae39f458d8b5b13d62d5c599962d16150fce13e886f0b760fcc1a6898f0bea0f545ad89eb16662d7447a8b0a8beb49443a385f4931f2de44f98b3b16f62c3c47ad635058117d647a85f5177a42522fac4d1131e4a8c59c43f38c2a09f42fa80df07e60d0c71995c314a917d699f827d2e8a185c30a83d524a217d40e281b301b203440f48297852e2fca2fad59706a205241cc85570bea0cd413d80f11aee0b525f9d21b122525ce89c91751dc625cc85d4bbd880e265250dca1b177a312c5214bbd86260c3c6434ab18d260d2a4a9d06f06a5234e13e83a117e6234c436883b0db62ac2469c3a1074a234cb988b0504fa0fca469c95307c6133458297770bfe254c5f98b8f189e234c4048bbc97e7472c4a98bf3261e0f7496d83311e452fce1d083a52e622fca627cf53189a3d1a620d15d226642d46ae8f4c97e709f44a98bf3160a0fca5f9c3a507c60f746e485b7097609c45f94bbd84c631024cdcbc3177a101c4cd45ed852617b2626c0071e592fce91581f694372c4c5f983151435312e1888a7c9883438c86d90a5135f26bc6ac4973807635624a9d3710db21b6c1d08953207a20ec57b897305f2397413d828f1881254e1d0802512a60714623d3170939254e9b883a10e0a00945828351093a052657b845f2766254c26694890291310696d815b1c624b0261fce0d187b0144531425984b239b46d7833f05f13056578977115f9254e41d95bd13ce2cfc5a08953162d300e666916897ff44cca6c905297eb413c81890532042447c8284b0588f60092571d279060529fe6cb9162946f189c212430386062c12442d227048a057c96e88a68637008451b4025a6ca19f401241dd863607741164025804a0c144428a7f2f7609fc3868e9f2686497c36081e303ca41cc41d8305004a5eec5fa8ae294ff0c14442802504de09c41d2930504fe1c3474f934324be1b041a881e506620bdc41d8a7f17eb0e945aa4be1931202f454745b58b6a1a7a5eecb4b0b822d3a5aac9e9091a2d32527d6f71699234e89e917b217e2e6c7734885804a0c145eb97bb04fd00961828025110a09fc10981050e3e14a4bb785de910b09f44378e9e804b0e941828bd704fe520438f85290dae1b6cb2881cb06a2009416492a100a240cc20088852c2a03840548340910b520436c852909c6033ca7891a7149e5e9a012c30517ae09fc29481cb29021b5c38f810504262d54b87802511a622c45674025860a2f5c13f852903962d5438f8351074a0c145eb827f29021b6438f8bdd1e7a009444289e897bb09fc07d826f06620be441d841921f92d561828bd704fe) (ReplayFast.packedGroup 6 0x19ec82941b5836a312a5f1c5411ef52f3e110807300612b5656a9096979344e42098fd097833174bb88cb6974b09dc6bc4b9f84ee38d2577cc7b0fff1ffc8db856723691ffe2af87fe85070a0c5754aed97ba2bca551c0a30b4e59b23e4c27d0f9129ce15e94e2949f4e3413d8aa728bd1f263e4977e80eb01d48c7433786960cdc0c7819306663fe49e54995932a2d22521cac9196e32bc62d8c450d16336219ec0b1067926c6751903f1e823a8a4d0d08723e6098487948df91be2a1a4cacb4709a62a3a4c8c7430fbe4e64a45967a8a3f082428f4675841219d410189b091bf2c0c26f8afc90ff160c1cc487397922a8c5cf88df178119d6104851f148517be5f18bcf134116d643b85ee8a3f082c705435d930a2c342038b0e836f06dc2da831f1ce609fa0dbc0790b6a0d744a3831f036e0e9433a8673092e0e8413f89150c2a0d344b88335252a1a5c9698dcf0a3e379a1aec5b5063e06dc1d286750ce6126424b827f122a18541a6833506721a7434b92d3146e147c1ae45b584fe01e42da81b7074a19cc30a8d788b6b09fc0db831d00f20e941d08497093219d443982cd0556198c18085ff0c2a35c42da8b1910ee10dc6238039149e08b22dac5ff10ee0dd4155887f202a1654407876714e62bb45778991132a2cec4f98b67041216d41ad499589b6101c5b249919322136c4ca4aef9f3e54bc7f14aed9c5a010c1164a739c46387c22784531fb921fe6258a7324a121ce18e867304fe0b3491380790c2a245443f82c3059e21bc6e48055025a25c41388d89256505060d78140836f06dc13f41f5ab7a07d23f1cd9f12c506de30a81b7011639c419341b780f206da32ed26b20c91966a3f8ba4836f0ca416781b70cb250241d28aed0741196616781b7064e0e9418082c310e603ac38687e30cba19644898b1b074921ce1a881b7064e0e941d082eb0be62bb4386849310e64a5434b842514312bb624e845f143106de19383a5074255fc16782c31b9221bc02a8aef036e0d0c0f48c7d092613c4ada94ef15da0e641758d0498fb0e941d0849d070e35346c0948495df21bcabf8055074a372419383a101160d44577870d092631f427e85cf0baa0f446d7918b1cba056c0a48d391b1531f6249870d06a2451c0cb81e91a724a54138904295df13fc19385d50b9e36bc075849d09f6161c700891295db185c30a891525aa3552475c689254d17be37488eb0bde3e9a51ec627148d1f0632e87c085072bbc5818aed05062c02513ca2714792f1e21d913495af2b5c5e38b7a828f1b64683411b828e527c08d49338dfa24ca3f1c3270fc603aa064c0c92a59293e3af87170b2a293c63e4d8d8dc21322096c27b025a298a1c1c38325e52fe66c68bf8838311ec0e04e5b84fa177272bc31d28250a7e214829e99a303449bf45ab8b563342377c70b0ddd33161128cc49ca3007c8eb4e4d841e397a723cd9927c1347e1108d1e84770adc11d4e31802a4ec2696c7051fe524461128d2c88b7078c22d46c789d22442242c4850d8d38ae0cb92c2853f04a414f45e78bce17a43fe4e2996e6134c5bc4d698bfa0e146b44d8d862a5a6a1c2c3851b19388e8ce94d92115387e8cb94d92109387678a8f8b08823df229dd23f0a7654b223cc47907b53846139850e88f34b6c05a94892e1200c41c2944e8237046c23c4e0fa43e44fa706d053297a44ca702d281093937e60a482fa93fb553c4fe4df788925d6a504c9ff2c2e2822682cd05154d37d69738a189bc726ac212842b1a6609d44924a558cd228fa4fed57313fa17f46f18a549bdb20ec6634de793fa49426f1c01f0491314636c8c50819301040644de1873a0e94034930a9bb347a4ba5866b0cda47d26ebcea52331311e6238ef088ff048c150415982b22dac24089f682b311fc0ac4dad893236b26e7d2b7266e09ea6e0d26d144131fe0dd81af115521de63f887720e21584836412788c611840934d979c4235c26c6c0f30805361e83390649afb19240a792649ad300c40798e7e9a2f1c1c9af4ae595ca13742708d169acf2b0c26b8c949acb462c1d04d5d8d6a054a6a8c03b008a3aba6a5c1bd1469348622f84289a2b117c99b4d1383d60ccc17f40af815e554a653ccbf1976101465340f793f227c426889f281e703cc07b4d0fa42e3262685c40301e627f2683c6db0b1133f6324952499bf4f34ab94cdd98a211d266dd08d087a426266bc495065106f60de81b103ed334635a862b1be933362b7881b045d1a6634c83269993199c7684cc3a44e09dc736436b86ca0dac8c94cb5a3ce47b422791949927229c17f4c8588be28da308c6110a0531fe43b856f0aca46da21bcc7f086e3212640c499092a0e4a58cc62725d5293e9018c8083a72c645a78a8f149e27a20a9c15303a53216bd890709903468c21c91b698ff4274847906a98fb48448d8843d23fd0f366d383cc988f3bf477684391de9054e0a98c7d089e311a63ec15323fa46ba0e9ce8103a646cc218920098e747848f8843d232d2c7e58f89f316ee2cec0a7836c98e3383c64440eb81d60c9a21bc44f086e4242634c0411e41314636f86e51c352b862d68ae0989f048c1524c4ba89e489c5534c478872467a4b6c5ad22a625b425345c5a44e0e721f9c3f30b8923ae4759323200e10f47f24c418032009cacf8234987b340465a8b12986f))) (q (ReplayFast.packedGroup 6 0x5540a0822d0fd21d9408587af0b4508b60aa85c9045a412a0a0c1550b92412c0a0822d807e042c7a24141855605548959123143a446c00090af00c203ec2e4904b0aca041c085810f1e8a01e488982b9045a3f0c6ed804b0c9604740a0911d03924a1486c88ff016a23b20aad12b2246287488d8001215e018407d857b0b92412c2b28edb064a00e403e97a119ce0dfc394872f0c1248cc40794412a72055418382de943b446407d8001215e17248258a1d230a3b6a50ec5c9209644ac00090af0af615940858f452a5a53643d5871700f23c04889866d06260c1c893839b1446389c17c432581f60004857912b0af6172482585651db600e402e807d2f421ca439782ab2466203ca2085931a460b5c33183252225252e07e918490430aac2e4904b22260834b018fc28ccb017cbe645a580ce35b2000d12b1546444c2e4904b1e823b6c2b2826f21b2000413085a12bc21d749228f2704a23d14005893728ce3f0a000c26f21b217248258f411db62a8c889800104be3d1449b8fc305aa059c15c89e0800344b413790d90b92412c7a08edb15461594af0875d0eca49143d78821223a000457582d51b6a168e4a58f4480033d0476d826f21b2172482595e10eba4914410911d0ebe1c5c3b2872d225a2a8c88985651bfe37f415c8fc31b6a3d1450e82510a6a16942d185930b221bdc332831327ba03f40004aa39e823b6c13790d904ee09d42e4904b1e563d147ae8261225a3d8488d858700e6586469d945d1af20d4c8a383510556530c1959149223a2a8c3ae4f61a2460dd4a278d75223a0f9c1d08b449ebb17248258f411db609bc86c95e10eba4914410911d1e563d143b287af00723d7489692c922313d761ea8af49e5717248258f411db6159413790d904be39cc3b287371e553d0613790d90b92412c2b287131e8a097c7398f398eca1ebc4a5d52d223105ee2b2894b02f53cae2e4904b007e3caca6b4f338caa1162797c31d14d93c9e1378f62943b026c7ae45c9943a17241188f448b93446479391132256158c7978edb0b923f0c0b38f2b241d3cbe50e92bc8b93172450eca1d1e823b6c797912d1e4e444c895855f22323ce41d44a1d9e823b6c7998f451e5e44b402e90af224628747aec26f21b13d068958f5d1e5e44b47a08f609ec7571486c4f6195fe181c8914f5d9e5e44b47998f4504c6436488c826f215e15ec8918f5b8c0e33aa7a0c27d0bfe3ccc7a291192256010497e8d59215d37de07e8df69e673ccc13e8f2f225a3c9c889810b22563b6c891860713ea3ce60b387a69e6709fc1698fc31e66565c34f8f27254214fc2a1911925a203c4124843f25024b9c8924f3385a63f0c0e5912908a24462797cf2f267e3d12437c86f1e630f5c3608dea9e5f3c9c88995790f4e3b6c0b38f2b2256000439787b12b924462793c2cd1e4d3cae07e91229e4f4e54895912d154a3d14b228edb0abe446441687a9248a48ccae2877121b209bc8574f238ad20fca4acc0492c3a49dc0848958845b15ec3de924b0e461d9c4038241045a0c1c1f84045808a010478c4db19e9645443038db12a593c5e1cd91332a9a44ba784cf95209a10fc82a435f86523c22104c20906bd3c561a283289e1f40f4785d46b2e6d3c2681e8a6f093a08aa77ed7bf01e13bd6232934e9de74b047bd81cc9de3118c0fb481b807e52dc739456f8ade0aec40d822c9aa71c24328443388663d72335cd530cda19ac8504eefa5ce054a776c32927a20c7a6c7c13f00a9341e0f6818b1a0d32de4b895dc927324e46c74c5d83064d4a5e1c1c723592efe13e8090872f1c2c4ab8ecb08024d7c1d984b9271a0e5c19a92788ca319e430c864f0ca2244a308c3150c21280e65b95bd18b924ce13e8bc514062efc4998bc29d9b3b3437e8fbc9d9b2ddc37b8b78928b123c103894502e93b260e388da9d5f3abc8264ec7823a05042484ebf84ca414a757d09b1e8d3a96087810706f61c7c6138351023a095c4564ea39b3208aa708c9711c213a6e59989eb061e2c2a742cb8f2d613a0616a8d0317f938a689c94bd20b12b8e571903c97cb09f45f28e29127d39fe7858f1704c23c22413ca671e1d05ce10381730e861fcc28e83610dfa2dfa092c27d02491e06810905f209e413476c856d2bd1190e4b38d168863489489c9165086245b22e1c5670f021e0c3be92910a7a209c2e1858b0c852c7e93f8b1e9cfb02440124e73807e4872737c2b72bd90586233816095432a845dd93bb1739196e22f865a8e6b13649e244338e6a10cc7b0441988322bd272fc273067d38d65788b0113be583c57e4ba1974210145d34e2d80fa4b84a9c4e29891e4c9a6eac6d91ba9388e06b88da9713273ca058ac6970f34ac24e4917922e382a260c27d098127ee5c18b8913f6270c5c34e1fa1a23bdcbd0908891bf237c9c34e0b872a124c1cc4cbf8d7a1adc2e88e1a996332c4a6c90c72f423bba658d069205258dc7634acb98ba2b2c6588ce9197d380684591f704ca3de20b0c07102c137de3038ce68d4f1bfc3534de7833e3e0a6c7c44305fd362e24e9735094524fe13e893e88c7118c6e8433f929e0cfc2874d898af609026c0d6070b2534e613290d099b750b483b4c7d98fa336c7ad4d079e6e09ea66cc56b2f2e4402219cd8f086531f66fb8f5a8a571c1c2954c7b9c522a6a623d15f1e9a) (q (ReplayFast.packedGroup 6 0x2cd432385eb064906160b9827d04de036cbdb8193167e1bdc45e88b9010e0214083810f02160ffc1ab88e1207a0aac41d82d7058a0534453815f02922cdc1d38507090e191c9878bcb07722ce459a81850d1617ac9848849100a1e5c3f387e1065e0cb4258967b08360934512837707de1e0c9ee85bf0a790b1606d88e1010a021c087810703ee064481e883b0602493c1628de31d210b160438085020e043c08580db02e60ffc0c988e103ee064459c868b030e2a3403b8b3702b20b120c9c087010a041c087810b01b605cc1ff835711c209f4bdb883b06020c5437f819302fa07ac0c8818716e62a6c282868b26ee1e7c3cd87df0f2a0cb4140928105f62dac3228151100217ac5b1944f06ea056422e4193862a021c083810f0216036c0b988e104fa5edc41d830103ee229c17a82ef02be064c9b0826f0b8237e45c08b5b077a4edc0ac8b73199e133c978419381b6021c042817326c220ec087810703ee057c17782f511c2229c102827d2f6e1bfc18a810b07fe40f4180826f145e37e43d183a70f320dc45c08545099a345c1a481928a8b0c549cf8b7309ca29bc9784193999e31ec0c983c316c50dc613e97b70dfe0814517879d10521e7c3a1883b021e041c0fb815f029a01dc34493c506e215121ffc3ff165e2c9c18a89e487ff238481e827d2f6e20ec180828f15f607dc1a282f526c209bc74a8df906820e9c34183430a9e154c59f8b4116720ffc5464553862a5d5c5c08b731536170439a454f93ce27e44f889c70b8213642a743ff8dee170426c941e832717ac202855282e7036c41d903d010e0c04438808511c200c41ff817303262e0459789f7167e0814180883b15ee2dac0a8827d2f6e1bc403b8689145e1e7c3ce874310524d842a2852106e3056422997788327021c18080db107640f4438808511c200c40b9819316820c0441d8af7166e191c283903d04fa5edc9b085c106e20ffc1928b2687ff055412b828f0dca1b84b68437184fa17942f58a2b166a02d440943258d121bdca4c881d107a182c33486aa832709f406d97b70dee021c180883b207a21c404288e1006205cc57b810b062a27e44f7864726c217040c98a2b02aa092c05a89e50fa61334192419395ee27bc28383550dca179417c8281051e2794344949910921e6c3cb9397039e0cb20b9c0db207a09f41148173044628aa0b9c0db207a20ec18081730aa2150c555417381b640f4114827d1456036c81e8087060220ec4388085006202d4085810f020e05cc0c982d5069249ba192c3db261d064e08780870602036c41d903d10e2021401880ad05e6042c05a822915ee4b9c1b883250326143a192c0db207a021c180883b10e2021401880b502160c921b8c0db207a08a4085849d0c86168a192cd5d0b45064e180883b207a21c457b92e7016a1c1c24e85a30d76054a0b9d5790b4503de13e85b281b71724180810f020e0214043860304ee036c0b980f712c200c207bc6030b920214085810f04ee036c0b9826f010e0c0408380f70326247c05b8d1b06e1036e180870301b650c207bc3010c46021c0428d4502e60ffc28585c9289e1954013860304de0c04085810f1a3619e4376862125ce03dc11395791012463c7ed88e9099a192460a89b90e7e098c8cd91f7087a0c92324c27d1d5a192498189f316ee2dec792820528051926b268b3c81ef0c041a6827d04de042c0878277020e01dc8c791b903ee247c0a682d5025e072426386490b76192c07b89e7260627ca325ccb30c2519261f1871512e918861808d1b0caa09f413785c9021e041c1a69741231e46e44af88f70e2a336a301c3010c0649e479986230c420a4c9174623873619f2310c3010b92180c7998af7010e0214087810728e2258432a8d45021609f4a278d1b2ed619e4973850b1456055437680b528d211e41ee84f98e2a41da23cc24b0216021c13e85bb0bbe11e426684f913ea279c4f986a913d913e63098205260613e45174613967a2cec59a82071d2d180e2e48301021e041c042830302e611641e486130c9e21f20b9c27d2c92021c0428d4524fe4d6c71e85c109b605cc4f386a926062c74368850a82e70c0c04380851a8a49fc71e84db04fa59249ad85c100ee081c2458603162e053c0b988eb026e2c9c1a18a8c8c27043c0838085010e09f411483c914560c1c018811d05aa0d14620460389160c249968a8b13860d2459245c9860208841128875117649e445945a387ba4c3a192d1e32af24202128c00b04a10c1e6c880ac85bf19cc24f42c582a207ec26b8c5d026e184a144cefb2f3650c2116cd0b2ae505a608f8225116e06ec91a4155804e005c12b8a6282830524a2b82fc80ff0b141718d3e805300a414582890a6e18843118357030216443ab86090c0500062e4904b000242bc89181411db601fc7a2894b223101fe03f89371f8501fe2e4904b2256000485781411db6055403f872924661dc20aac001215e050476d85c92096448c895813900ba1594a33857b22921da4496875d0ebe05a491987172882164439586490c12558a0a0c5c9209605040239118828305547a285c9209644ac0a0856500f24464a6c94bb1041055603c911302aa446400090af225615ec2e4904b0aca54b43d487ab24661c5c78083070479055689585c92096159479c87e8828344ac2e4904b0aca) (ReplayFast.packedGroup 6 0x1ef43db924b13da2d4401f87390ece004c3e888070b2e0f7c06187e90266103c1f884cd1289064e083810f047e03ec0c99151013a4734829803f04ca52a48804193820e043c11f810b01f647340c9423f844a02d4a2a41938abe0b1401f82652202550ca5f9140830f08947a98f491eaa3cb430381231a1a00c405a8f4a82f7416c827902120a2158c67141738e1e397a08dc39d021e032406d8087044a02140838123006202b413e811b124e27ac13e8b5908f60534087810708c65eb41b68b3282370e7423d80c9010e08940428107021e048c01880b5191602b40b9811b092e10a418382f3010e021401880b50182116468d976b0cf251e4376815508f1046e064839d023605ce0438225010a041c0878123006202d408583db015a4edc29184e309260c1c1798e5e82370e7408780c901b6021c1128085020e048c01880ad2af2030424e845723b6046cb4490b1216e10f4860411ba09e44bc8a294d9087e0aac4b28fc68193021c04280db018203240859579023608940878107024600c40a08225024600c407d8149028e0b5c0ac845719f62bec059847f230e2fd20acc14902b2416c82790210ac614ea0accc912bb64a146884149a2764134bc190da828f051c82d904f2042158c2be951b2a59051e64895db250a1ea4852927521b9050678d8f491e6a3cb47a3911f2bb63d2c3d480b3249648cc91f857d08ae0b5c67d411ba0a642d48a18f4d21be00fc030809b04be08fa064d1cd01b6042c07d80c920a63d348ae978321bd03260438085020e043c08580db018205241558225024600c40a080c9189e4a3c67d86290236331a064c0db02162e3c57a857502920e740438225010a041c08780db024600c4adc810b01820aac0a081f7029a2e3c03b847b028e0a6c06493b70699051e155810b018208940838087010a043c0918031028202dc1df84430ab60cd40a387c082830894b8e80b32c62150c0a0414981f6042c06d8b8f010e08940428107021e048c018809502b246940a44159a2f63d549b4905c829305247a9867b20b50526303815902923d220acc28726d20314818873910321b9a0a4cf1b02f63c32064c27d127e22543d940c1832603040648159010e041c08789650216021413b822104de09140b981eb05de052417a879111d237341a68d290d360d7c1bd84f107361ab20b9c1f7030e0cda0acc0db01820214124810f020e152c0648dd1010e259466340c9810e041c08780c112ca021406d80c9250209242a58cc7124a08840878085010e00c421591db10990326110810f020e0214043812300620324124854b189d0326087815f02b23a42060c221021e041c042808701820d141a4926f01920a0416a812300620a740af81731d210a76124854b05510a061649281265503260438107021e03041a4926f032609bc13b80db019208d42a18dd1198d032608580c9093a345c3838dcd0d720b541788788819303ec38f8a6f1ea2415c870913704be14ca060c10f020e021c0428221231e07dc06d80c1046a0b24404932b0a864a040ab8b048183043c0838087010a08848c781f704de0aac085827701b603ec140824905ae247c453815f05aa0254937819b10ee0a7406480c1297a3d1a064d04d01923c6a14ec27d01f62e3c8ea88451ba20a7420e8f1a853b011caed87a90f621df439c80c323c90a060878107010e02140c98221231e07dc0a6826f01b6042c03b827d0a7e152c12283832cf22e3c14e834305520b544a6832526765ac45f493b505010c96249837a853b161c04380850326091408781070442463c0fb827d06a249bc16a8e81066a1e24bf8870e83270a74043810f01b6041c0c9923705922024995928112c22c120c9c26f021e042c0c98087010a351411080db020e09f41928585048a0cb45c78459231e27ec0fb867d092e12445fe82d4865b16145d29678864b09bc087810b053a064c04380851a8a088406d810700ee09f407d824912c23ccc018918f012a39440fb814d02be3744192855d0aea177c6b48bcb07a219f468d847b2372066c19691d521ce107421e8f4e865b3834714893f112a25046384325812a09f407d855b078a16b41df8b8f2896311a14ec087010a3514085810f04ee088406d810704fa152c2a88543049233cc1378961053a463c4228d732462394448f8b8f0d360d34732867d1baa0b541cd8c05025e513c1f1944b12650b1682e8f1b209e414430390c4850324fc504419384de043c155808504ee041c0438d1b2862064c381854b1cce09220c9c22128621c0c8c795d1123e313a0c2c13702722a220b9c293109a378a0acc84d1355036e0438085020e043c08580db02e60ffc470903d04fa5edc41d8301030a279c0ac89ef0cbe4a040af88b5050207dc426817d030e27c44e3868b26ee511c196415984fa036cbdb818513ee279c0438085020e043c085817307fe238441d84570a0e191c137824526c2064c01888a71a3e3a0c4e389f126ee1a2c3d1854f261e1fdc0ac93b72672333a0c9c9f70326271c0ea89f90b820c942f589ed19a24c3a0eac3492079064e01389e726ee1e6c0c989ed1ad24c3a0c9c9f70dee0d5c2f58801261e1a2c5e589f0830b036c9b080db03262cfc0438085020e043c085817307fe09f4bdb818503aa081c0fd8ccf151a13cc1bd8b410736124c2e0944f166e)))) (q (q (ReplayFast.packedGroup 6 0x487c21c913481831ea447c87aa81634f8c54d40ad8cc60fc204cc27f0be609ea04bc27d12462802043c93516ad021613e861313cd018691c82fa80270b2c0b4400f85d60c9a001c079001e036c001914b22760e6c6b14011807e097ca6b4003800655e405680db0216043c083808700223d0c78d8f4700c25362008c00f000655e406d8011209e41341cd90570892417a008c0110af6003c05680db007e004c883910507364434a0786670001004e00780db00260214a6c82b5229e0e6c8b94085a26e0e6c89740138022036c009913f056a3322009c0db021e041c043844929b20aac15989651fad004600780c101b642cc1cd90b921621124860400f81b6030400780032af2408405690ab21820ad4a6c90b0801f0dd4001957901b6042c0878107010a021c0078f4d1e36004c0088f4b1bb6492c3d495db1e8d004e043810b01b602b40019579001e3c6c7a1810f020e004c030c2ab05662594786401381b6000cabc810b001e3c6c7a9837500263c3402187e90eba48cc76c40138116043c06d810b020e047406080032af23d340428087028200c2007c375000655e405680db021e041c042808700ee003c8879045002603ec008978321ad004e01f910b00c208641b3837501f64424645809d1a1a376c1f386090f7a1edc92589ed0e721d9c00987d10f86201c06187e90266103c1d683f1091e134c0bb400f86ea000cabc80ad0182036c0878107010a021c007801106ea025c04c86cf17fd026601f806104320d9c04c95db227644c404e8ddb0f7a1c8c3b382850025026601f87a90f62492c9198767247e376c22b91550fd215f415582b305ae3b1c7e44097a0a64134020817a802316bc11180b525b63bfc018944f07a22494ab4400f801e03ec06d80032af2004482d8c912509004600780fb01b60304001957906ea5e0c0a480410f01003e1ba800f01b6000cabc80c10216043c0838085010e40c407d91d5028e0564a6c82d708ae0aac1598ec71f61003e06d80032af240c4b2f90da8007042c06d80c100063d347a38f531eaa181c62640038216036c05680c10006003c5c790ed10120d94502804119aa0dcc3d4877d0022439488890bf1faa026c737824d0475004613184551f61003e00180db015a021c0078187140a01041b987b10ece0044132809710123a64303917d08aa3f4a04bd0c920b5004608781070022089ca9782ab12ca3672008d05d10123e3a007c087010a041c087810b01b6088c00883dd016a00c408e800e802309f45ac400f924a331a001c10b01b602b4060810f020e021404380fb016203140018095013a026404b800f140a0dcc3d88739018e004406d8a05018202b40438223010a00c4a1d810b10c6043c083807702961a8406492db22ae36c48aa40c995f60d140fb80c9023605340f087a306b627fc5c181350ea5052e0438085020e043c06d82230336218c1a88afb15e207dc1aa93770f3607fc0a68720823707ec0ff89fe81930d641aa8b8c8023043c083810b0162088c06280950062249408e80fb000628141b987b10e72031ca1d80970132218c13e80111882282c95e8b95068a07ec0a7835917ce07843d195df174d00467848a05250d003e06080ad010e0214083810f0216036c0588223018a0254018943b012e0264008800f0006218c89e9105227642c40c3811d124a3f1489a80c9209a0acc78b8435133d0326882810f020e249489a8625227615ec2af8e0304fa310450592bd172a0cac1a28343055644fc0a782dd0eb62f9c543859d0b361a940fd9308818b09f407d8173226644f489d90b1030e157c2bd80c9018a1ccc39c87170f9e20642c68411082a5514a6d85c70cc60f9428991310b321a8457a8be5016a208c46f40c9844600f47e2811d14e22f12058c0fb016205cc899913d21b644ec0c386e70236205c39b80c5007a20247e240b18136437c87190a521b643942bd8f5a815b030406d810b021e041c042808701f60894064839b015a02c411f80b702960254a2a414b8296061c0b98f531e9a181c7aa4187a26644f4303913a8297052c0c39159226611248b0418782e644f486d913b216244dc3ff913f0dce15ec33388a282e72814a0a414b9ea23d1c2248f5682371c9c08d8f531e5a3d1c8df8f1a823750540a440b7a39a2e3a058c0c901b602b41cd80c1010a021c08d9251044a041c08781230062025408583dd00ee09f407d80b1073205340f5853f0a9602dc6b9833108860aac6238ea50cfa488c30d411b810e0214083810f01b603241cd80c1070202c48ed8a7e816308940fb8afb01622bdc43f82fc81630aa4a55854b0c5211d41cc40ad823603241cd80c1010a021c1128107021e048c0189579021609f40c3814b016202b433e925104e63a944408d790bbe0d340b9924106a1052e083810b044a043c09180310296061e1128afb066202da08dc0c90736089406080db021e041c042808704fa08fc0918031016607dc08d83d114563b4c8ed84308297048c13e8a2b1da62bdc15482a10a8619ba08dc0db01920e6c2d6827d0bbe177438f867d1d45032606480c101b6042c0878107010a021c07d811b0296061c7a6414b820e043c11f819322ba42f48a5917b22aa47346ed814b20b5064e083810f047e322c08580fb032645348af90bf22ae0d9c8e6821900c202746ed83e7058a) (q (ReplayFast.packedGroup 6 0x3e8c9138231231635342329004808b3fa4014901f08f6407475e81591f5e0114014901f02963fd42cf8fe9200205ec2b48719203905ee7f4804700763e8c0038ebc82974074014901f1fd240042b4814b02f63af441687ab0e2e1ea43be847b0c0e028c0ac8fa31f5e489c13782d71f7205dc055805104622f3c15587a702260a2c29b950082f740047f48087073602320a5cff1200200a480f8fe90ad2052c75e882d0f561c5c3d8872f0f52492c01d95052039052e7f48087029505ce00183a082b3017401d85692b9215ec3d48d592bfa0ea469892330c0a080c4ed953a814700a480f8fe902b20114b2f4029814605cc80e80a30ae600a4abe8fd680533fa405180071d7a57243d587170f621cbc3d4877d0ac6400407e86e32bfa483c3328faf0016003402d805902da3fc420e9227272a0b5c15580290f4d028e7f480872002028c0a5c0090119028e7f490011f4615c475e80a31fae052caed94d90f520aac156924d0002061c78c80fd12964a140bd4187810e21bc80c816f07aa3fd40c3874706623ee48ec89ab2015061ebc592af1f724764805416f8bbe249ca89954101bd052e7d18ebd01463f5c7f4857101f6052c8c2920f2bfa3ebc0b7805f20263fc4239823b1e3221bc50c414ba03a3af47d180a31fd205641d09227047609d478c810d0296033c06a81d102462f3a0a5cfd71fd23e8c4f594d9061e2cca051cebd1fd24004043901d0326056478c818701f6028c1d09227256a07440a585de83a30e941ea94d91aca0aac24b950a8147028c5a14187810e09fa0b4c09d220207442cf82651036136466c414b80e609dc69d8d78810f08647dc814b010e3c620a5c14b203e16840c38ebd1fd200ec2ff82631e45021e0b48fa31fd2061c75e803b011617fc95080510462407429f82ab19de57246ac85370af21ea47d78ff10efa07bc039922706021e9c16482d72502021c1458399271a044c6b442199fd2061c75e901d007617fc1378d591f5d05a60c38ebd1fd200ec0a5901f25921ec43b38569243a01140b441ef8296407c0c38ebd0bfe09bc7f48fb923523c6492d8230829740740c38ebd03de3c642ff933f1f4600e40ac8565043208e42c8880f0ece45241d082ab203a061c75e933f1f46056430a808b0b0e489c13a8d2d0296209211cd01d030e3af499f8fa302b2185c30a827d0aee15e47f89227010e17541ea81b70236359210ccfe919de2d0c2bc83d511ba3fc20f7d01d0bfe07bc7d7857b19d63fa20f7c1871d7a400407e901d03de3e8c13e85ff14f64e547f483a10556158ca968ceb2bfa489c3d48537001a0b5ca8e87a683df40740c38ebd032708ec0ac418784fa0024048408784fa544c2f98087030e30fc7d14187810e09f40f78168810f021c7d1827504de09f406f9609037e51740c3901f0c2e14b48008f1f1896052ca6c8fe8810f09bc7dc827d03de3af406f95131242022c0288231267e3fa480e80312b9202ac3d48ff5249a52bc5eb84a52c120d240439018830f09f40f78ebd0b7617fc80e93710abe1c249238faf030e064c7d141ef8012543a0c9c231261e496a0c3c04515e905a675e8159203901161308044811b001c7d1901d1686576c3d88739011a03ec0858f1900223ee40b4901f04323fd41378faf00f208e20b4c60704ca2eda046cb43203a001c7d1808d203e07bc3038169176d02365a1808d0432064c7fa408d800e3e8caed87a9249a492c02483d51fea061c0468ff081473fa41ea8ff5267e3e8caed91850f523ebc13788dd1f723fc405180da8477407411d825f008908ee2b28e730eca1ebca968fe8847308e47eb81591d7a002411d8bad04be3ee496d8331130d08ee0ac8ebd00123f5c113819301f65e0c7dc92db0356250a10cc3a704323ebc1d380090476023c0348ca5106a3fc211dc0071f46407400483a7002a49447f483db168a46fc36083e70bfe59e41ca8ff084333fd400480071f46019c928808f11ba01247f8826f1e320f9c7dc825f175d07be004901f03de3ebc033808f00920f720f7d01d0c0e001c7d191bf1fd1064e0038fa31fd2576c3d587170f5248cca6c965f032605a480f41938556001c7d1901d07aa3c6412f8fb925b609bc1988faf000215ec1f882ad047a198c7eb82d70641061e1f38ddb298e05ee7d7804584de3ee2004cfe9000640740038fa30aca05ec1cd8ff10012374ca7c400982f60e6c7f89001008a407c001901d000e3e8c2b28807101a492c3d7952d00123c647fa80491a7905ee0038fa302f620343d795da82f740740018045203e06dc7eb90130cda374c2ca4045808a001c7d182651e3209847dc80a92bc6072c024800301ba16ec0b483d8808b001cb2f8fa2800f407402692e5203e001c3039000800f3fa480e804d25ca407c2af8007008a05dc1b98fb90f5609bc38b89bd1f5d001e7f4901d0e26001c7d741778b423c64022826307e505ce99f8f1882d309841328fb91e3202d47b741599f5e3fa42bd805d02b2090416b94d90dc634c415594a51fad05662b294cf0ed9052e17482ef1fae0ab400041498be225420a3c0fd2c6d050634384d1254d04ce0f681e70399046e940891115ed036e926924b00be0f9c0f7837c80d707c417d806a81934e3455396b5149d031e99b82f8818b056c17b40c38186383c8bc40c38186459421e91388187) (ReplayFast.packedGroup 6 0x43fc21d90f882c7058c0b3836288b72cfcb0b8b788113012c97a8c7f0111115e0c18898889306b409e81b903d104d62288134887f0aec0034437840a33da21ac6df0db910c6bbf827d2f95106e0ff8a3a882b066c73189d1142910469f99357119d100630391be87ff01dc01243f384c2544209ac44f000d00ae0cd830f026a4d2401543f1809e0f8a1f7c0032ec10b060f582c087c319ac6d19056878b19a419b413b938e04ec4f043bf94ca50321decbf9144e29a21dbc05d0076158c2bd8d80875b158ca9643a981f62b4c208851307ca052a1cfd5db06e6158c82d43858dfe5ba21c1c0672b5a000c985437d8e124dc21bdcc971496122c3ed437780ba19c433392e1147d0dc613e89f480db117c036436d80a2235a036cc05004e01b21b3d2270132312cb8d4361888e357c0e0845124150d7e1ce8357809a01a4bef833d8006022219bc05f1c590cbe2bc857b1fde489c7d6432daefe13cc561432591565f72070c05101c10c8658a85c115d50c1e7ff89811f3102360468f99006e3b12179c0cd035a229c65642e7a89609f44cd4239803e08e20b4c56b02d107be01181ee85bb000c1d242c583da116a154c003073d05ee26d817a854319d4289851e81d3000c074408584fa021214ec22111090a1e2bf83e0850b088472642818442330a12bc96b1d0d09365748352847b17541db423b841e233211cc0231c6107be00a838481ef03dc3a041d18c622bda0bdc20709160d820b9c4a31cf905063748bc3086d031670e80c5000e10ec7bf40c58872114c7894085810a0314109814101da05ccbb78528828305040b9c0c5010a1ee20a0c0ed018a084c04293b71a8e0dec03c92b1184d031606281730282569c35e86b70b5e3dec00180ed044632e40878273197e39b467d414182e601e42d78085018a17642b98173000619f4b128cb904de043cae1814106620d0c5718f0a82e7021406285af02e6088c139826f004a05ecad38d791802232c193417b82e60214012957f01f615741d2847d055632c20b9c0ed018a02141398025063e0ca432a8d7924f60d4a062c0c500f203142d7817b1ef605ca0bdc0032c4a570a0b9c085018a19f4aab85730006088c0879625197222b40d58f0e818b4a2c042c47b04e602140f78239018a05cc78a92db102613e20b9c1ef018a01e411c94eb010a09bc13980ed03a208f40b983270c860b9c34c417384260e84088970f1c15031611c808504e603b40e880c502e6084c11e812302f6000c32184e50742044419e916682f707bc24f8273010a08e40b981ef04de2bdc0bd417383de128c11c81ef04e611ec24e8d2b09f103160f7826f04762bdc24e826f0476031457b823929d607bc0428273047a0e640b9849e847708e40f7808504e608ec0bdc92729d6190c36f817b168508f620084e52a9d08ee11c847b09f207bc11c892729d602141398d790cc234ac5a14239810a17649db81ef04e616bc1118d7918a212720f7c0850b5e088c11c81ef0bb2355a0f7c239010a09bc13980ed03a211ec2d785bb29d6249c799823b03de3414272823d0d820d146dc81451fa2498458f423d868a0c0a0f7cf330e06172cbde81ef0006043c65c8f7b19f507bebde847b168612641d081ef0732008471541ef925228dc0f7423b810a08e42d78f331a361c0cbde8459124e09bc23d8f3725b6570c00f8027060e5ab4109810f1a0a360c38a83a1212d08e604282730ce635e20a0c2231ef622b461340858472074411d972b0bbe09bc23d824b0b7608f4b3a8141047e021498186ff16f62a5c4f993c910962cac5879003277d08fe4728b6682835cac11f8085810a2d0459d814104834df459c423fa6061bfc9ba8b7b152e27cc3cf93c327924f140a887df16de2cac3668cfe847b074411d8ad6847308ec2ef88451a8e09cc0e8847b01f60f4411c84fb047a369cae1837929420e8456a423d84e6309c1a883391ae2362c1bc423b8bbe351c07681d1042608ec11c976e8477177c10996790b5e351c07681d12ad6086412b82392f7603541ea925104760e847058f7b03d108ee6c2849e8473000c03c935d184d0866bc597d28407314446584a083a30744279820304321ad413989671c8243aa10cc1d1041e16bc1a483472b86251c779420383a203b410785af1ef60d1c0fb95c3060e11a41398d7883df02140f78b1f24fe5eb20f7d5bd2c921aa458e41d1841e16bc6a380ed0bbe3dec06b88452cf207440e484f12ede0f4492880032c4a32e403c814b2bde126cae181ab0d1a0c0c74c41d1841e03b406b811101ae39d4107800311564b7a0c9c003011d061e692848282f71c1c2498d9482ef3a6c9878e432045038e2ec80e31c35056613e976c829709f4001976c814713045af408d8072010c75b4087810e421c2b19064810f15942b89198808b011437f86f519c9011663586f118dd00a638686191aaa14b2004c049021634f2003c029203e001c7d18fe90012252478c4009a03a021c004928d1d79002600380a31f45001e0048029203e021c003901d20020e9427640099fd200a480f8569010e11ec800814b203a181c022817707ba3ee464c80091d7a05641378fae808b4004014901f203a181c0a58ff51fd211ec0438045011a3af40ac8faf11ba49446518ff0808b40740a58029203e3fa423d80091d7a0e840ac8faf008a))) (q (ReplayFast.packedGroup 6 0xec7e98d591f4a08c4003844f1fa20b240e590331f9249441f38fc71a9e489a0cec19d1fa50f2e04d857104be1e2a0cec19d0a1216347ea419d9af63acc2b180fd15a60eb43d587170f621cbc2ca97cd241e002c02c805b091e2514103841d033a0f2a2c6c3ad0f5a4a443738fb10b1a26bc2ce458d875a1eb494886e71f6209bc1d4cfc50c0e158c7d2857b08023e5402685c91e1a54b43d587ad0e2e1f3c948858d07521b9c11a8fb1000e15043338fcf1ef625bc2278dc91fa117267e28007089e3f4408581cb25a116ce7ea85b31f8a181c054826f1f4a26bc08592a12886366c95e45b39f8a181c2af8f950802576c7d287ad25220fcc1378fb08a1316cc7d88fc52af23e54b2f825f1e1a042c4ac85090e263e922e3c87b1fbd16ce1378fa52af23e547e294d9010a14241b192772ac114267e98f95008e15ecaed940f0f5248cc2848fcf07363b647e345098cce001a252cfd1249a0f547e494af23b212944d58fcc88870cc41b142a78ad614220abc6170545006619892c11ebe154413882a72c62110c00c8157195a241a1f3d4fb07ce1ac43db45a39f6216761378fa48b370aac6808145000d16663208006853304dc26e82988b2f09bc8dc45918b0e01cc68f4589809e04745e740c7a5020e642c180c68b0b27e418a8b408b031274012457f9e660c0a0eac1d506023ccc1a483028acf0754180867d0e0613cc709455d802a007c12188c68aa717cc38296810f8234b2123c5530e1227144df93c10cfa1b7c32a839b048d154e13e81b72f550196194831f0caa0ba46bc8ada80c7018c0328d4a88fb2d24598847d2605061613e8aaf13b20c2455e413b830a04ea2a7c2431cad15169ac86c28a7b0b0c449451b81160d3421a95d0887f0ae421f44f7995a2ca225ccbf313050bc61788585049200844b144b3838228aa11dc1050475117e001827e8893042c0124447811622ba1e6c0172991058e6c58694824304840b143cb824250821e1c1210ea9078609081e086c3048436a42ed998a469a060c57b0181070e8ad91770c0e45d20e0cb9f064d04d60e0844706c204d480640af88f619f4a35406d84fa542403680af03860e7417683811b3e3bba176c5ad04fa0f2c417806c838701b42d6827d038620bc1e541c38c2a01b41cd822d04fa02bc1e1840303da079c30b808b1b3e22b412b8a18815f01b4057839b04fa20bca279552815f02bc0e481c30a5e13dc259836e815f16b413e81b70bc215cc30a83531bc2309c68185c522a501b613e81b70b5a1784a7795090c2a0e841d280f100e6185c1c980af258a01b4176891509724b5427e81c9068624ec66342ed81e211946d2866107f60bb40fb94850a4a13fa1c9cd1b286102be13e85ad074206dc30a95090bc2185c1d28573015e0e4ca04849306a60d4416a8d03066a291a1c9c3a51b162864057c3a12a120e94a508393079a50240dd849d1a9a0e0405781f6879b16b41a8948907990e4e2d6922115c23dec12642d187420e940968d750a6e5cc2151c6150546513c2e9808b0b5a1adc70d86c10796337c0138e868547022c35b8e710aae27f436086b70ba6022c2d68d791196386c7388a3d19be52240da42998dfa496428d4297933209f46f442478f8a03c2096c70904fa022c30a82a307ae0f542eb85cf0ca217540db88cb1d422454123812d1c425e2c13e847b013249440f393c716a504b6123827d01160a8c2e785d51196245430a87090ca206dc75083d507ae0a642c49251025a565c1c98c8108be119c10a8297143104b62c480d901a2324c18f844912e204b432d80c8848f185438482a30ca2173c04585d5119624542eb8275048e3884b0c945d06a1091e13a827d0116173c2ea88cb122a1c2475081b70bae152c1238cbd05a214f4909854485a309f41eb82d127d61a7c6fa45458bae32f413a827d036e0f5c045853d042a3bc450c453d81b203440df88a909350a8e151827d071f06dc5a142a384fa248430a8709071d0a6630a870904fa0a6449082a3071f346ca18875901e10a8e13e82992a261854384894f05862f7c153833512ad0a6630a87090ca20b0c13e94dd04fa022c2e785d5119624543848ea10c2a19440db894f1226175c1ea83d701b24fac06882a305c6162424d845f071e1314018829925ad14ee2d68d3d07aa396a284c0392439048629d88550242219422788668243215429e885b0a9e215c090886104ca219c28488591a5e1f7415a94bc8a1314242a2412190aa048422a8866824321542a7885710d20484add454f887a219a2a2d53f0f8e1d9c2b382651b8914f6433853d0a7621542b68d408a7714ec42e453d90b22154433853d089e1b04432453d889e21941e8950908aa10f4434953110ad14ee4338855089e10f422a886510ae4e04434453784fa530c1ea95b501bd14ce077823b0d950bb617a82ed01e1147e1818a6d2079108e180930f0846408a28bc70b2d7d0bbe17794848a0f083cbdc40db813a036a282c6e11a321dba276c1e907251346166831e8983083c00180d72f7112c6492842a8923000c44644218062108460642e585ca32b2241c659132d11fe2b5927d243911e655886c288eb145c4bc44699cfe098c1328f9086c739841b18007056600021b1c2b512050a6e9db827e84f339b42c08279115e0a6c34d40c5a5d2031412f82651f6e) (q (ReplayFast.packedGroup 6 0x82c54d8b01017a4fec5b193e50e761e849b58b3e8417116c5be827d13260ff42038b5b16c617c410586d31701082e22d8b7d16b6082c59f43fd88b62df459f83fd1702082c5ad445b8bfe09fc59f851308b65dc4a3584c116b513be139825d0d1e143a22dc27d16fa10145a68b6316b6000c73543fd8a260754485845a82eb1fcc3f887430e9605d40eb81a2805700ac5bc420b84164fac015420b96f2270c4fb41fd83061c0413e899304161554981844d23f106065bc827d13264d9c9818407169a2d8c2f883b507fa0e04537402b95361c3401584e109ae2e042778b7280572a6c4fb81370e1a07f40be818103062cbc5b9869d09c64f1c29381e508f62cfc0158b810b365b74589830110760a3c2cbc59705ed00ae271827d0bae0f8c1a280b900562c4a0feca9b13ee1c340fe8b73167e180c5c084ef8bae24020feca9b13ee04dc13e899303fa184c5c085d709de2cfc41f83d901720e9c0d187490fca1fe436292bf1601184e54d89f70c322cfa304cb4d0c122e0454d861b0c122e0459f8a9b2bbe1e8c3a789f70006084c5c08a9b09c2184a30dc9f716fa2cfc0ff86f51326577c5ad83f50c322dca1fac4e326520fd45b146198306180a309d69f01725ee2304cb7d17022cfc54d8b7915ca4eac4c9930326ce181623d946b14de10141548b628c07577c9f386c8882b2a440a28414852b0a5476144a7a10a47bc25396732381105620a80da8beb124c12c45e1804e02a453145dda87e2a141888a1e8b9725f411545c98d82345a2bed0c30afa460212fcf8904be43fa2e2c70b1a9116ce9ff83dc81eb1b7c73482fb059603d22d3c853045515362a68047007e3d622a6cc6920c914de381890f0a1d03ce1ed83dd0d8213ea059c0f3006202cc3b744a7a10a00fc7b943f9904e0fe21fdc3b302950fe65338f1d007a3e5a1a3ccbb2b7a3182168c1cb037e06cc03783471b5239dca2e846d177a0b421a3c06f1dfe0b46055827f020a4d44253964b04f501be13e8905015635dc09a400990de36d409a806f0a6e0024168812d094501be004854d074200241ea854d074a177c6da8d7507f60fe41c08d790b4e544c06f834728ba01bcbac45a78d7a21bc0868ddd143115366da886f026a0f542ef94eb1aea513c6ba83d51b5258cc1fc945d1af25c3c2a641578b5a17840ab85dc816702cc0fb45a58caa231a2d1cc35077a1014516459d803e0054084810b2c3a22aa2bcc4a30455155637a874525f50cf62bc93ae801b1df491982d91be200346c4408f867a023a0c9c04d25fa019c0c945478aaa151c2ee4023802a008c010970f116d16360db8deb0982572a200c003080114ee0a2964701b510066c58cc687ff000c1f9c38107410e7e4e4814501b508ae1ff8ee1045645648b79137073e45c41f990b9080216721f9d15922de0e7c8b88607226e158c1ff8ee1045635cc82b95db07e61eb21cfc39f07fe3b84115859d04560ffc770858d1ea2012429d85ff226e45bc8df90b924a2168c1ce8587266e17cc2e286170235168e1ff85a51dc116362c683ff1dc2024489b83ff1dc208ac6b9905722de17fc8df90b904de438412f94bd0c2e18542e2839d0b0e24449384011a26e45bc8ac8563002245c430385a320ae576c20087ad21720fce94883f32511168e1ff8ee1045635ca008c3ff1dc208ac008859d9ae6415a008c0110bfe0e7e2c6827e80230ffc77080111ea245bc8df8713217100461138047073e1ec439c916f04560044870826f217246fca6c85ff2b4e555c3609271066208622c6d16f07fe3b8411580fb1ae6042c82b8f510b1a159404290e104be026ca0a91368b1b0ffc770822b1ae6042c001827d22de45648b88607206a2eda209c0350abe37da0ddcbc908262f1a0d7c1af037607da2c5c0471aa111a62348e7f1f42097c7db457f821624320e6c13d039915de2bf903c8a5f0334453945c8a130b8c56e412982525aba252c50f066a2572247d351037e334a224d52112a10f9e07e89b687970b2cb064339a8660ca212cc3cb0d8209642ef852f04220d4403681e703be185438694ef073a5bb427e837908d64a5212cc3cb0d820b7404596bb07a20d441ce83e70baa14bc38686150b9e079c12c81df266e54d42ab833901310f9e16e827e87970b745e643af9f6a3e7c1309016875350b472a4365a4661df4a8c944086370cd4956421d863609220cec3dd152105be2b582651035036e7e58fc5033a17fc1d48fd502de4e5410e8fc901b63ec4042827e843b15cc2d685dd07a236da06dc3cb1e1a026c0ce8fd307523f542848eb30ac605bc003939505923eec30f821d25ca0054012882d0f5249341b285a701b60ebc3fe8fc707ca10142bb858b1c160e541cc849716f10f2e1d48fd5267e05be1d48fd5033a3f4c7ca83cb1e1a142475985632bb653643d4923307ce3ec4437816f01f61124afe920f08f6016c3538363094a2cca0b7c19d0bfe0ea47ea8fd31f2a0f2c78695db0f5248cc1f38fb129b221bc1558363094a05ba1f3c5091d6609bc3b88fa487970ea47ea85091d660f2c4a585a2875306743038fd2833b067478683a91f620f9c2d98fd287cf14241d48fb104de3e944d78fd28753067478683a91f2a0f9c1308fd510de17d21f3c3a92cbe3e521d4c3e71d6614247ea819d1e1a3f4c08592fd07510f9e0ce8f0d00a2) (ReplayFast.packedGroup 6 0x56cbb58003004a125c1d0802d00060ffc1d0815b2ed6006c042827d09820d4c1a8814b07de220c22f414b80360ffc260800302b6009424b808506a24d5413e8845084a0f02016c3ff010a09f41e8918b1455006e00d808b07fe17442ec815b1aad006e00d84c107fd006e0ad8003004a1b0468b8003093a0fcc0ad86c11a2e127413c86b70d7a11ecb9583ff04fa16ec1de84010296195c10f802d044a006c554800128923b02200c15b0d82345c1148145080109e635b86bd07fe17442ec815b0cbe4a0457b96cd17de0d2c1998278877b09f41de8c351d2e28b21ffc15b00060ffc0124237869208dc61543ff82b609f42ef83ff0e063cccbde976b29d6000c1d08085189602146e743ff84fa177c3608d17093a0ffc23d827d09f1117e9138a2a82b7117c35b86bd010a09f40ad82290966117c0ad82290d6e000c6b883a482b7056c704845f0d821adc35e808506520c7c1a593d1095a125c9aa84271431056e22f8003010a09f410784c101da0d2435e86b70d820ca418f8eed1ae219540ad85fd1c89117e13e85df0982118c22f827d0b1a211400183a5074235bc50c446388be09f42ef84fb07ae102a22fc085228d0f0646d8a1880370f041a4801a88b70c346be4363a7161e420ecc45b073900061b180010576076222dc089074111462b985a888872a044bd8a0c886b106c3348f0302ce406a20dc00702ce3c1a206c0ff08d211444e0415b82b6090c515893915264a7a205c0032f75102641d832704550ff613e8371167a2a64b7e8b7e87f7255409e43bb84fe489c18e806484bf2e6c86940ff96c2097c13082651e7d037653a8309185902962f98a6281274cfc13e805101fe037405280ab2bea248411882cd0776024c9b8870d2542026429f8249105e00941fa815f091d0fd66b284a087771c240968abe8707157445a41bf8e021bca07fc231012606fc028827d2c3a034416692a10a7e0d7407f80f086bb09d45308d1e8127014413e80a701260d747ed86d7267e21b21aec27d01be1c145f042b19982318460f883714b10036158800c85e31b6417842d18dae10d20aec15d156d074636f81d0858b042c968429d802e17820f7c1fb0835008601081ee8537013c162429385a6001a142c487132101c6038829c81c71744071420b819a0a120e8c6d91de906ae1808ae28297176465f4127824e377207fc10b1d2503961a89489289e1032044c0e5011203fa081cc3718e5040614782f681ff0404072839b029655e44df86170c2a000c03c8077105e367c07f8a63020203940019579029601dc03c86150c2e0e6c4df882f1b3e03fc04c81f103ce17fc0198049020606ac2fa8e87198e40f415585b48357127481281d0820726fc04586630cfe126468d8651259a3a1c4b68f1f186e552c5fd84a681ff16bc12e81ab01fe19fc68d89571d0e0c0c66340ff835600ac81e8443161a26145838aeb01ce1bec08180ff06ba2a249bd8b1a83a3234c0418cc68203052cabc80e50c2e18541cd807900ce0e4c149814b2af2039430a807900ce185c1c9839b137e000c6cf8e9902022c6c78f41019d3226fc30b861501160eec2e785d51c72082c24e810103a2253c5734293a07a20ec16a8293047a4c3a105c6170c2a022c1dd85cf0baa4dec71c820186a608041a8414b88be0392041c6170c2a189c21580831d0d03965df827f0216043c08396250296082c1c1827701ca345c2ef8845143211cc1d9840d096e3bc2072c20b04ee0e0c0a58cb900f255e436085230bbe59e49bd84e325de25a468180e48417052c13f8107021e021403c8a2b0db65dac29686c100c6177c422849f09c62bdcb2b8dec829709fc042820b070609dc14d83fb02962d0c23984ae853711ec84b420b84fe01e423d8a2b154e5dac0a584a100562bdc9898e4884030cd416a41d985620af47c94181aed6354a044c0030111040616a835d1a020002072ccc70dd210fc5844001800e0004157836280c7018c96f4083896a118448a40118a26133428a80e503024984080818d08625a1410780ef04fa03ec9148567124a020c75c83b30db617e40ec84631ba200440af807905a21f220ecc5430ab2249c61c408388da393c041418181ca144c21884cd1a1e17c40808691284a1c1415186c28203136c64e40e5899e3252015c10116f203945ad802b04fe4edc260860881cb00ac0c08b3f16fa1bfc0808b7903b22e04304821113ee081451797e30f46264c3e58b5b09e2035c9af95b10dae1b6c24f820109aa2dcc0c688a1272656ccace8b63074e3bc40729390840307f42dd83e283fb506cbbd41d996b600ac080829b16f106065a6802b03b2182454d818116b5076659f802b16fa1bfc0808b7909e627dc5c08205145e1e7441481d906862c04597852109aa2d6c5b984c107ea264a0ecc10116f227dc59f8b13207a0ca409c88d101b62dac99e8d26830304045bc89f7026e2cfc0158b7d0dfe4edc4c9840916c64ca45b9818309ae47e2015c10116f200ac54d93eb16b500ae0cd8b5b005604061058101167e18245ad820b0a2604045728b81153607f40c08b7282032c041058a9b09ba0ff45be820b15360804289845b1326102c05e92cb0fe21fd43a5873b020227dc0ec93ee88b7144c1fe8ecd16fa082c54d820108b61fec47786050a39116e3d29377167d0ff65ad827d1326))))) (q (q (q (ReplayFast.packedGroup 6 0x4674b228eeb24763f748cc82df21860ddc180827d048a58ba16fc2b724763f748ce96451dd6009c8cd80931eb209bc03f90e8856f0adc30a861725ca55e46eb801501e20e4c01542b781260adc1ee913323964f0498742b7a33644cc0498f5904fa0adc13190e925b602d413780f1257a01348e593c106860e0c23a42b7a266472c9e093608517467430e91151b0e0464145425f874226220b6d181067a4662090c16d024101fe03f8077005a1dccae2407f825e01dc05c807f222a0adc08a861f0eea0cac16680271a7e0d341a5827705d65a046e68c2b04fd03061669237002e08cc2a0802707ee48ec12b826f27e20974195825f01823f747fe8b9b1f51030603b80c1056e0b7a060d115224242b40608d6a84bf47d412f919c85bf0454146877f0ed61154016425784ae591491d8eeb05073adc22a8ef884af009c03c823c848b009c5ed423d9d8a099477b421986122aca09cc1390b3107b60258a35011d001e0a2800680eb07ac0f6807483c7007c00b808e837706ec06d41c19e0a3bda0caceeb02ce3f720adc0ef04262f0c937804b2f25055623282de82771fac31e412d892614a2032cc9d13d6314c5fb939d19350156baf8a86805b466486187711dd5009e0138064800f30f409d8006804f056c5a1802700aa056c27193eb0bae00b404840e5973a2eec9e18bb281232a3c5a38b31169e2d74674402780aa4f1c0f381e50baa173c2eb870d005a022c30a8027013208640728daf252a0242072c0270c2a01549e381e7005a026410c81550baa173c19389711c7d02466d7833f1e75009e02a93eb0bae572c02a8e9f0e1a185404893c703c64fac2e785d702b604b41ea8195004e0704bda825701c9070691384730a11065602a870d0c2a3a7c04886df06d204b602a8e9f0e1a185404893eb02b623741ed812d064e175c11e869706a1015602a8064812335c40e0405580aa02440ad847b06023922048c091005a0e3a048c0910c2e022c712409180aa02444858cb48123056c02a84cd0602410202ac15b16860a0c0328195005a024417283b907aa17542e7957f0116185c1768329064e0b3c1618daf048a015464942ed81163a82172c5f107a217542eb84a30936513c016808b0716365c10c834d063a0d9a12bc257097a3682122d44f0baa173c2f88e6d1b5e4e3412282e9122618ac34a8cdc850749440cac02d15b1019613f802d85ca021413e802d00ca035c066820f01a606cca75835d14550196016886f010a09f40328845228e0d4c167810d020a12c450c4065805a0b9403c808504fa1af435b810d06c6008c1b0402d803601e4bdc82e504fa0214515820f042607e4bb0938b060216ec03284cd0d82177c74e88890dbe1a0cbdf8aa1005a11eca0293da805b280c1a3802d2806316a032c01b00f25ee40f382e504fa02145158065059e084c0fc83010b7628640ca813508f611cc1418bc1076617ac62a977119410b9600d8079010a09f418085bb0bca1b8417282ed0c7a17f49c597b92f763a7414a81f91e2a111c1f485d908f610c414142ed85ca01e428342e584fa0b9406b80d30bbe151c082852f06920c7a172c86f04fa1b9431e82e504ee344c18f8229059e2114b338a1885cb18f437080851d3a0d0411482e5063d0656180815b032a5dd4b7a820501da01e4218927b06b61e74414808527160bb435e86b70bb20d8c31e8295088d0d8e045853709650d86515943109650bb60ad97750b76329c8a38e9d0dea1a0c21786ae832b056c04580ed00f202142fe9251289e2a9c0648073256a14cc004836307760b3c0ca428397824e94bc042798c021a8c1b041d592a60d420dbc2d906ca1f620c6caf7031a0bf424d849f03ca18ca0c6c655093d02f627080bd2d3d007613f8b3d06e200745bb81b700565edc0ea84f316fe063458883290272104406d8077038a5eea0c6c1d5031a0d0c596418d84f22c8400e8b77036e00ac0ea84f316fe18dc1b8848d2f6e084c102808b0d1254943c3864709aa2da45ac8b7102be239c0c6884d07f509e600e8b77036e00ac0ea84f316fe18dc1b8848d2f6e081467e41d5803a2ddc0db802b07fa4edc5ac401d86e2122c00e932d153100761b8801d03aa270c5bf401d811609e426684db09ba133c5ac8b7f15322dc41a4820f01ae239c91483cd2f72537c00e42798c1e0dc20dbcecb16950656251813482b7006c0db414b8096023c63f92a8827f5ac411540f3ab023f6a016d303254e31e474b8c8c8037006c13e967907fe000c1de83a1005a0f441eb827901e613ac34e835081e71304079402d877a1b7c36b86e10006056c012802d07fe4d7c6c58695027e0f040a5413f80060ffc13e801b077a0e840ad8025005a1b5c9af849d0712362c36f84511d1a021434e819507de0f5409f835100064a9409e82ed050504fe00183a1004a1b5c9af849d08ce1b842488351027e03d4141cc3d1422439c14143ef87b6035426243bd8006056c012802d04fa006c74688452cf20ffc1d083bd07de0fcc1ea80d52cfe0e246d543f380060e849c582791b16131a1f7c3bd00060ffc1d0815b004a006c13e802d108a59e46b7814b07aa09e424e838107835c24074820f1b4e28621dec00307fe0e840ad8025003609f4016967907a20f5c9c582791b16132c26084fa84f3000c2fa8e8a82970f6c06b83c0805b) (q (ReplayFast.packedGroup 6 0x844adb8493092a119c0fb88c90652027a04ac08b042206240d8818b035a03040508495012a335c19382c7027a090c69940958312062c10881b1035a03040508495013a0252060c40b00fd028606492db04e609742a48390812b0844adb849308ce027c04a81f6813f03b407c8efd04fd025610881b10536025204ec08b042256dc464849f08ce07dc0de81ad012b4e2c03fd3c704fd01ee11e8eaa8087095c755403d8abe422201bc31f2ec20bfa016c37d0651004e2268f98801b00dc8cd801320ca00f47ac854d04ca44043ae924d00f600dc8cd801320ca00f47ac91010eba48cc00690e925b600b41989115008601e4899407ba3120f742cf8169013a05bc1d8847f0a72465a021c0372336004c832803d1eb244043ae923323320034874826f218615ec5ec403d801a43a40099065007a0aac00c911505660ab47ee80b3226500f601e801320ca466477591490eba48cc016c00d005a43a201ec00d21d2042c6a18fdd01520124111859d0212370c018919704e210ec4929192806f009c6eb8036805b09bc01640378056467401391330026419415d800d21d209bc861866323323b4400690e904de430c009808724a64662006c0372336009c899801320ca466403d8663233a19f415d800d1fba08343b1879300fe00f401b919b004e44cc8cc801320ca00347ee820d0eba1df403d8663233a11048c98043251e445430f8e6f0ade0cac388403d806e466c0138013233a00347ee844123260b54095862f012a2aa401e4095806e466c01391332332004c832800d1fba08343b18793233a0aec03d867d0cc601fe16b83190112065201ec0372336009c009807b233a00347ee844123260b54317812b007a5ef4973403d806e466c013800d00260b5403d919d1fba11048c994ab06861c2438596792e5601fc97780372336009c8999199002641940068fdd041a1d7c38b807b0cc6021c8ce82bb0eba010c33e847b042e06540ee9771186600f444785e72ef501fe01b919b004e01ecbb5824b1455003603d80372336009c00680950d7a027a006d19300f600dc8cd80a100264194331824b233a10e48cb886f0cba05b403f82d7267a003491390c28143004c49b854c80ff00dc8cd80272266004c832919d057601ec331808700fe1a8435e8f3308b20254327919307960a2c92a979480ff01ec01b919b233a198c009906500fe0b2c88a809f2326003408c90c329c200e42a687131dd5027e013867d08f60254384870b108a4bac24b9096812b5dacbde8b1880ff01ec01b919b004e346c12595d100f600dc8cd80270cfa5dac331801320ca092c08f809500fe302c690854d0cba05b204ac2a517be1c24422407f806e466c0139133002641948ce82bb00f6346cbb5824b12ae0d4c605933d0e1656cc32e8931232d01ee01b919b004e375c015400da33215ec01b919b004e44cc00990650576021c2208fdd05964454006824505b21e3c40383170632163c21c820503f900f60099199010e497201bc07b1dd600f401b801320ca01fc7ac8bed248a1d7494b82ab029501fe49b803c80f700f401b85a100264194130856b1c3200e403f8f59018244cc90e875d0eca491439682530016025404f80a1038a35dc54380fb024201ea060c07f1eb200f4059c2cf181501fe0099065006e09845f692450eba57848cc403da33200f4775801320ca0984af080370b421d74922824e807b01e400990651fba010c01b85a104c215ac89982b9045e1d749228bed04a63d6404a808b0092004c8328fdd008644cc15c822f0eba1df48ce81151cde464c88a812b0b3a00c201bc01320ca098419580371eb201fc060803d022a464ca5582d7002641948ce8fdd0fda1d8c3c9875d246644cc15d8dd706322b7c0ca80b3232a042c4ac839b0af904568ce84411fb9030603f80371eb234247ee919d00fe0cac220919305864aba059c713032901fe0099065222a00f47ee804304c215ac159822f0eba1df401b8f590656467430f84531452465c16b81cb00fe44cc1a886a1295a333203fc30105aa0d2a01ec037126e3d6201bd19d0656004c8328261006e3f7401e911500fe0b1ca1c82d705c6430c03c8eeb054e1d74919953b233101fe01e9115006e3f740099065007e09842b59133057608bc3b09291102a3a248cb403d8026419415a8832806f004c83282bf1065004e08a8013222a02cc07d807f2266467401b90c305b228a43c2877f0e5a1dac9ec8eeb06ae15f201bc07f2266004c88a82af006e3d6401e812f032606544f080b3006e064cbb08eeb233a004c07d807f2332375c2b0802b066e3cbc9139180802702cc01b807f239a0b24bb0919900263f7406081171a7e09d47998ada822f0b248cc8037016647340098fdd01823bac91e976101f63d6403f9133218601749ec872907da4a3ca4e836b23260cc408b821b21d1004e0298012822b20247ee40c1859201fc8998a73233902ce060827e806f030413f8231020a04340858eeb233201fc899919d17a63f742209193124a375c01b8561032a4b8c8c082bd00a2087c1649115022a11340db9195218601cc13b807101663452122c61f001a545a03fc2cd246e005c1188f59233a48ec7ee96451dd6009c8cd80c100fe09fc07690e92ec22b6c4b88273067103060498f59056e009c8cd824504c603048744245856e) (ReplayFast.packedGroup 6 0x43da081c06b22be381c035837d005502d6035800d0312020c02080e706e61eac38b80b523ee457c52a90d0816b02c403580f1257a00340c480830082039c1b987ab0e2e1ea4922837d23965714081930f07ba02d487b8a55214d02d695e804d016a0e0c41d4103a2c20b4c22a80da81cf01ac058800d06fa020c07381031e7a4572081d23b1ffa11548fa40e780d647cc00693a70f52491491995c521e609bc867806b06fa00ac76c91c301ce0e94b228dd881cf09bc035837d0736474407840b1823601ac5eb80f5010602c405e8102816303d49b0812900d603d40418f770b7209bc015866d0162039c2ff839b2bb200342a68cee825301ac5eb80f5023638d47bb826f01e1046e2f9806b2d022f5c07a83010056040c2dc811b0cce380208dc06b00560c044d686371c01040e0158afd091258ba07ac06b06f9039e035837d17ae039c5a48301166251acb0b40e780d62bcc7bb826f177e03c205ecebf22bd02c68f58265210502860358bd6812302c44e340839eb2020c78884551ef1020e4048f211ef200340978091230e020a048c44f1ee5020e99e8f1080db01ac2b9957080d701ac03681d880d7071c03580830bae2d3c5478b3104fa577c3d1874f15e6262405e89e8810701ac9f5808b0b9e17541018091122901ae036944f01ea01ac13e80df17d6028430a80e70a0254241a8870d0e8e065c94a83790a4a1184778808304e20a7a073c0f50e1a009c035827d01be2fac0509553003e49dc078806d1dfe009c151824d06a653bc0ea8d03049102860739573014201b46b381031eca53b47b641038d8213f2073c06d0be208b473d406b81ea50240e480f501ce5024044886f004e03d4050827d09e653bca84870d26e608440818129084a26ac778846100d5040e75a83e7184103d603680a1289e10c2073c02703990286050806d289d02860508027037a0284036839c81430224013802508f601b41d0827d04be2d0c2eb80a116ba4fac5a940a1968a039c5a793d7166101b60368153004e028415580f503720e6c0788da51a2a040c08d800d0c2a185c6aa85730ced046e03680f5037205cca778153004e0e6c07880731c1609f40818c63054213346d2847b0c2a185c48a868312324c0c670410382e603d40dc802702a601b4a77839b01e201cc705827d1e3e05cc07a81b9004e054c03694ef073603c40398e0b1a2a040a07ac02700da5efc0ee80f08143054c0368027011203c499b846702e6489c6d28217122901b60a9808900da17c40a980270c2e086c2c3938d244e58cc232891501ea4e342c380270c2e489c08d85732502253c0a98465122a23740b985ad0636080413e94090141086e01380f080db05cc0369250842f39a41a641e985aa04f41a841738116009c2e987050b9a05cc2f881dd01e201cc9f48e3883bb02240a9417382a6009c0b981cd811203c20b9c1530ba636949f4891482a7054c13e802702e601b473e4173804e09f473e8153037253bc0b98027004a01a4928839915ee0964013867d1b3210220b9c6170c2a009c012806902a609f42c392ef1cfa01b46e39251231605cc063846b1b7a1292036c1b900d905ce2c38027004a4bbc0348dc724a2462c063846b2d2e0b2c48a85ab0269054e38286b70aae1b042a286150c4e054a048c6e10dae1b7c0dc85d702e64dec1a8929504fa02420b9c0270372060413e81728373185c30a85d70baa07640e681b904de161c91389110a3506e60e686170c2a076401381b9129e244c2c180f104fa367c25241b983b2009c078839b0b9e175413e808b0c2e18540dc83871c36156c3158de106dd06e60ec802701e20e6c12c85cf0baa022c0e681b90466077400088a5042d077613e802703b203c41cd8de0839b076430b86150baa09f401381cd01e20e6c6b981dd129e378416a41dd84fa17542e786150c2e073401380f103b20e6c0ee8d731226155c6f081e8842f385c01594d907c107a616a83350fc507760ec839b0116009c6d782f915ee378496c41cd83b2185c30a85cf0bae175404580270b0e01cc14092270ab609d41688911018e493c0ef81eb03ca0f441ea83b9039a0d420e8cc7918520c2453541c784fa009c73e41bd84fa39f20dcc0271ab506de568882283632ab418489d6835f115421e8ff6835b06b40138a1917ae17ccb4091cb00f209bc13a83a10b0e5864a429147032906b60138bd70be611220cacdcd290a13ea0c5caf7085249e20c4c5690e4905be03c979282db2884250822a82d3170400e412ba74e20b475441218cd200aa08fd7670c19046657e85c116f5045e45f8bb4822b262c09285c1131d04261a2833881f3158419b40c181da2b6a04fc30f01b50256360852a80ff4814219826518f900a6adb8029041e5ee4076809480530714adb827f00fe00a404f81ae8143126c25184712f79027e13a80f080ff09fc167807e813b009c1be407f804e00b2014c02908ce126cadb976104fe119c07893372b6e5d8413f8029048e01fa04ac08b037206b4027811d03d207dc018939b1162119c05580991aca032203fc467093900a6adb808b005236b403f80ed119209d413f832901e101fe108809503d2022c08e809d038e4e6c03f409d842200a40e480c08053084404a81e9013a3b4cadb84ed03a2032473b80f9116214fcbc9827f27d600a204ec0950116))) (q (ReplayFast.packedGroup 6 0x64033800d063e0aac16694d91d89019e001810f021601e40418af31f560104abc8d73064a2f8c0334041810602f404290f480330064080811b00f20aac0018af3021609f402085bb17ba0f8c9db84cd08f90106052800316621bfc4f48205145e1e743bb8af3001a536413e810b01060104bbd811f04d217942f4824b1456503c0c9831517fd046e0018b4282030064021800c816f124c57c40438556536476282d305050066080811b16122bcc4a18edf004e010c05b80190241046e08d841f1dbe0ca476597171829046e00d8ef701da02dc08d8121003223f4a31412184de06ac76f804318162a94758411b84de022c0528b0b064248e426093b728c635fc76040b79dee3b5c05b82630462020a080c00300f24af40a58bfb161103de68e953a816f445c77b40a584fa0072049c0fb1c3d019e612915e809b034c297404990e2035c06780d52472231c0fb82f702021b645e891aa800301240268067207a028413e8049045601345df835f00ce01acb5888030be6367c72980b72d025644000406780d6227a024cbbf0736513c016847b009a028413e80f5014a024c3508049287e25dc50d8173080e0c4450b4049809203dc0f581e500ce013495e806b04fa20bc2bf81b7171d03de024827d00ce013495e806b1b3e20bc05886db016e06dc138945c816f14645c74049814209f41508067014a024c9cb879f0e8603d402692bd00d6472c016847b00ee24ec4f5843702f2053402489a904de0bf2024cb8f0092123a049c0a501ea028413e82a1009a00b423d80930a2224ec37d95230f461fdc0738ce119965b944dd4093814a03d4026802d014209f407b85dd0126028407a80f700ce013495e806b04fa17cc6cf8e530002564428c80b68127024c60740f780d6472ca908128814b03d403591cb2a4200b4050827d18c603dc09480a481ef0284016827d18c603d423d804d00ee1a8408d936301ee39e409081be81ef1a84050807704fa11ec07a811b26c600b407b8c6305420134090813f080e2fc40978c12827f268c4d3812f8c72116a052cc79136a101c64440939812101c4d2406780d625cc033806b2396548405080a5012604a640884f5038e1272049c0a1005a09f4052804d17520a84033847b012604865df806b23960e6c050855d011e01242d983e2814b2efc1cd944e80cf2efc016839b0142513c173404d809a054c050813f177e11ec1a480a104fa0a84016804d02a6019c24e8af72c161b44049c483109e17bca91879f0f4620c43fb86370f9a18b45c9404d809a019c0908af702a620ea026c12900ce048457b8bbf014209f4045806b00ee08ac1cd802d2a42472c097804d012635cc2a085431b3e20bc05885f30da20294a2886ed1a0e208c77f842b18c627ac2648209099a1e7cade8743086e308a097cbbf025208ac016839b02a6028413e8077037a04bc0ec944f039907660258bbf00d609f4047825b10820f8a0e6c51118c632a44f541bd8242019c57b81bc838f022c03583d907c602ac024859d08420f3a0dfc2a101ee046c22d8c16837b0b541a194ab198d04a613e808b024211ec035882f037a012c094930a837b09f4045812108f620bc0338af702a620ec03581bd011e04a62f18069025106f623d8049009a172c75741af940a35aa090c06b02a6028424e8a6f239608ac5df827d035e0e741ab8121037301ac59483dd06864b6a0d7c423045505ce5348a8512fe4a8c53e415380d625ca033c06702a504fe9b0813e80cf064c13e806726161c4c1fc8bbf105e09d41378277014201ac2ff839b005a25cc2018173171e0b9c1f183dd10464ffc72c4173a6c227044d88cf51709054e13e8713032609d41378067261601ac0a982d5035e20ec1778172835f054c389819304de02840358e85045505ce206936082a7019c38482888253472c23b411b9366321c08d8c76820701ac8e540a983be10c401640a780d64b1a01fc1af1c2900d601f80351d8900b605380a9005a02cc8fa800d08aa3ff2054c0a90206029c03585b9025202a408180a700d6472c4d0915d04e65164078827d0243012409041298152040c053806b04de2682073c705016309f4035886c814f029c054c06b0be65a045eb8af115fa1acc58140a7801a040c05880e7015209c4137815328ba029c0358bd706fa040c0588129011617fcaed91bf0f623ea43b3820d216a460c06c844b27a9039e0a980e702520984053806b06fa040c05885ff060e576c8df87b1214e1d9c13a820d28ba46ec39e4153825201ac2f996812bb61ec43b38353055654ba053c06b0be65a0408180b12a420714027827d25fe029c5674129805a040c0948f9900d609f46bb86eb01563b241ec4129801a040c22a908a824340f441d882f0705046e0df922c81cf040c03580e72111040e049802c81cf0034073804700d617fc8fb8e07110d039e113806b22be046c08180e6823700b4023806b0bfe47ac08d90d10d7e0aac2258c0b1ffd046e016871300d600b42ff8ef7074a046c8e28cf101663ffa08dc06f11b9040e03590892a42022c23d8103244e47dc1be8bd70aa600ac31b89ac820701ac86885ff237d039e03591c52112011c2ff8cf4807b159401e40b59a72409a016c06b016202d4166802c816b039c035800d0312020c020837d06e61ea492280b504de040cae290df0242) (q (ReplayFast.packedGroup 6 0x14fc0094035801209f4051401380065ee410797bb063e1954013938b00120d4c1a5870308f24a0c3498e111b9a0d042fe8e45072a10c41ee8d2f095100361619462801300d4001801300120034059808c801b004c01f8035001a0164813400d807e000c0098ec5001a198c004802701f6421c01e833720ea489c18e804080b300fc0018ec501f6017402c403580065ee410780030026020c01a938b007e3b1400686630012009c07d9087007a0cdc83a805b204e09bc91392b5063a1e4202dc03f0006004c762805d010600d407d805980fa1ca49198771210d004e00680090602000c55282cd2ec248dc00a97b9063e03b4bdd820f0caa2b6c1a592830d26042423d85fd1c8a3922006c013014a00ac37b8009004e00fc844800d0602000c03b89e70b8203b45998b4124f64edcb958a8d167658843f8874b09ba2a7c09b9654801b0024180800d0a26242cb0b4013a3a20022006c00923a2003401f8009004e02948448077016e27ca006c205007e00240138301014a47440158327065201dc281908905ae0aac2e085bd0f46003446c88d524860b0c8458f99208e202c0098a290b861842006c0032f760024013803f23a24224762832706aa03ec00697250a62016402d902703c20ba402fc17d195900fe01f82ab29b20032023c13703410106082822100120c7c026832904ee0d4c1e3834a807f00fc605822700120414086804117aa0c7c112891d009a0d2a020c009008200fc05c8301014a2784585832101ae4edc5448299161d010601f8009004e010449b8ffe80830024013800d08aa47da01fc0030106089c0048027007e08f47bb826f016a01742dc856504ca00d407d809301ee5f3415582d70e5e0c8c40780ac807f597c006403b809e047417981428013010401d803f00060184006800900360e8413780191eee597a00cc0ed04ee0434027858900e2256a004c0410006009423d800900324e3479e8d35212d006600c800d007615c400480fb2bfa536402f82bb238d010600c8041219e003401d80fb23090106006803b0ae2011c01f8003004a03ec0208337076e432c014800d007600fc8c381448083003401d809500120c4ca6c403b80c202540068009000603ec762803b210e010405e90268083000c012803f008200a4913858700f652842a8854311b65d842e3407b80c2297c006404180c2421c043800d00063b1401d802501f60e8483a83372a6e0dfa01fc009007e05dc020403f8082000c0128061012a00249db81070216124401f8ddf26c220ec03d80cf21d60e0a01fc10b001202540308041020e03b40018025001a1c0c24b8901007e26ac4af82d503ca147a085c0410006009483f93b71bdd041e9db808b0006009400d85d10bb2080c0838bef1bbd041e0458d568083000c00680610b16025400480a5008216ec00d8b31040a0c5408f977b0bd2503a020c095001209f4020841901da0184004800324f6041c9ad8d03083d041e00180ed24f6002404a804100c2029413e807b0b82033c06a85851c7a2d04304830f0b4a153c58a4061812a002413e80611012041c03081770011041e2ef8419008102f607b830d076d018605e8061012a0034004800301f6062400c8167105a1ea49228809008257f4b1b800b1f5209bc7d982750b4249ec42f8254817b018410f800d000609f400d85732cf221142ed85ad0d024f4c11a9395002a00cc1ca8283012a003400480fb02ce0a4c7fe8feb0ada0f12030c21f001215dc1648061017a006c6008faa80c3000c36c870300c220ea05ec809120200242bb8229000600949db800d1c2600fc64283a0812b000c012847b017a27e404a93b713d502f605e89c713be02942e089e703fe13840fe410180065ee205ec003041e0224bdc40b78b8227ac9db89f8812b279cbb889f280f70104001808300f60994b61408981ae27aa020c003038100e6001923905ed00260018edf01f6002400d808920a600e439e826f216a461400640398112414c004801b22be45742af80031dbe03ec216803880132bcc04a80031dbe03ec04490530082003400485712c6e57f485a805f11ba450a04ac08915e61cf48af826f216a02942df80031dbe03ecb1b800c8113003440493ec807342d403b866300063b7c07d9053007255542b28b23275e1d7429a924504de094486f4077a6c22bc413e8af315fe00ac71a89df040a140c3cf89df00060e9414280b680d3000cbdd40639e7a17147d540439806181c71b400380f2046c001804302160f8c266806308f9010e02180890cf9018e08d80430a2e084c319800300c601a4b23894301b501a608380430426541c319800300c6022465c81e302164edc95c85170dde1c2cbb5807700d219544ab918d067600541cb406999f601a40cc407783c6042c6b983570a820ecc31d406986660b52021c0770086006202ac27d00a9019e6e68d1680ab17242ef40438086019c085811b00aa14a404483e280ab000c0338f3d03c6042c27881ed01b6015403480852af202242e591d480d318ec1a785411ae62e3a021c0031686010c08583e500ce144c00180fb07c6103c278815b0f9e1eac79e800301b606bc02a8eaf06ae513a021c06701120254021406780063cf42bc800328d5010ea278069011e012c2fe827d0112177c444813480330064033800d017a3b7c0218302817b) (ReplayFast.packedGroup 6 0x41410f80510a5e000c1a582c1195a48e449d8414807b000c02b80030222083c9829761000a09f401e834b1e66010417b82fd06621b945154041806a09bc0208039073d00f6001976105923cbc9408580807300f48764005800601ec0029761271601d416480590222083c1a880391cd2165a01cc003000a016408881f9260a00e403d827d044e0174266802526b638f493f847b10d614743f8877700c2312c125816904d10186004827d28d901760028039006a0f8c81140598006001402bc1e72f71001610f8051020a01b403a821f00a204140868bd3000a0cac1a881cb0366033403b8051020a087c297803900060162002c10500a200e4113821f000a035c1a1852f1892035c61d80b904fa02241848b8b040a0c2437a936f0b823042002c0b9007201ec13e822706a2015c0f5805d000a018403181d51fb601f43418d1b098628b437885c104da1de442187a10d5e577c26c8a4080c702e401c822706da09cc0388063138d01c6004807d10764ae4450893e80c7092c05c82670ef21e84aef89e680c309f452489cb15062774518937706161e7454287771a365b6c133400580ae017401c80051c7901760f58051007201ec001821f2472229c46b8fdb0dbe1b8468d82f91c6601c402e83a100c5001602b82ab17a602e401c807b006a020c0ea824b06da09cc450800509864ae40304005800603ec1138085011a34dc20d8435010e0014089813102c2406c75d80f91fdd0236004827d0b8223c433e92b908f6045426f93031741021e20d8435026e021a042c27d15fe28b4133867d25721dec23d81250fee2e5a041c03904fa021404181850306320c1848c2e810702140e780b9044e1bc40418137150e02345464083810a015c0f5835105562f4c01c807b006a0a4c041817f03061ed404385c117460c245c84087a0363f042b0828d0efe1c5c19785928107020c543408580ae07ac1a88bd3021a02e401c807b006a089c043829301222a1c0c280838986170468d901b1f820d0413788471f59015e1a88bd3021a014405c803900f600d400180fb044e087c656817d032e463c02b8083010a021c1498e3d01222a1c0c285c120363aec2b095fd1fcd024613e81fb03421d343a587790f3a577c0488b8d18321704136409183f606843a687790e921f943a8874b001209f41ac814f078602445168c832ed64e241d383eb102631d2048c6f1012209b467c8ba281231bc41ac82790c0e0b6c7df4087810e04dc10c8ac0810f089c04381371519021e0b5816506120c5437a8087150e0614046c5c126dd021e37a8a2f0f461d3c67481a7088a133406e86331861021612182f6810709f40418a45150627646748a76810701f4004827d010629244ee86ff2a4e4ddc0ff84cd14f21e7c9b786330a5a14a4418860708861b6423d80cb05f628c2041c6f10b8209b43bc88430f42020c4e694731481020e2e086f1145e4ddcb9589d5287a1334319809080fb2a1c50389ff19d2283a01cc03900f70b3403ac00304625d840604039800600e4bb0938b2f720094107821306a201d41378fdb1a3639a4913871a80eb00d4577803f0017002c00480031e8e3b748588413227501b616483ab06a62b6c2a1852f2be500e69508543101204140288003043e04340368039074201d406681cb036601de4158a1880eb000c08680db004a01dc1a88003031e463c0ae8b04807300d407d800300da43f495085410a7e08c4164802508f602e4004827d043e267406b803906a201d4b198cad1ef6065c5158acb26965dac30385c1056101d6001806d021a4a842a1880901b600940828051043e01d403bcef12f5901b608692a10a7e0144001821f00e20e8403680cd03660d72038c27700e601c48c78cac80db09bc0ea835104ee4a842a18809006a041405c827d159601b421784fb038501b608680db0006009403686d70a463a3c3ea406d8006043401281272f5900fe01f913c806b00d403b933f00d901de03b827d0ae600d4ac0808500063cc49c58fda80ef09f42b980352d9e176c2d688130bbe006cabb85bb0012000c95288e7099a13c465396f502722d7c1a197751be64f149e18c42806b55dc00186c1046e009c3608d170d7a55dc2b9801b043e00d403b80af1c2612fc1154077804e1b0468b86bd0d6e15cc00d821f059219bc5f783b3102611bc2ab85ad02ae33cc0718fdf206e05b201ac0270d82345c35e86b70036002413e84312eea174401a866f1802386c29b85a302d900d6004827d2dea00d404f8b5e80c300240c28061080a074455c89c313a501860d88aba80bb002413e818714b5016e232887e80b30e847d5404180065eec012903d0592381201ec03d0006089c005826f004a5ee4404847b2f7607e410780db0082115466a40418b76006c5478b3116921c04ade819f26dd002e01e8003271603ec020805b1ac258dc85e8f2d0ac655dc06d8573010a002413e80fb075a051cafe87b1214a002c39c841d03e6066c02c90ba80b700f4abb80db0ae60214001938b04fa03ec7728ea91daa158c04d841d0336067c77180598d8203ca020c0090006281401f812b0f561c5c0208ee51d9e181c4de40418006281401f812b0f561c5c00480fb2e4a58dc907800b217a3cb420e860715a61be42ca403f800603ec7739637217d00f61668013a3a248dc1198015002e)))) (q (q (ReplayFast.packedGroup 6 0x11a4125826f001a001c13e8d33064e0c7c36383451485004e00880090862000c43c801104fa002400397750dfe0c04b7a82052e721e8c3ce81170f42207c65085eb0c16329c497892b10521d3c3cf878d0e86000c9fe9311026e5b740098603034a50d40ed946b017202fc05d81d702fe311431f86410c6a1b34342976102e21c745af888305c23072008c0070602000c00886cb0036316c37f8ac914a64e2c09b80372e1a5b2c26b8035195d00de00d800300221b2c5648a53026e001cb95830118b65ce43cf8743007232ac0138653176a00ec0a28005069611a41378331006d00d62668035192d006e37e800300221b2c003801b24a20e9c01d8327151e2d0c598937726fa1e8c5a387f70f32134c255888b082e00f201dc00700060044365827d063a06d41a28aed2e562d0c5989311169e4df49e18b468037004400186cb000e0d4c1a586930bfa0ce2008c8c1000e0c0400480470036035c06980cd00221f6c23d8ea7008643ea00dc0470dfa006c6298ab50076134c0268c588077246c0038a39156a5cac05c83010a3a04dc0ba401b808e001c18080090076001c06780d5008e02e407783010092006c1da88a10dc20134ade805525da05f4265810d1055015624589ce809b2284266813a8093001c1808047242a1e8c3fb8b89000e0c0490a87a30e9e02e422b8a5109ba5a7a023c0b9000e0c040018c9714a6316c73582050a062b243d1874f009232bc0c1804680934df464b40438476194c1c696b2803703bcbb4401982b20022003c00700922d5c021804d0036006426683e2803300640038049152e2bf413e801d16764ddc3ce88290dfe000c02189f303f65d84012847b10962c3c02c811916f614849e18b2b16de4df49df93b31106015202cc27d003a2cec37f89f310962c3c09b87bf163e390c015404d800e2d24024c003003209f4012847b000e00240248b432eda2cc4981937d1329012600380430006009400c801b009209f400e8009080a11ec0268de5265a2cd2026c6fd08f61b4402c804d1521016692883a7289e0dd4103937d07c61334981851d047e2a3459c87f30fde05443ef87e508ba1b343eb404980060064012847b000e271c4f5805113ce4df49679302808701244f4800700922d2413e801d0032012454780b90085015e4f989c713de278c37e8bab2629010e001802508f61bf426e804280a309f400e800913da10144f940498092033c06a801904fa0074001802508f6001c0048051020a043402b8de5213e04dc8d680da80af022c003800904fa51b402a89611ff2169202ac27d003a00240158ccf080a46444f640518006006407783a10702012408691ad24a24df41e98f28809b4cb459940498172001c00c827d003a000c012847b152227ac5ab86fd24c2010e999969e8033000c107804324f6044400c8b4301a603342c883a08087002413e800701de1c5401fc00310f10066107827d003a000c93d81111686006c4628019000a1c9c811803e807700441bd4007800a001a00cc1050099001e10980032f72010c0038003004a11ec0248019207a00ec279853a807709f44ce806480330aac0248055000e010c01d821304ee006416a80511a2e0d141788dcc80a309dc13782ab04fa04148d5891f244e20ec0284019800e0154021827d007600647648d171e7a01464ce80508093041410980d7019e01248d680568093035c9db8352800f0414024821301d2388c02b80d7276e010c003405781aa4edc01d822104260b54091803123562982028c00301f645ec773905d20764532024c003004a00ec1378493020a0884109804912be374421484e51d2a152c1d08d6500e602ac10581e906a50126021930f00b2030a021c70b007609d41098d3504ee37743198003260a3cc45e18ecb001209f400e80431f5639944a1403b80065eec028801b00ae012410981050e4e018402e810528ee00ea030caf71ba210a42a885430ab228ca02ec00301f6050475a8fa7087e5e82028c00300920144bb08af7004a127c93c822511862d0a02bc04900ae000c028976103e22bdc02e849f031a062c02c405195ee0fb417e849f1139012600197bb009220ec028405d842614a45e185a680b33b24663405180a2015e00d827d0e4e007401fc01b0012000c07d803f0c0e3b9485e96372275014602480511e62015468b80d703a501460248003004a127c81b81050426022c5a18e2301b609f400e8009000627a40218925047204dc9cd8a8e8093084c00197b900924ae410986331e6209f400e8d351d960024764810512be3eac02140499d962d0a020c06b2a4100f623d8dc08073120498f4035876a3634450401389c25a7a005c47b04fa002475695ff05522bca002c00b021a2a940098005000609f411892a1004a08a41a283490a7e15049608a2b244e08741d084e51bde128a005c013006a0024001800b04de34fc9138c4b059a0e84bdd8fab00720a5a005c01309a200f40018013006a03ec181800b21f900f6080820f0026001401a827d05a608a41a28a2b25b60f740ce902313d604dc06d4013807a0b345528012807b0014001821f007a0144082810d0a5e3ccc0208231004a0b24114928100921cc407040498006256c05582f500ce0fd2020c03d006a041410f80510a5e0434002800304fa0104114804912790106002803d1e66) (q (ReplayFast.packedGroup 6 0xd4c0e483f11276301c89f8f5722fe3ba407e8e3a806f01acbd59242804f01e4000400b8eb2002c0138009006e027419483270686472c01c945d05d2057c01592db241a02a201cc1f104ea397201bc0090016072ca044003800612e201ac08b027900c600183048057000c04c4023800639f200ec00311e9006e0018ad88033000c78f40138006565a008c0031425003e045918e801b022c453400b8006037a004c00304fd001e0018214800b022c0184003801a00141078003000e034c0e280cd039606cc082808b00ee0e82003c005041e0402002c00f000a498c0078009000a2d0c13e8715000e0c045ab8b332b7a11ec154942c800b001413e801d0172003c0038301001200440288de5026e59341c287a30e9e06a4266800f00220144004827d003a37940058137000a388c7568007154a033c01390d500261c0c65b89012f660eba009c00500160024007827d003a00440288de50116033c06a80b9000e0c040158329064e460c37c83451cba32b492b824303225eca008c005002249441e98005021a236c00680ef0da23ca2008c0ef0bfa306a005c00f2e560014005827d003a02e4003830100122dec54e8b4110d610140828457242a00345b28b750f465da43fb838115ae2db428e400b801e1a8456b86a1001a00440058018802309f400e8009000e0c0400780050172004c125972b0036101400686070b820044adf400b84fa007400480070602003c00280b90026092cb95801b080a1bc40058a8d166a33e4120400b800a02e4007800706024854ade879d04d6002a00dc6a116762bf408c936d1071004e00686a1000a02e4007800706025cac0098b3b152e20e43d1874f1bf6069c595817d03062dbc34e8e9c803309f400780070602002438a8e470752125c154401380065c5c13e801d0012101437886a1000a02e4007800706023954ade8a8d166a51bc1204011801e5cac13e801d000e0c0423d800b0b6214341548b34800b00140019761001e001c180827d00320b0c0118f2f00220dd4009801b001a125c00e8ad7277e08fc02b95bd090a2a32009c00308f6004a011c019004609bc00382cd000a003c0138301228e372c54a84fb01fd008e006800700060064161800f01d60e9200cc00506a5004e1d2800c800b001c002826f00260d2c00c853d25b6494401184cd001e0c04004827d14de00746f2802b00b21be402840198026001496d9251001e006400980050006001c31e92db24a2008c6e686b91ae20e8c1ba8653099a003c180800904fa00746f2850b00b20144242823e8047003c0038027001209f41ef8714800b001c009834b059e03b431e8005001e009c004827d04f6008c19382eb1b9a00dc01a800d055200e457f96b1150e00ec30392071bce403a01dd0111f0a067c904403980064e2cbb08007004e29bc27b4037800e0014167800f0946003c5c38035800e009c206800f001209f47564023800e03b4009863d04f60d2c1678005001e009c004827d0e060c740da9227001a0f2401186731ae237343488a37018a3ab2011c0030745004e001938b000e1a4cbdc864d021209cc2fd85f7052a156c0028007004e15d2007c003001e5eea008c00307420032007c00d1d9600449db80030426008c0038aa50e0e009c2ba83a10026003c13b93e90a1d004e001871f0742124c27293b70e3e1c1c13e8ed31a0a28ac14e891700b613ba008c2130202003400882130c6614a401a800706a60b0c1938037143254cc1a8935f0dda11ec0968427032e32b40a6800706022a444f58013026e0efa008c007060209f4266800d1d960044161832700d202e41a88037152201140f780390926057c9368cad082e05f40cb88732a4e23cc6378cf918cd00e613e804513d63b2c003830114ba508c00940378116041400180d5247232b48c78dbf11c5006e16e800d801a0292009c007060231b40f789eb1b2653a463240118652001a006c00d1686006c0098011169d00d670480068037001c00188fb09e2035c93d92430265004e5a1800d006a006c2718037002600e400380271472138409b8e09202d00e60068007006a00dc0098b4300364ae418097892e721e74414800706025b742738a56806f00345a1801b257200d40038301156a2a1c56697890b8218dc3dd86cd2a49006e01a801b156a2b1c54397890d0e1354a014035801a084c23d950716a9006e00380110de200341808013006a07ec00d8d352dba316462f86870306323a01aca3914a25e2444b401b83f61384b6e80e518ae020462c40138022001c18085c1012e5b745ce4011801a4edc6298011001a084c27293b7000e05bc428871f0e0e03bc68b8ced0a0a155cb19942702fa13cc0aa850f0452591c05c8d6706025e24b9c87a30e9e068c5484011801a13949db871f08f6001c180800904fa0cb44f58c53192a1bfcb7d400d800e0c04004827d00225bd4bba82050dfe5ce43d187f7001a10140048431007e2b1400989092629004e004843104fa226c0098ca7007e5dd4b7a801b2816327a00dcac5000e0c0427486c7028a29344c6401384fa00240bd96f4801b00240088297000e00240088431002600fc13e93fd06025dd4b7a82052e721e8c3a7879f0e86226c09b80391956003405c80d5019e06842f1805e801b002413e96f5086200fc9fe8137000e226c01380051c12) (ReplayFast.packedGroup 4 0xc4a93800280170054009800502060e9418080e70652002c29e8e5d0be6028414e800d01b238ba00ac32700250016009800b0142010401680150026001400783a11a2a24dc0d640158052006a002c013002a0014073835306a200dc80180f509390016009810301b20344002803701ea36ca00ac0130206005400f803701ea003472e403781ea0c9a009c0f5014203c413a8013006e16040af945c802f00b40078011002d00de0508025007a128a009c0e7002600dc050803b007b0e8491380f080770d441a9800f2d2e0a3c0638890806f0284078826f005a039c00d8c4b289e0d4c1a89697019100460088ccf080e468201ac3a11b1e0e2400240238946008a019c06b268d00860109458805f00846dd4029801e0522010c06b0011005e007800101e20e941d08d4d1a2a09d401494850375003e010801700d617c4b40800f2f560e941ce800106ae00bc115803326c200040358c27165100ce71995e2805f01ac72597ab002e00bc5374021802e01e41d2401780d6392cbd586d10939003e2f88021002e023c00b85f10042029c382800f006e1b5c01283a101e209bc0148bb8802f00dc053806b2f5617c401080530096013c00b87050e1a1b642f883e500d600cc01a932109fe2e642f68d9902c62ec2019c04b009e00cc016806b0bfe))) (q (ReplayFast.packedGroup 3 0x4be40068041000213ac1ee93eb001e56648e88327001603ac1488034801b000403c80050026040c035800307c613ac9f5800f074a0e8499b827708ce09d40ca4001800a004c9f5800f000203c4012800d0742005c99b401380320014035800307ba0f8c00a80a10026128ca3582cd15e62ca40dc92db068a00bc03f4015802a006600980a10045005619480138e120284053801b00590036007967680170ca4384942b06510016002800f1685001601680a10031000e001800500020b12002c079000703d4009800b002a00141d2826f05d20104081802d01ce02e401c945d228e02c40508e9d085e1bb4037817d03be) (q (ReplayFast.packedGroup 2 0xf8c1ee8001001e00840c084fb000e01e425d82870741002e002806b0006004c1f184cd000200b40078011276607d400e4001800a01ac001801307c613ac1ee800f00021c240108033003e078c7224001800a004c006806b00060f7400783e309d616dc000948d00550006002806b0006004c1f18027074a) (ReplayFast.packedGroup 0 0x480e701420004485800a8003001403580030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39311 : (runProg 6 (evenMask 217) (s39311,get4 s39311 0) p39311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h38 h42 h76 h84 h86 h87 h88 h94 h96 h98 h104 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s39311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3771,(R (R Z7157 u104 104) u122 122),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R (R (R Z4942 u36 36) u76 76) u86 86),(R Z7839 u122 122),(R u15 Z762 15)⟩,⟨(R Z2027 u104 104),(R Z5553 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2862,(R Z6448 u122 122),Z2862,Z2862⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4084 u36 36) u76 76),(R Z7272 u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨Z1235,(R Z5054 u76 76),Z1235,Z1235⟩,⟨(R u42 Z2246 42),(R Z5743 u96 96),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6667,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z377 u24 24),Z4452,(R Z7486 u116 116),(R Z377 u24 24)⟩,⟨Z1394,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1394,Z1394⟩,⟨Z2401,Z5856,Z2401,Z2401⟩,⟨(R u63 Z3274 63),(R Z6880 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4751 u20 20) u84 84),(R (R Z7734 u98 98) u104 104),(R u15 Z621 15)⟩,⟨Z1796,(R (R Z5312 u20 20) u84 84),Z1796,Z1796⟩,⟨(R u113 Z2633 113),(R Z6132 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3557,Z7027,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,Z7176,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4980 u76 76) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2122,(R Z5617 u38 38),Z2122,Z2122⟩,⟨(R u49 Z2927 49),(R Z6548 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4152 u36 36),(R (R Z7291 u116 116) u122 122),(R u1 Z211 1)⟩,⟨Z1282,(R (R Z5078 u36 36) u86 86),Z1282,Z1282⟩,⟨(R Z2293 u76 76),(R Z5764 u36 36),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3177,(R Z6712 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R Z4558 u36 36),(R (R Z7615 u104 104) u116 116),(R u65 Z441 65)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5244 u20 20) u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2479,Z5972,Z2479,Z2479⟩,⟨Z3327,(R Z6910 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z692 u30 30),(R Z4798 u86 86),(R Z7755 u98 98),(R Z692 u30 30)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z5365 u86 86) u96 96),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2707 49),Z6164,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3617,Z7051,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7200,(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R (R Z5007 u76 76) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2146 42),(R Z5660 u96 96),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2984 42),Z6584,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z268,(R (R (R Z4214 u20 20) u36 36) u84 84),(R Z7342 u122 122),Z268⟩,⟨(R Z1311 u30 30),(R Z5147 u96 96),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2340,(R Z5788 u36 36),Z2340,Z2340⟩,⟨(R u94 Z3223 94),Z6751,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4608 u38 38),Z7652,(R Z506 u76 76)⟩,⟨(R Z1499 u95 95),(R (R (R Z5267 u20 20) u84 84) u96 96),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2526 113),Z6039,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3433,(R Z6943 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z712,Z4894,(R Z7778 u104 104),Z712⟩,⟨Z1911,(R (R Z5385 u38 38) u86 86),Z1911,Z1911⟩,⟨Z2768,Z6215,Z2768,Z2768⟩,⟨Z3663,Z7105,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R Z7248 u98 98),(R u1 Z104 1)⟩,⟨Z1083,(R (R Z5026 u38 38) u76 76),Z1083,Z1083⟩,⟨Z2218,(R (R Z5716 u36 36) u96 96),Z2218,Z2218⟩,⟨Z3068,(R Z6628 u122 122),Z3068,Z3068⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4246 u20 20) u84 84),Z7429,(R Z298 u86 86)⟩,⟨Z1366,Z5183,Z1366,Z1366⟩,⟨(R u42 Z2367 42),(R Z5813 u38 38),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3254 127),Z6824,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4700,(R (R Z7672 u104 104) u122 122),(R Z562 u76 76)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5288 u20 20) u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2543 49),Z6087,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,(R (R Z7000 u98 98) u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4923 u20 20) u76 76) u84 84),(R Z7819 u104 104),(R u15 Z741 15)⟩,⟨(R Z1975 u98 98),(R Z5413 u86 86),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2804 u86 86),(R Z6312 u98 98),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3722,(R Z7132 u98 98),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3794,Z7161,(R u1 Z7 1)⟩,⟨(R u15 Z766 15),(R (R Z4948 u76 76) u86 86),Z7844,(R u15 Z766 15)⟩,⟨Z2040,Z5565,Z2040,Z2040⟩,⟨Z2876,Z6464,Z2876,Z2876⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4098 u76 76),(R Z7276 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1256,(R (R Z5059 u20 20) u84 84),Z1256,Z1256⟩,⟨(R u42 Z2254 42),(R Z5749 u96 96),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3128 63),Z6675,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z390,(R Z4476 u36 36),Z7570,Z390⟩,⟨Z1400,(R (R (R Z5225 u20 20) u36 36) u84 84),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5860,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),Z6884,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4774 u20 20) u36 36) u84 84),(R (R Z7741 u98 98) u104 104),(R u79 Z646 79)⟩,⟨Z1800,(R Z5339 u86 86),Z1800,Z1800⟩,⟨(R Z2645 u116 116),Z6140,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3563,Z7032,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,Z7183,(R u65 Z29 65)⟩,⟨(R Z885 u20 20),(R Z4986 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2133 u106 106),Z5631,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2953 113),(R Z6556 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4172,Z7305,(R u65 Z226 65)⟩,⟨Z1287,(R Z5087 u86 86),Z1287,Z1287⟩,⟨Z2312,(R Z5774 u36 36),Z2312,Z2312⟩,⟨Z3198,Z6719,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z450 65),(R Z4572 u36 36),(R Z7629 u122 122),(R u65 Z450 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z5248 u20 20) u36 36) u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R Z2502 u104 104),Z6007,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3351,Z6915,Z3351,Z3351⟩⟩,⟨⟨(R Z696 u30 30),(R Z4829 u38 38),(R Z7759 u98 98),(R Z696 u30 30)⟩,⟨Z1885,(R (R Z5371 u86 86) u96 96),Z1885,Z1885⟩,⟨(R u113 Z2727 113),Z6175,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,(R Z7061 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,Z7225,(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R (R Z5011 u76 76) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2150 42),(R Z5679 u38 38),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3025 63),Z6596,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4222 u20 20) u84 84),(R (R Z7361 u98 98) u122 122),(R Z272 u38 38)⟩,⟨(R u94 Z1319 94),(R Z5153 u36 36),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2345,(R Z5794 u38 38),Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z6760,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4628,Z7656,(R Z510 u106 106)⟩,⟨(R u94 Z1545 94),(R (R (R Z5273 u20 20) u36 36) u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2530 113),Z6056,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,Z6973,Z3451,Z3451⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4905 u76 76) u86 86),(R Z7786 u122 122),(R u94 Z716 94)⟩,⟨Z1919,(R (R Z5389 u38 38) u86 86),Z1919,Z1919⟩,⟨(R Z2778 u38 38),Z6228,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3683,Z7110,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R Z7252 u98 98),(R u65 Z118 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5034 u76 76),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2225,(R (R Z5721 u38 38) u96 96),Z2225,Z2225⟩,⟨Z3086,(R Z6639 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4274 u36 36) u86 86),(R (R Z7446 u98 98) u104 104),(R u79 Z328 79)⟩,⟨Z1375,Z5192,Z1375,Z1375⟩,⟨Z2382,Z5823,Z2382,Z2382⟩,⟨(R u127 Z3260 127),(R Z6828 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z580,Z4720,Z7676,Z580⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5300 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6096,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,Z7010,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84),(R (R Z7824 u104 104) u116 116),(R u79 Z746 79)⟩,⟨Z1980,(R Z5417 u86 86),Z1980,Z1980⟩,⟨(R u63 Z2811 63),Z6328,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3739,(R (R Z7136 u98 98) u122 122),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3810,Z7165,(R u1 Z14 1)⟩,⟨(R u79 Z788 79),(R Z4966 u76 76),(R (R Z7850 u116 116) u122 122),(R u79 Z788 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5595,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2884 u24 24),(R Z6535 u98 98),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4108 u76 76),(R Z7282 u122 122),(R (R Z192 u76 76) u84 84)⟩,⟨Z1264,(R (R (R Z5064 u20 20) u38 38) u84 84),Z1264,Z1264⟩,⟨(R Z2267 u36 36),(R (R Z5753 u36 36) u38 38),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3153 127),(R Z6688 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4496,Z7576,(R Z401 u104 104)⟩,⟨Z1407,(R (R Z5232 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5866,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R Z6894 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4780 u20 20) u84 84),(R (R Z7747 u98 98) u122 122),(R u79 Z657 79)⟩,⟨Z1812,(R Z5347 u86 86),Z1812,Z1812⟩,⟨(R (R Z2670 u20 20) u36 36),Z6148,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3582,Z7038,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,Z7190,(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4990 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u42 Z2138 42),Z5645,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2961 u122 122),(R Z6564 u98 98),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4200 u20 20) u84 84),(R Z7333 u98 98),(R u65 Z237 65)⟩,⟨Z1292,Z5125,Z1292,Z1292⟩,⟨Z2321,(R Z5780 u36 36),Z2321,Z2321⟩,⟨(R Z3202 u30 30),Z6735,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z460,(R Z4576 u36 36),(R Z7644 u98 98),Z460⟩,⟨(R u94 Z1478 94),(R (R (R (R Z5258 u20 20) u36 36) u84 84) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2509 49),(R Z6019 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,Z6927,Z3372,Z3372⟩⟩,⟨⟨Z704,(R Z4855 u96 96),(R (R Z7763 u98 98) u116 116),Z704⟩,⟨(R Z1896 u38 38),(R (R Z5376 u36 36) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z6199,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,Z7070,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,Z7230,(R u65 Z67 65)⟩,⟨(R Z1046 u23 23),(R (R Z5016 u36 36) u76 76),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u42 Z2154 42),Z5704,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3049 127),Z6607,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z282,(R (R Z4234 u20 20) u84 84),(R Z7381 u104 104),Z282⟩,⟨Z1328,(R Z5157 u38 38),Z1328,Z1328⟩,⟨Z2351,(R Z5804 u38 38),Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R Z6769 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4648,(R Z7660 u104 104),(R u15 Z519 15)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R (R Z5277 u20 20) u38 38) u84 84),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2534 113),Z6068,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,Z6977,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4912 u38 38) u76 76),(R (R Z7802 u104 104) u122 122),(R u15 Z727 15)⟩,⟨Z1958,(R Z5404 u86 86),Z1958,Z1958⟩,⟨Z2787,(R Z6256 u98 98),Z2787,Z2787⟩,⟨Z3691,Z7114,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R (R Z7256 u98 98) u122 122),(R u65 Z129 65)⟩,⟨(R u88 (R u87 Z1158 87) 88),(R Z5044 u76 76),(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨Z2236,(R Z5726 u96 96),Z2236,Z2236⟩,⟨Z3096,(R (R Z6651 u104 104) u122 122),Z3096,Z3096⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4300 u86 86),(R Z7470 u104 104),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1382,(R (R (R (R Z5197 u20 20) u84 84) u86 86) u96 96),Z1382,Z1382⟩,⟨Z2389,Z5828,Z2389,Z2389⟩,⟨(R u63 Z3266 63),(R Z6844 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z586,Z4732,Z7680,Z586⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5304 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),Z6104,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,(R Z7017 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4932 u20 20) u76 76) u84 84),(R (R Z7829 u104 104) u122 122),(R u79 Z751 79)⟩,⟨Z1989,(R Z5534 u96 96),Z1989,Z1989⟩,⟨(R u127 Z2840 127),Z6344,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3759,(R Z7144 u122 122),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R Z7169 u122 122),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4973 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2084 42),(R Z5605 u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6541 u98 98) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4124 u20 20) u84 84),(R Z7286 u122 122),(R u1 Z199 1)⟩,⟨Z1273,(R (R Z5070 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2285,(R (R Z5758 u36 36) u38 38),Z2285,Z2285⟩,⟨(R u127 Z3164 127),(R Z6703 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4514 u36 36) u96 96),(R (R Z7596 u98 98) u122 122),(R u1 Z426 1)⟩,⟨(R Z1418 u20 20),(R (R (R Z5237 u20 20) u36 36) u84 84),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2475,Z5955,Z2475,Z2475⟩,⟨Z3322,(R Z6900 u122 122),Z3322,Z3322⟩⟩,⟨⟨Z669,(R (R Z4789 u36 36) u86 86),(R (R (R Z7751 u98 98) u104 104) u116 116),Z669⟩,⟨Z1817,(R Z5351 u86 86),Z1817,Z1817⟩,⟨Z2700,Z6156,Z2700,Z2700⟩,⟨Z3613,(R Z7046 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,Z7196,(R u1 Z38 1)⟩,⟨Z917,(R (R (R Z5002 u36 36) u76 76) u96 96),Z917,Z917⟩,⟨(R u42 Z2142 42),Z5650,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2978,(R Z6576 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z247,(R (R (R Z4209 u20 20) u84 84) u96 96),Z7338,Z247⟩,⟨Z1302,(R Z5140 u96 96),Z1302,Z1302⟩,⟨Z2329,(R Z5784 u36 36),Z2329,Z2329⟩,⟨(R u94 Z3213 94),Z6742,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4586 u36 36),(R Z7648 u98 98),(R u42 Z475 42)⟩,⟨(R u94 Z1482 94),(R (R (R Z5263 u20 20) u84 84) u96 96),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2518 49),Z6031,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,Z6937,Z3380,Z3380⟩⟩,⟨⟨Z708,(R Z4874 u38 38),(R (R Z7768 u98 98) u122 122),Z708⟩,⟨Z1901,(R (R Z5380 u36 36) u86 86),Z1901,Z1901⟩,⟨Z2750,(R Z6207 u104 104),Z2750,Z2750⟩,⟨Z3647,(R Z7081 u122 122),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3982 u20 20) u84 84),Z7234,(R u1 Z89 1)⟩,⟨(R u87 Z1064 87),(R (R Z5020 u36 36) u76 76),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2211,(R (R Z5712 u36 36) u96 96),Z2211,Z2211⟩,⟨(R u127 Z3057 127),(R Z6619 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z291,(R (R Z4239 u20 20) u84 84),(R Z7422 u122 122),Z291⟩,⟨Z1343,(R Z5164 u38 38),Z1343,Z1343⟩,⟨Z2358,(R Z5809 u38 38),Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z6791,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4688,(R Z7668 u104 104),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5282 u20 20) u38 38) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6079,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,(R (R Z6994 u98 98) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z732 15),(R Z4918 u76 76),Z7810,(R u15 Z732 15)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5409 u86 86),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2796,Z6275,Z2796,Z2796⟩,⟨Z3703,(R Z7128 u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4058 u76 76) u86 86),(R Z7262 u116 116),Z146⟩,⟨(R u87 Z1168 87),(R Z5050 u76 76),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2241,(R Z5731 u96 96),Z2241,Z2241⟩,⟨(R (R Z3119 u116 116) u122 122),Z6659,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4424,Z7477,(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1389 u95 95),(R (R (R Z5202 u20 20) u84 84) u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2396 u106 106),Z5834,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3270 63),(R (R Z6868 u104 104) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z590,(R Z4738 u76 76),(R Z7684 u122 122),Z590⟩,⟨(R Z1786 u36 36),(R (R Z5308 u20 20) u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),Z6120,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3531,(R (R Z7021 u104 104) u122 122),Z3531,Z3531⟩⟩,⟨⟨Z758,(R (R (R Z4936 u20 20) u76 76) u84 84),Z7833,Z758⟩,⟨Z2015,(R Z5543 u36 36),Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R Z6423 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3763,(R Z7153 u104 104),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,Z7158,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R (R (R Z4943 u38 38) u76 76) u86 86),(R (R Z7841 u116 116) u122 122),(R u15 Z763 15)⟩,⟨(R Z2028 u104 104),(R Z5555 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2865,(R Z6453 u98 98),Z2865,Z2865⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4086 u38 38) u76 76),(R Z7273 u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨Z1236,(R Z5055 u76 76),Z1236,Z1236⟩,⟨Z2248,(R Z5744 u96 96),Z2248,Z2248⟩,⟨Z3124,Z6668,Z3124,Z3124⟩⟩,⟨⟨(R Z378 u24 24),Z4456,(R (R Z7487 u116 116) u122 122),(R Z378 u24 24)⟩,⟨Z1395,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5857,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6881 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4758 u36 36),(R Z7735 u98 98),(R u15 Z622 15)⟩,⟨Z1797,(R (R Z5329 u86 86) u96 96),Z1797,Z1797⟩,⟨(R u113 Z2634 113),Z6135,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3559,(R Z7028 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3831,(R Z7178 u98 98),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4981 u36 36) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2125,(R Z5621 u38 38),Z2125,Z2125⟩,⟨(R u49 Z2930 49),(R Z6551 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4156 u38 38),(R Z7292 u122 122),(R u1 Z213 1)⟩,⟨Z1283,(R (R Z5079 u38 38) u86 86),Z1283,Z1283⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5765 u36 36),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3182,Z6713,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),(R Z4560 u36 36),(R (R Z7617 u104 104) u122 122),(R u65 Z446 65)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5245 u20 20) u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2492,(R Z5991 u98 98),Z2492,Z2492⟩,⟨Z3328,Z6912,Z3328,Z3328⟩⟩,⟨⟨Z693,(R Z4815 u96 96),(R (R Z7756 u98 98) u116 116),Z693⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5368 u86 86) u96 96),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2713 49),(R Z6167 u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3618,(R Z7052 u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R Z7201 u122 122),(R u1 Z43 1)⟩,⟨(R u87 Z960 87),(R (R Z5008 u76 76) u96 96),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u42 Z2147 42),(R Z5667 u36 36),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2987,Z6587,Z2987,Z2987⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4216 u20 20) u36 36) u84 84),(R (R Z7355 u98 98) u104 104),(R Z269 u38 38)⟩,⟨(R u94 Z1315 94),(R (R Z5148 u36 36) u38 38),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2342,(R Z5790 u38 38),Z2342,Z2342⟩,⟨(R Z3224 u122 122),Z6752,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4612 u38 38),(R Z7653 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1532 94),(R (R (R (R Z5268 u20 20) u36 36) u38 38) u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2527 113),Z6040,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,Z6959,Z3434,Z3434⟩⟩,⟨⟨(R u94 Z713 94),Z4899,(R (R Z7779 u104 104) u116 116),(R u94 Z713 94)⟩,⟨Z1912,(R (R Z5386 u38 38) u86 86),Z1912,Z1912⟩,⟨(R Z2774 u38 38),Z6216,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3665,(R Z7106 u122 122),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4010 u36 36),(R Z7249 u98 98),(R u65 Z115 65)⟩,⟨Z1086,(R (R Z5027 u38 38) u76 76),Z1086,Z1086⟩,⟨Z2219,(R (R Z5717 u38 38) u96 96),Z2219,Z2219⟩,⟨Z3071,(R Z6631 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4248 u20 20) u84 84),(R Z7431 u116 116),(R Z299 u86 86)⟩,⟨Z1369,Z5186,Z1369,Z1369⟩,⟨Z2376,(R Z5814 u38 38),Z2376,Z2376⟩,⟨(R u127 Z3255 127),Z6825,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z573,Z4708,Z7673,Z573⟩,⟨Z1659,(R (R Z5290 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u49 Z2544 49),(R Z6091 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,Z7004,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R Z7821 u104 104),(R u79 Z742 79)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5414 u86 86),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R Z2805 u86 86),Z6315,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3730,(R Z7133 u98 98),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R Z7162 u122 122),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),(R (R Z4949 u76 76) u86 86),(R Z7845 u122 122),(R u15 Z767 15)⟩,⟨Z2050,Z5573,Z2050,Z2050⟩,⟨(R Z2881 u24 24),(R Z6467 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4100 u76 76),(R (R Z7277 u104 104) u122 122),(R Z189 u76 76)⟩,⟨Z1259,(R (R Z5060 u20 20) u84 84),Z1259,Z1259⟩,⟨(R u42 Z2255 42),(R Z5750 u96 96),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u63 Z3140 63),(R Z6679 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4480 u38 38),(R Z7571 u104 104),(R u88 Z391 88)⟩,⟨Z1401,(R (R (R Z5226 u20 20) u38 38) u84 84),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5863,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),Z6886,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4775 u20 20) u38 38) u84 84),(R Z7742 u98 98),(R u79 Z647 79)⟩,⟨Z1808,(R Z5340 u86 86),Z1808,Z1808⟩,⟨Z2652,(R Z6143 u104 104),Z2652,Z2652⟩,⟨Z3572,(R Z7033 u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,(R Z7185 u116 116),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),(R Z4987 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2134 u106 106),Z5639,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2955 113),(R (R Z6559 u98 98) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4176,Z7320,(R u65 Z227 65)⟩,⟨Z1288,(R Z5116 u96 96),Z1288,Z1288⟩,⟨Z2317,(R Z5775 u36 36),Z2317,Z2317⟩,⟨(R Z3199 u30 30),(R Z6724 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4573 u36 36),(R (R Z7631 u116 116) u122 122),(R u65 Z452 65)⟩,⟨Z1447,(R (R Z5254 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2503,Z6011,Z2503,Z2503⟩,⟨Z3352,Z6917,Z3352,Z3352⟩⟩,⟨⟨(R Z697 u30 30),Z4836,(R (R Z7760 u98 98) u116 116),(R Z697 u30 30)⟩,⟨(R Z1892 u38 38),(R (R Z5372 u86 86) u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),Z6184,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3633,Z7062,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R Z7226 u122 122),(R u65 Z63 65)⟩,⟨Z1023,(R (R (R Z5012 u36 36) u38 38) u76 76),Z1023,Z1023⟩,⟨(R u42 Z2151 42),Z5682,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3030 63),(R Z6599 u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4224 u20 20) u84 84),(R Z7363 u104 104),(R Z273 u38 38)⟩,⟨(R u94 Z1320 94),(R Z5154 u36 36),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2347,(R Z5795 u38 38),Z2347,Z2347⟩,⟨(R u63 Z3235 63),Z6762,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4632,(R Z7657 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R (R Z5274 u20 20) u36 36) u84 84),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u113 Z2531 113),(R Z6063 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,Z6974,Z3452,Z3452⟩⟩,⟨⟨(R u94 Z717 94),(R Z4908 u76 76),(R Z7793 u122 122),(R u94 Z717 94)⟩,⟨Z1920,(R Z5393 u86 86),Z1920,Z1920⟩,⟨(R Z2779 u38 38),(R Z6231 u122 122),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3686,(R Z7111 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R Z7253 u98 98),(R u65 Z126 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5035 u76 76),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2229,(R (R Z5722 u38 38) u96 96),Z2229,Z2229⟩,⟨Z3087,(R Z6640 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4276 u36 36) u86 86),(R Z7451 u98 98),(R u79 Z331 79)⟩,⟨Z1376,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1376,Z1376⟩,⟨Z2383,Z5824,Z2383,Z2383⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z6841 u98 98) u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z581,Z4721,(R Z7677 u122 122),Z581⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5301 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6099 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,Z7011,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84),(R Z7825 u104 104),(R u79 Z747 79)⟩,⟨Z1981,(R Z5510 u96 96),Z1981,Z1981⟩,⟨(R u63 Z2814 63),Z6331,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3741,(R Z7138 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R Z7166 u122 122),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),(R (R Z4968 u76 76) u96 96),(R (R Z7852 u116 116) u122 122),(R u79 Z793 79)⟩,⟨(R Z2055 u36 36),(R Z5600 u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2885 u24 24),(R Z6536 u98 98),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4116 u76 76),Z7283,(R (R Z193 u76 76) u84 84)⟩,⟨Z1265,(R (R Z5065 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2273,(R (R Z5755 u36 36) u38 38),Z2273,Z2273⟩,⟨(R u127 Z3154 127),(R Z6691 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,Z4500,(R Z7577 u122 122),Z406⟩,⟨Z1410,(R (R Z5233 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2454,Z5868,Z2454,Z2454⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4782 u20 20) u84 84),(R (R Z7748 u98 98) u104 104),(R u79 Z658 79)⟩,⟨Z1813,(R Z5348 u86 86),Z1813,Z1813⟩,⟨(R (R Z2671 u20 20) u36 36),Z6151,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3585,Z7040,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7192 u98 98),Z35⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4994 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u42 Z2139 42),Z5647,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u42 Z2968 42),(R (R Z6567 u98 98) u122 122),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4202 u20 20) u84 84),Z7334,(R u65 Z238 65)⟩,⟨Z1296,Z5126,Z1296,Z1296⟩,⟨Z2326,(R Z5781 u36 36),Z2326,Z2326⟩,⟨(R Z3203 u30 30),Z6736,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z465,(R Z4578 u36 36),(R (R Z7645 u98 98) u104 104),Z465⟩,⟨(R u94 Z1479 94),(R (R (R (R Z5259 u20 20) u38 38) u84 84) u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2510 49),Z6024,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3373,Z6930,Z3373,Z3373⟩⟩,⟨⟨(R u94 Z705 94),(R Z4857 u96 96),(R (R Z7765 u98 98) u122 122),(R u94 Z705 94)⟩,⟨Z1897,(R (R Z5377 u36 36) u86 86),Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6200,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,(R Z7075 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R Z7231 u104 104),(R u65 Z69 65)⟩,⟨Z1048,(R (R Z5017 u36 36) u76 76),Z1048,Z1048⟩,⟨(R u42 Z2155 42),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3050 127),Z6608,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z284,(R (R Z4236 u20 20) u84 84),(R (R Z7382 u104 104) u122 122),Z284⟩,⟨(R u94 Z1331 94),(R Z5159 u38 38),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2352,(R Z5805 u38 38),Z2352,Z2352⟩,⟨(R u63 Z3242 63),(R Z6778 u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4676,Z7662,(R u15 Z525 15)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R (R Z5279 u20 20) u38 38) u84 84),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u113 Z2535 113),Z6071,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z6979 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z728 15),(R Z4913 u76 76),Z7803,(R u15 Z728 15)⟩,⟨Z1959,(R Z5405 u86 86),Z1959,Z1959⟩,⟨Z2790,Z6259,Z2790,Z2790⟩,⟨Z3694,(R Z7115 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4052 u76 76),Z7257,(R u65 Z130 65)⟩,⟨(R u88 (R u87 Z1159 87) 88),(R Z5045 u76 76),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨Z2237,(R Z5727 u96 96),Z2237,Z2237⟩,⟨Z3107,(R (R Z6652 u104 104) u122 122),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z341 79),Z4376,(R (R Z7471 u104 104) u116 116),(R u79 Z341 79)⟩,⟨Z1383,(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),Z1383,Z1383⟩,⟨Z2390,Z5830,Z2390,Z2390⟩,⟨(R u63 Z3267 63),(R (R Z6845 u98 98) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z587,(R Z4733 u76 76),(R Z7681 u122 122),Z587⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5305 u20 20) u84 84),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2574 113),Z6108,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3519,(R Z7018 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4933 u20 20) u76 76) u84 84),(R (R Z7830 u104 104) u116 116),(R u79 Z753 79)⟩,⟨Z1990,(R Z5538 u96 96),Z1990,Z1990⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z6348 u122 122),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,⟨Z3760,Z7146,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R Z7170 u116 116),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4975 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,(R Z5606 u96 96),Z2095,Z2095⟩,⟨Z2912,(R (R Z6543 u98 98) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z200 1),Z4140,Z7288,(R u1 Z200 1)⟩,⟨Z1274,(R (R Z5071 u20 20) u84 84),Z1274,Z1274⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5759 u36 36) u38 38),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3165 127),(R (R Z6707 u116 116) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4516 u36 36) u96 96),(R Z7604 u122 122),(R u65 Z434 65)⟩,⟨(R Z1420 u20 20),(R (R (R Z5238 u20 20) u38 38) u84 84),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2476,Z5956,Z2476,Z2476⟩,⟨Z3324,Z6905,Z3324,Z3324⟩⟩,⟨⟨Z671,(R (R Z4790 u38 38) u86 86),(R (R Z7752 u98 98) u104 104),Z671⟩,⟨Z1853,(R Z5359 u86 86),Z1853,Z1853⟩,⟨(R u49 Z2701 49),(R Z6159 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3614,Z7047,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,Z7197,(R u1 Z39 1)⟩,⟨Z937,(R (R (R Z5003 u38 38) u76 76) u96 96),Z937,Z937⟩,⟨(R u42 Z2143 42),(R (R Z5654 u38 38) u96 96),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u42 Z2979 42),Z6579,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z255,(R (R (R Z4210 u20 20) u84 84) u96 96),Z7339,Z255⟩,⟨Z1303,(R Z5144 u96 96),Z1303,Z1303⟩,⟨Z2330,(R Z5785 u36 36),Z2330,Z2330⟩,⟨Z3217,Z6746,Z3217,Z3217⟩⟩,⟨⟨(R u42 Z478 42),(R Z4592 u38 38),(R (R Z7649 u98 98) u116 116),(R u42 Z478 42)⟩,⟨(R u94 Z1483 94),(R (R (R Z5264 u20 20) u84 84) u96 96),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2521 49),Z6032,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3395,(R Z6939 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u94 Z709 94),(R Z4875 u38 38),Z7770,(R u94 Z709 94)⟩,⟨Z1905,(R (R Z5381 u36 36) u86 86),Z1905,Z1905⟩,⟨Z2753,(R Z6208 u104 104),Z2753,Z2753⟩,⟨Z3649,Z7095,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3984 u20 20) u84 84),(R Z7235 u116 116),(R u1 Z90 1)⟩,⟨(R u87 Z1065 87),(R (R Z5021 u38 38) u76 76),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2212,(R (R Z5713 u36 36) u96 96),Z2212,Z2212⟩,⟨(R u127 Z3061 127),Z6623,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4240 u20 20) u84 84),(R Z7424 u98 98),(R Z294 u86 86)⟩,⟨Z1345,Z5167,Z1345,Z1345⟩,⟨(R u42 Z2360 42),(R Z5810 u38 38),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3250 127),(R Z6817 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4692,(R Z7669 u104 104),(R u79 Z555 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z5283 u20 20) u38 38) u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2540 113),Z6080,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R Z6995 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z734 15),(R Z4919 u76 76),(R Z7811 u122 122),(R u15 Z734 15)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5410 u86 86),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2801 u86 86),Z6288,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3716,(R Z7129 u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4060 u76 76) u86 86),Z7263,(R Z162 u20 20)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z5051 u76 76),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2242,(R Z5738 u96 96),Z2242,Z2242⟩,⟨(R Z3120 u122 122),Z6660,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z353,(R Z4432 u36 36),(R Z7478 u122 122),Z353⟩,⟨(R Z1390 u95 95),(R (R (R Z5203 u20 20) u84 84) u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2397 u106 106),Z5835,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3271 63),Z6870,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z591,(R (R Z4740 u76 76) u96 96),(R Z7685 u116 116),Z591⟩,⟨(R Z1787 u36 36),(R (R Z5309 u20 20) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),Z6121,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3533,Z7022,Z3533,Z3533⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4938 u76 76) u86 86),Z7835,(R u15 Z759 15)⟩,⟨Z2016,(R Z5547 u36 36),Z2016,Z2016⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6444,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,⟨Z3764,(R Z7154 u104 104),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,Z7159,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R (R Z4944 u76 76) u86 86),(R Z7842 u122 122),(R u15 Z764 15)⟩,⟨Z2038,(R Z5556 u38 38),Z2038,Z2038⟩,⟨Z2870,(R Z6455 u98 98),Z2870,Z2870⟩⟩,⟨⟨Z174,(R (R Z4088 u38 38) u76 76),(R Z7274 u104 104),Z174⟩,⟨Z1238,(R Z5056 u76 76),Z1238,Z1238⟩,⟨Z2249,(R Z5747 u96 96),Z2249,Z2249⟩,⟨(R u63 Z3126 63),(R Z6669 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4460,(R Z7568 u98 98),(R u88 Z382 88)⟩,⟨Z1397,(R (R Z5222 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5858,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z6882 u116 116) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4770 u20 20) u84 84),(R Z7737 u98 98),(R u15 Z634 15)⟩,⟨Z1798,(R Z5335 u86 86),Z1798,Z1798⟩,⟨(R u113 Z2635 113),Z6136,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3560,Z7029,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,Z7179,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4982 u38 38) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2130 u106 106),(R Z5622 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),(R Z6552 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4160,Z7295,(R u65 Z221 65)⟩,⟨Z1285,(R Z5083 u86 86),Z1285,Z1285⟩,⟨Z2295,(R Z5766 u36 36),Z2295,Z2295⟩,⟨Z3188,Z6714,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z447 65),(R Z4568 u36 36),(R Z7622 u122 122),(R u65 Z447 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5246 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2493,(R Z5992 u98 98),Z2493,Z2493⟩,⟨Z3333,Z6913,Z3333,Z3333⟩⟩,⟨⟨(R Z694 u30 30),Z4825,(R Z7757 u98 98),(R Z694 u30 30)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R Z5369 u86 86) u96 96),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2718 49),(R Z6168 u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3619,Z7056,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,Z7215,(R u1 Z44 1)⟩,⟨(R u87 Z961 87),(R (R Z5009 u76 76) u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u42 Z2148 42),(R Z5668 u36 36),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3018,(R Z6591 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4218 u20 20) u38 38) u84 84),(R Z7356 u98 98),(R Z270 u38 38)⟩,⟨Z1316,(R Z5149 u36 36),Z1316,Z1316⟩,⟨Z2343,(R Z5792 u38 38),Z2343,Z2343⟩,⟨(R u63 Z3232 63),(R Z6757 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4616 u38 38),Z7654,(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 Z1533 94),(R (R (R Z5269 u20 20) u36 36) u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2528 113),Z6043,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,(R Z6970 u122 122),Z3437,Z3437⟩⟩,⟨⟨(R u94 Z714 94),Z4901,(R Z7780 u104 104),(R u94 Z714 94)⟩,⟨Z1913,(R (R Z5387 u38 38) u86 86),Z1913,Z1913⟩,⟨(R Z2776 u38 38),Z6219,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3668,(R Z7108 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4012 u36 36),(R (R Z7250 u98 98) u104 104),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z5028 u38 38) u76 76),Z1095,Z1095⟩,⟨Z2223,(R (R Z5719 u38 38) u96 96),Z2223,Z2223⟩,⟨Z3080,(R Z6632 u104 104),Z3080,Z3080⟩⟩,⟨⟨Z300,(R (R Z4250 u20 20) u84 84),Z7432,Z300⟩,⟨Z1370,Z5188,Z1370,Z1370⟩,⟨Z2377,(R Z5815 u38 38),Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R Z6826 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z577,Z4712,Z7674,Z577⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5291 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6092 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,Z7005,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R (R Z7822 u104 104) u122 122),(R u79 Z743 79)⟩,⟨Z1977,(R Z5415 u86 86),Z1977,Z1977⟩,⟨Z2806,(R Z6324 u104 104),Z2806,Z2806⟩,⟨Z3733,(R (R Z7134 u98 98) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,Z7163,(R u1 Z9 1)⟩,⟨(R u15 Z768 15),(R (R Z4950 u76 76) u86 86),(R Z7846 u116 116),(R u15 Z768 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5577,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2882 u24 24),Z6476,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4104 u76 76),Z7278,(R Z190 u84 84)⟩,⟨Z1260,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1260,Z1260⟩,⟨(R u42 Z2258 42),(R Z5751 u96 96),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3151 127),Z6683,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4484,Z7573,(R u88 Z393 88)⟩,⟨Z1404,(R (R Z5227 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5864,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),Z6889,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4778 u20 20) u84 84),(R Z7743 u98 98),(R u79 Z648 79)⟩,⟨Z1809,(R (R Z5341 u86 86) u96 96),Z1809,Z1809⟩,⟨(R Z2668 u36 36),(R Z6144 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3575,(R Z7034 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7186,(R u65 Z31 65)⟩,⟨(R Z888 u20 20),(R Z4988 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2135,Z5643,Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R (R Z6560 u98 98) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4188,(R Z7325 u104 104),(R u65 Z232 65)⟩,⟨Z1290,Z5123,Z1290,Z1290⟩,⟨Z2318,(R Z5777 u36 36),Z2318,Z2318⟩,⟨(R Z3200 u30 30),Z6729,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z455,(R Z4574 u36 36),(R Z7632 u122 122),Z455⟩,⟨(R Z1470 u30 30),(R (R Z5255 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2504 u104 104),Z6012,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3357,Z6920,Z3357,Z3357⟩⟩,⟨⟨Z702,(R (R Z4849 u36 36) u96 96),(R Z7761 u98 98),Z702⟩,⟨(R Z1893 u38 38),(R (R (R Z5373 u36 36) u38 38) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2732 113),(R Z6195 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3635,Z7066,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R Z7228 u98 98),(R u65 Z64 65)⟩,⟨Z1032,(R (R Z5013 u36 36) u76 76),Z1032,Z1032⟩,⟨(R u42 Z2152 42),Z5698,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u63 Z3037 63),(R Z6600 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z275,(R (R Z4230 u20 20) u84 84),Z7368,Z275⟩,⟨(R u94 Z1325 94),(R Z5155 u36 36),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2348,(R Z5802 u38 38),Z2348,Z2348⟩,⟨(R u63 Z3237 63),(R Z6763 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z512,Z4636,Z7658,Z512⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R (R Z5275 u20 20) u36 36) u84 84),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u113 Z2532 113),(R Z6064 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R Z6975 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z719,(R (R Z4910 u76 76) u96 96),(R Z7797 u104 104),Z719⟩,⟨Z1922,(R Z5395 u86 86),Z1922,Z1922⟩,⟨Z2781,(R Z6232 u122 122),Z2781,Z2781⟩,⟨Z3689,Z7112,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R (R Z7254 u98 98) u116 116),(R u65 Z127 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5042 u76 76),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2230,(R (R Z5723 u38 38) u96 96),Z2230,Z2230⟩,⟨Z3091,(R Z6647 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z4284 u86 86),Z7459,(R u87 (R u79 Z334 79) 87)⟩,⟨Z1377,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1377,Z1377⟩,⟨Z2384,Z5826,Z2384,Z2384⟩,⟨Z3264,(R Z6842 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z582,Z4724,Z7678,Z582⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5302 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6100 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3505,Z7012,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4929 u20 20) u76 76) u84 84),(R (R Z7826 u104 104) u122 122),(R u79 Z748 79)⟩,⟨Z1983,Z5519,Z1983,Z1983⟩,⟨(R u127 Z2834 127),Z6335,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3756,Z7139,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R Z7167 u116 116),(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4970 u38 38) u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5603 u96 96),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u88 Z2889 88),(R Z6539 u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z194,(R Z4120 u76 76),(R Z7284 u116 116),Z194⟩,⟨Z1268,(R (R Z5068 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2274,(R (R Z5756 u36 36) u38 38),Z2274,Z2274⟩,⟨(R u127 Z3162 127),Z6695,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4504,(R (R Z7590 u98 98) u104 104),(R u1 Z414 1)⟩,⟨Z1413,(R (R Z5234 u20 20) u84 84),Z1413,Z1413⟩,⟨Z2465,Z5869,Z2465,Z2465⟩,⟨Z3319,Z6897,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4783 u20 20) u84 84),(R (R Z7749 u98 98) u104 104),(R u79 Z659 79)⟩,⟨Z1814,(R Z5349 u86 86),Z1814,Z1814⟩,⟨(R (R Z2672 u20 20) u36 36),Z6152,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3589,Z7041,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,Z7193,(R u1 Z36 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4998 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u42 Z2140 42),Z5648,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u42 Z2971 42),(R (R Z6568 u98 98) u122 122),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4204 u20 20) u84 84),(R Z7336 u104 104),(R u65 Z239 65)⟩,⟨Z1297,(R (R Z5138 u36 36) u96 96),Z1297,Z1297⟩,⟨Z2327,(R Z5782 u36 36),Z2327,Z2327⟩,⟨Z3211,(R Z6738 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z471,(R Z4580 u36 36),(R Z7646 u98 98),Z471⟩,⟨(R u94 Z1480 94),(R (R (R Z5260 u20 20) u84 84) u96 96),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2514 49),(R Z6027 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,Z6934,Z3375,Z3375⟩⟩,⟨⟨Z706,(R Z4858 u96 96),(R (R Z7766 u98 98) u116 116),Z706⟩,⟨Z1899,(R (R Z5378 u36 36) u86 86),Z1899,Z1899⟩,⟨(R u113 Z2744 113),Z6203,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,Z7078,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z3976 u76 76),Z7232,(R Z87 u98 98)⟩,⟨(R Z1049 u23 23),(R (R Z5018 u36 36) u76 76),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u42 Z2156 42),(R (R Z5709 u36 36) u96 96),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3051 127),Z6611,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z286,(R (R Z4237 u20 20) u84 84),(R Z7387 u122 122),Z286⟩,⟨(R Z1338 u122 122),(R Z5160 u38 38),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u42 Z2354 42),(R Z5806 u38 38),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3247 63),Z6781,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4680,(R Z7664 u116 116),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5280 u20 20) u38 38) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6075 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3462,Z6980,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z730 15),(R Z4916 u76 76),Z7804,(R u15 Z730 15)⟩,⟨Z1960,(R Z5406 u86 86),Z1960,Z1960⟩,⟨Z2791,Z6271,Z2791,Z2791⟩,⟨Z3696,Z7116,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z7258 u104 104),Z139⟩,⟨(R u88 (R u87 Z1161 87) 88),(R Z5047 u76 76),(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨Z2238,(R Z5729 u96 96),Z2238,Z2238⟩,⟨Z3116,Z6655,Z3116,Z3116⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4408,(R Z7472 u104 104),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1387,(R (R (R (R Z5199 u20 20) u38 38) u84 84) u86 86),Z1387,Z1387⟩,⟨Z2394,Z5831,Z2394,Z2394⟩,⟨(R u63 Z3268 63),(R (R Z6847 u98 98) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z588,(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z7682 u116 116),Z588⟩,⟨Z1765,(R (R Z5306 u20 20) u84 84),Z1765,Z1765⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),Z6111,(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,⟨Z3521,(R (R Z7019 u104 104) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4934 u20 20) u76 76) u84 84),(R (R (R Z7831 u104 104) u116 116) u122 122),(R u79 Z755 79)⟩,⟨Z2001,(R Z5540 u96 96),Z2001,Z2001⟩,⟨(R u127 Z2846 127),(R Z6411 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3761,(R Z7151 u122 122),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R (R Z7171 u116 116) u122 122),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4977 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2109,(R Z5613 u36 36),Z2109,Z2109⟩,⟨(R u49 Z2920 49),(R (R Z6544 u98 98) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4144,(R Z7289 u122 122),(R u1 Z201 1)⟩,⟨Z1277,(R (R Z5072 u20 20) u84 84),Z1277,Z1277⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z5760 u36 36) u38 38),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3166 127),(R (R Z6708 u116 116) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4520 u38 38) u96 96),(R Z7611 u122 122),(R u65 Z437 65)⟩,⟨Z1424,(R (R Z5239 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2477,Z5960,Z2477,Z2477⟩,⟨Z3325,(R Z6907 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z680,(R Z4795 u86 86),(R (R (R Z7753 u98 98) u104 104) u122 122),Z680⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z5363 u36 36) u86 86) u96 96),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2705 49),(R Z6160 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3615,Z7048,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,Z7198,(R u1 Z40 1)⟩,⟨(R (R Z939 u20 20) u23 23),(R (R Z5004 u76 76) u96 96),(R (R Z939 u20 20) u23 23),(R (R Z939 u20 20) u23 23)⟩,⟨(R u42 Z2144 42),(R Z5655 u96 96),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2981 42),Z6580,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z261,(R (R (R Z4211 u20 20) u84 84) u96 96),(R Z7340 u116 116),Z261⟩,⟨Z1304,(R Z5145 u96 96),Z1304,Z1304⟩,⟨Z2338,(R Z5786 u36 36),Z2338,Z2338⟩,⟨(R u94 Z3218 94),(R Z6747 u122 122),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z491,(R Z4600 u38 38),(R Z7650 u98 98),Z491⟩,⟨Z1490,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z6035,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,Z6941,Z3397,Z3397⟩⟩,⟨⟨Z710,Z4877,(R Z7775 u122 122),Z710⟩,⟨Z1906,(R (R Z5382 u38 38) u86 86),Z1906,Z1906⟩,⟨Z2757,Z6211,Z2757,Z2757⟩,⟨Z3651,(R Z7100 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3988 u86 86),Z7236,(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),(R (R Z5023 u38 38) u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2214,(R (R Z5714 u36 36) u96 96),Z2214,Z2214⟩,⟨(R u127 Z3062 127),Z6624,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4242 u20 20) u84 84),Z7425,(R Z296 u86 86)⟩,⟨Z1356,Z5168,Z1356,Z1356⟩,⟨(R u42 Z2361 42),(R Z5811 u38 38),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3251 127),(R Z6819 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4694,(R (R Z7670 u104 104) u116 116),(R u79 Z556 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R Z5284 u20 20) u38 38) u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2541,Z6083,Z2541,Z2541⟩,⟨Z3488,(R Z6996 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z735 15),(R Z4920 u76 76),(R Z7814 u122 122),(R u15 Z735 15)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5411 u86 86),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2802 u86 86),(R Z6292 u122 122),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3718,(R (R Z7130 u98 98) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4072 u76 76),Z7267,(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u87 Z1218 87) 88),(R Z5052 u76 76),(R u88 (R u87 Z1218 87) 88),(R u88 (R u87 Z1218 87) 88)⟩,⟨(R u42 Z2243 42),(R Z5739 u96 96),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6663 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z366,(R Z4436 u38 38),Z7481,Z366⟩,⟨(R Z1392 u95 95),(R (R (R Z5204 u20 20) u84 84) u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2399 u106 106),Z5853,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3272 63),(R Z6873 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z618,(R Z4747 u76 76),(R (R Z7686 u116 116) u122 122),Z618⟩,⟨(R Z1788 u36 36),(R (R Z5310 u20 20) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),Z6124,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,Z7023,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4939 u76 76) u86 86),(R Z7836 u122 122),(R u15 Z760 15)⟩,⟨(R Z2024 u104 104),(R Z5548 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z6445 u122 122),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,⟨Z3765,(R (R Z7155 u104 104) u116 116),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R Z7160 u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),(R (R Z4947 u76 76) u86 86),(R Z7843 u116 116),(R u15 Z765 15)⟩,⟨Z2039,(R Z5558 u38 38),Z2039,Z2039⟩,⟨Z2871,(R Z6456 u98 98),Z2871,Z2871⟩⟩,⟨⟨Z180,(R Z4092 u76 76),(R (R Z7275 u104 104) u116 116),Z180⟩,⟨Z1242,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1242,Z1242⟩,⟨Z2252,(R Z5748 u96 96),Z2252,Z2252⟩,⟨(R u63 Z3127 63),(R Z6672 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4468,Z7569,(R u88 Z385 88)⟩,⟨Z1398,(R (R (R Z5224 u20 20) u84 84) u96 96),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5859,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R Z6883 u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4773 u20 20) u84 84) u96 96),(R (R Z7740 u98 98) u122 122),(R u79 Z645 79)⟩,⟨Z1799,(R Z5336 u86 86),Z1799,Z1799⟩,⟨(R u113 Z2636 113),Z6139,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3561,(R Z7030 u122 122),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3842,(R Z7181 u104 104),(R u65 Z28 65)⟩,⟨Z864,(R Z4983 u76 76),Z864,Z864⟩,⟨(R Z2131 u106 106),Z5630,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2952 113),(R Z6555 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4168,(R Z7300 u104 104),(R u65 Z225 65)⟩,⟨Z1286,(R Z5084 u86 86),Z1286,Z1286⟩,⟨Z2300,(R Z5767 u36 36),Z2300,Z2300⟩,⟨Z3194,Z6716,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),(R Z4570 u36 36),(R Z7626 u122 122),(R u65 Z449 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5247 u20 20) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2501 u104 104),Z5999,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3341,(R Z6914 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z695 u30 30),(R Z4827 u96 96),(R (R Z7758 u98 98) u122 122),(R Z695 u30 30)⟩,⟨Z1871,(R (R Z5370 u86 86) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6172,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R Z7058 u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R Z7220 u104 104),(R u1 Z45 1)⟩,⟨(R u87 Z962 87),(R (R Z5010 u76 76) u96 96),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R u42 Z2149 42),(R Z5676 u38 38),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3024 63),Z6595,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z271 u38 38),(R (R (R Z4220 u20 20) u38 38) u84 84),(R Z7357 u98 98),(R Z271 u38 38)⟩,⟨Z1317,(R Z5152 u36 36),Z1317,Z1317⟩,⟨Z2344,(R Z5793 u38 38),Z2344,Z2344⟩,⟨(R u63 Z3233 63),Z6759,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4620 u38 38),Z7655,(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 Z1536 94),(R (R (R Z5272 u20 20) u36 36) u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2529 113),Z6044,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3439,(R Z6972 u98 98),Z3439,Z3439⟩⟩,⟨⟨Z715,(R (R (R Z4904 u20 20) u76 76) u84 84),(R (R Z7781 u104 104) u122 122),Z715⟩,⟨Z1918,(R (R Z5388 u38 38) u86 86),Z1918,Z1918⟩,⟨(R Z2777 u38 38),(R Z6223 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3670,Z7109,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4016 u38 38),(R Z7251 u98 98),(R u65 Z117 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5030 u76 76),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2224,(R (R Z5720 u38 38) u96 96),Z2224,Z2224⟩,⟨Z3085,(R Z6636 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4252 u20 20) u84 84),(R Z7433 u122 122),(R u15 Z309 15)⟩,⟨Z1371,Z5189,Z1371,Z1371⟩,⟨Z2378,(R Z5816 u38 38),Z2378,Z2378⟩,⟨(R u127 Z3258 127),Z6827,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z579,Z4716,(R Z7675 u116 116),Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5299 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6095,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,Z7007,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96),(R Z7823 u104 104),(R u79 Z744 79)⟩,⟨Z1978,(R Z5416 u86 86),Z1978,Z1978⟩,⟨(R u63 Z2808 63),Z6327,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3735,(R Z7135 u98 98),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R Z7164 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R (R Z4951 u76 76) u86 86),(R Z7848 u122 122),(R u79 Z786 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5583,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2883 u24 24),(R Z6492 u122 122),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4107 u76 76),Z7279,(R (R Z191 u76 76) u84 84)⟩,⟨Z1262,(R (R (R Z5063 u20 20) u36 36) u84 84),Z1262,Z1262⟩,⟨Z2261,(R Z5752 u96 96),Z2261,Z2261⟩,⟨(R u127 Z3152 127),Z6684,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4492,(R Z7575 u116 116),(R u88 Z396 88)⟩,⟨Z1406,(R (R Z5231 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5865,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3316 u96 96),(R Z6891 u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4779 u20 20) u84 84),(R Z7744 u98 98),(R u79 Z656 79)⟩,⟨Z1811,(R Z5346 u86 86),Z1811,Z1811⟩,⟨(R Z2669 u20 20),Z6147,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3581,(R (R Z7035 u116 116) u122 122),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7187 u122 122),(R u65 Z32 65)⟩,⟨Z889,(R Z4989 u76 76),Z889,Z889⟩,⟨(R u42 Z2137 42),Z5644,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2958 113),(R Z6563 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4190 u20 20) u84 84) u86 86),(R Z7331 u122 122),(R u65 Z233 65)⟩,⟨Z1291,Z5124,Z1291,Z1291⟩,⟨Z2319,(R Z5779 u36 36),Z2319,Z2319⟩,⟨(R Z3201 u30 30),Z6731,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z459,(R Z4575 u36 36),(R Z7643 u98 98),Z459⟩,⟨(R Z1471 u30 30),(R (R Z5256 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2505 u104 104),Z6015,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3359,Z6924,Z3359,Z3359⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4850 u38 38) u96 96),(R (R Z7762 u98 98) u122 122),(R u94 Z703 94)⟩,⟨(R Z1894 u38 38),(R (R Z5374 u36 36) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6196 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3639,(R Z7067 u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,Z7229,(R u65 Z66 65)⟩,⟨(R Z1045 u23 23),(R (R Z5015 u36 36) u76 76),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R u42 Z2153 42),Z5702,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3045 127),(R Z6603 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z277,(R (R Z4232 u20 20) u84 84),(R (R Z7380 u104 104) u116 116),Z277⟩,⟨(R u94 Z1326 94),(R Z5156 u36 36),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u42 Z2349 42),(R Z5803 u38 38),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3238 63),Z6767,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4637,(R Z7659 u122 122),(R u15 Z518 15)⟩,⟨(R (R u94 Z1549 94) u96 96),(R (R (R Z5276 u20 20) u36 36) u84 84),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u113 Z2533 113),Z6067,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,Z6976,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4911 u36 36) u76 76),(R Z7799 u104 104),(R u15 Z726 15)⟩,⟨Z1923,(R Z5396 u86 86),Z1923,Z1923⟩,⟨Z2782,(R Z6255 u98 98),Z2782,Z2782⟩,⟨Z3690,Z7113,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R Z7255 u98 98),(R u65 Z128 65)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R Z5043 u76 76),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨Z2235,(R (R Z5724 u38 38) u96 96),Z2235,Z2235⟩,⟨Z3094,(R (R Z6649 u104 104) u122 122),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z335 79),(R Z4298 u86 86),(R Z7468 u104 104),(R u79 Z335 79)⟩,⟨Z1381,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1381,Z1381⟩,⟨Z2388,Z5827,Z2388,Z2388⟩,⟨(R u63 Z3265 63),(R Z6843 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z585,Z4728,(R Z7679 u116 116),Z585⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5303 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6103,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3506,(R Z7016 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4931 u20 20) u76 76) u84 84),(R (R Z7827 u104 104) u116 116),(R u79 Z750 79)⟩,⟨Z1984,(R (R Z5533 u38 38) u96 96),Z1984,Z1984⟩,⟨(R u127 Z2837 127),Z6336,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3758,Z7143,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,Z7168,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4971 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2083,(R Z5604 u96 96),Z2083,Z2083⟩,⟨(R u88 Z2900 88),(R Z6540 u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4122 u20 20) u84 84),Z7285,(R u1 Z195 1)⟩,⟨Z1271,(R (R Z5069 u20 20) u84 84),Z1271,Z1271⟩,⟨Z2276,(R (R Z5757 u36 36) u38 38),Z2276,Z2276⟩,⟨(R u127 Z3163 127),(R Z6700 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4512,(R Z7592 u98 98),(R u1 Z415 1)⟩,⟨(R Z1416 u20 20),(R (R (R Z5236 u20 20) u84 84) u96 96),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2469,Z5871,Z2469,Z2469⟩,⟨Z3320,Z6899,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4788 u86 86) u96 96),(R (R Z7750 u98 98) u104 104),(R u79 Z660 79)⟩,⟨Z1815,(R Z5350 u86 86),Z1815,Z1815⟩,⟨(R (R Z2673 u20 20) u36 36),Z6155,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3591,(R Z7043 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R Z7195 u104 104),(R u1 Z37 1)⟩,⟨(R Z915 u86 86),(R Z4999 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u42 Z2141 42),Z5649,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u42 Z2977 42),Z6571,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z244,(R (R Z4208 u20 20) u84 84),Z7337,Z244⟩,⟨Z1298,(R (R Z5139 u38 38) u96 96),Z1298,Z1298⟩,⟨Z2328,(R Z5783 u36 36),Z2328,Z2328⟩,⟨(R u94 Z3212 94),(R Z6741 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4584 u36 36),(R Z7647 u98 98),(R u42 Z472 42)⟩,⟨(R u94 Z1481 94),(R (R (R Z5262 u20 20) u84 84) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2515 49),(R Z6028 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3378,(R Z6936 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4859 u36 36) u38 38),(R (R (R Z7767 u98 98) u116 116) u122 122),(R u94 Z707 94)⟩,⟨Z1900,(R (R Z5379 u36 36) u86 86),Z1900,Z1900⟩,⟨(R u113 Z2745 113),Z6204,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3645,Z7080,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3980,Z7233,Z88⟩,⟨(R u87 Z1063 87),(R (R Z5019 u36 36) u76 76),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2189,(R (R Z5711 u36 36) u96 96),Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z6615,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z288,(R (R Z4238 u20 20) u84 84),Z7411,Z288⟩,⟨Z1341,(R Z5161 u38 38),Z1341,Z1341⟩,⟨(R u42 Z2355 42),(R Z5807 u38 38),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3248 127),(R Z6786 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4684,Z7665,(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5281 u20 20) u38 38) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6076 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,(R Z6981 u122 122),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z731 15),(R Z4917 u76 76),(R Z7807 u122 122),(R u15 Z731 15)⟩,⟨Z1970,(R Z5408 u86 86),Z1970,Z1970⟩,⟨Z2793,Z6272,Z2793,Z2793⟩,⟨Z3697,(R Z7117 u122 122),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4056 u20 20) u76 76) u84 84),Z7260,Z141⟩,⟨(R u88 (R u87 Z1162 87) 88),(R Z5048 u76 76),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨Z2240,(R Z5730 u96 96),Z2240,Z2240⟩,⟨(R (R Z3118 u116 116) u122 122),Z6656,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z344 79),Z4420,(R (R Z7473 u104 104) u122 122),(R u79 Z344 79)⟩,⟨(R Z1388 u95 95),(R (R (R Z5200 u20 20) u84 84) u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2395 u106 106),Z5833,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3269 63),(R Z6867 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z589,(R Z4737 u76 76),Z7683,Z589⟩,⟨Z1782,(R (R Z5307 u20 20) u84 84),Z1782,Z1782⟩,⟨Z2594,Z6112,Z2594,Z2594⟩,⟨Z3528,(R Z7020 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4935 u20 20) u76 76) u84 84),(R (R Z7832 u104 104) u122 122),(R (R u79 Z757 79) u95 95)⟩,⟨Z2002,(R (R Z5542 u36 36) u38 38),Z2002,Z2002⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z6412 u98 98),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,⟨Z3762,(R Z7152 u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R Z7172 u122 122),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4978 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2121,(R Z5616 u36 36),Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R Z6547 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4150 u36 36),(R Z7290 u116 116),(R u1 Z206 1)⟩,⟨Z1280,(R Z5074 u86 86),Z1280,Z1280⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5763 u36 36),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3175,(R Z6711 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4556 u36 36) u38 38),(R Z7612 u104 104),(R u65 Z440 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5243 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2478,Z5964,Z2478,Z2478⟩,⟨Z3326,Z6908,Z3326,Z3326⟩⟩,⟨⟨Z689,(R Z4797 u86 86),(R Z7754 u98 98),Z689⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R (R Z5364 u38 38) u86 86) u96 96),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u49 Z2706 49),Z6163,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3616,Z7049,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R Z7199 u116 116),(R u1 Z41 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z5006 u76 76) u96 96),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u42 Z2145 42),(R Z5659 u96 96),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u42 Z2982 42),Z6583,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z264,(R (R (R Z4212 u20 20) u84 84) u96 96),Z7341,Z264⟩,⟨Z1308,(R Z5146 u96 96),Z1308,Z1308⟩,⟨Z2339,(R Z5787 u36 36),Z2339,Z2339⟩,⟨(R u94 Z3219 94),Z6749,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z502,(R Z4604 u38 38),(R (R Z7651 u98 98) u122 122),Z502⟩,⟨Z1491,(R (R (R Z5266 u20 20) u84 84) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6036,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,Z6942,Z3432,Z3432⟩⟩,⟨⟨(R u94 Z711 94),Z4881,(R Z7776 u104 104),(R u94 Z711 94)⟩,⟨Z1907,(R (R Z5384 u38 38) u86 86),Z1907,Z1907⟩,⟨Z2766,Z6212,Z2766,Z2766⟩,⟨Z3661,(R Z7104 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4000,(R Z7237 u122 122),(R u1 Z92 1)⟩,⟨Z1082,(R (R Z5025 u38 38) u76 76),Z1082,Z1082⟩,⟨Z2217,(R (R Z5715 u36 36) u96 96),Z2217,Z2217⟩,⟨(R u127 Z3063 127),(R Z6625 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4244 u20 20) u84 84),(R Z7427 u104 104),(R Z297 u86 86)⟩,⟨Z1364,Z5178,Z1364,Z1364⟩,⟨Z2364,(R Z5812 u38 38),Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R Z6822 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4696,(R Z7671 u104 104),(R u79 Z557 79)⟩,⟨(R Z1629 u30 30),(R (R Z5287 u20 20) u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2542 49),Z6084,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,(R Z6999 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R Z7818 u104 104),(R u15 Z737 15)⟩,⟨(R Z1974 u104 104),(R Z5412 u86 86),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2803 u86 86),(R Z6311 u98 98),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3719,(R Z7131 u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4076 u76 76),Z7270,(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5053 u76 76),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u42 Z2245 42),(R Z5740 u96 96),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3122 u116 116),(R Z6664 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z374 u24 24),Z4440,Z7484,(R Z374 u24 24)⟩,⟨(R Z1393 u95 95),(R (R (R Z5205 u20 20) u84 84) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2400 u106 106),Z5855,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3273 63),Z6876,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4749 u76 76),(R Z7687 u122 122),(R u15 Z619 15)⟩,⟨(R Z1789 u36 36),(R (R Z5311 u20 20) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6131 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,(R Z7026 u122 122),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4941 u76 76) u86 86) u96 96),(R Z7837 u116 116),(R u15 Z761 15)⟩,⟨(R Z2025 u104 104),(R Z5551 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,(R Z6447 u122 122),Z2859,Z2859⟩,⟨Z3767,(R Z7156 u104 104),Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39311 ok39311)
