import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s31433 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359023) (lf 936856485773312038) (lf 90117)) (node (lf 4362346525) (lf 113259361976336) (lf 4362346525) (lf 4362346525)) (node (lf 1597507) (lf 138552693194836) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 6936606350433440595976) (lf 7315742795) (lf 7315742795))) (node (node (lf 92368641532038) (lf 3342685) (lf 8117414167024857743410) (lf 92368641532038)) (node (lf 11342766217) (lf 13825064984) (lf 11342766217) (lf 11342766217)) (node (lf 1071971074416656582) (lf 8043744292016778559552) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68727329415221) (lf 882808890184925192) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114908697059465) (lf 107214866432024) (lf 1099008064604766316) (lf 114908697059465)) (node (lf 64325524299827) (lf 10469605404) (lf 64325524299827) (lf 64325524299827)) (node (lf 5839151127) (lf 1062924286098661384) (lf 5839151127) (lf 5839151127)) (node (lf 9298289549712696230074) (lf 1098986070614114316) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 138551552344116) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 8043735271623384268840) (lf 1531963) (lf 1531963)) (node (lf 17248788689) (lf 936842187357421610) (lf 17248788689) (lf 17248788689)) (node (lf 2105597) (lf 9002947938064399990804) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1204363) (lf 3359035) (lf 891820489767960618) (lf 1204363)) (node (lf 1400995) (lf 7084387473004291375120) (lf 1400995) (lf 1400995)) (node (lf 5302181895) (lf 1135002771930906670) (lf 5302181895) (lf 5302181895)) (node (lf 13429788193594314408036) (lf 9002677715489687502856) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 3441009) (lf 9002920932959310135346) (lf 13624500363)) (node (lf 1053937981793255562) (lf 7516618776) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027448465) (lf 981902372551442508) (lf 14027448465) (lf 14027448465)) (node (lf 136905641205973) (lf 8707800026287440527368) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10134659219) (lf 10940022812) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 981870486713958428) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120868889) (lf 936825694683004940) (lf 8120868889) (lf 8120868889)) (node (lf 139105067180253) (lf 9002749779680795328532) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85835946946058649289785356) (lf 116559171977292) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150620029098) (lf 136351119769646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 107764958773298) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 891802890870849572) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 107764756480048) (lf 10000375941)) (node (lf 56628540137479) (lf 8043735258429244735504) (lf 56628540137479) (lf 56628540137479)) (node (lf 99740291233317385855918146) (lf 105558217064500) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943791) (lf 6789149491433807593480) (lf 16040943791) (lf 16040943791))) (node (node (lf 85771571798148) (lf 3187075) (lf 1098986073566904376) (lf 85771571798148)) (node (lf 1071961176664260774) (lf 116553870311448) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 9150566958536455831630) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 7674584201973245181964) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840616371454885892) (lf 12215148598) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 9298122869240100470812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 909808494965243924) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513899808129212) (lf 6936777493816350752788) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386137229) (lf 1117010368419266646) (lf 103914386137229) (lf 103914386137229)) (node (lf 11658900734477227950108) (lf 12214730806) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315693605) (lf 111063828521034) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 7674674287159932289060) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 936859778536783920) (lf 13355835527)) (node (lf 26940786663461) (lf 981870486713761816) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132727140365) (lf 9298276005921082507318) (lf 51132727140365) (lf 51132727140365)) (node (lf 7986896947) (lf 936823494652854280) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892968591) (lf 878297594512916496) (lf 1062958376864809030) (lf 13892968591)) (node (lf 1466419) (lf 136347495825432) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 1135043453861691504) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114361) (lf 6936777489418304241676) (lf 16712114361) (lf 16712114361))) (node (node (lf 12282159239) (lf 1597552) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119897) (lf 819747494782468136) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839492372788973043788) (lf 990882084351082532) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2105583) (lf 882808890990231572) (lf 2105583) (lf 2105583))) (node (node (lf 188431) (lf 702640710196887568) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 13825065036) (lf 1564859) (lf 1564859)) (node (lf 1892551) (lf 990902975072010314) (lf 1892551) (lf 1892551)) (node (lf 3178789) (lf 9003001990056021557284) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 9002947947960004640806) (lf 548875)) (node (lf 10805813393) (lf 9664593936) (lf 10805813393) (lf 10805813393)) (node (lf 1614019) (lf 138552827412566) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 6051198663690790535176) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033271307) (lf 3228003) (lf 936856486578618418) (lf 5033271307)) (node (lf 12416524425) (lf 917528) (lf 12416524425) (lf 12416524425)) (node (lf 1071970524325265550) (lf 9298276011418640646208) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528305913909) (lf 8707709954294892953608) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114909770817673) (lf 13086851096) (lf 9003074068540780544074) (lf 114909770817673)) (node (lf 33538930286629) (lf 119857237147676) (lf 33538930286629) (lf 33538930286629)) (node (lf 135254360342726) (lf 666609717040283660) (lf 135254360342726) (lf 135254360342726)) (node (lf 68727329366109) (lf 8707800028486463782924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 1116999922186387510) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 981877085260431400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181671584) (lf 105015306240048) (lf 17181671584) (lf 17181671584)) (node (lf 2105537) (lf 6789149506826970382372) (lf 2105537) (lf 2105537)))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 107764085309488) (lf 7158066364012550996100)) (node (lf 10773348927599102173218) (lf 864770300809052176) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 98531217821735768159698950) (lf 927837185985052718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 138554371817700) (lf 6567779555349635563528) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9887580933094851559428) (lf 3539313) (lf 9003001997752602951730) (lf 9887580933094851559428)) (node (lf 26941189349415) (lf 100060658843672) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020456222141603906) (lf 119854284357708) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863572) (lf 6051198665889813790732) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013723795) (lf 878301993364799516) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 7822257242551085383708) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 1098955282677751820) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719069) (lf 7453232284685629177876) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663780156267462668) (lf 119859854393420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 12885426228) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 107764958822456) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 6789203550022498926628) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 1098981670956531760) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 9150548910053085855760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 1116998268757737524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1076488969238724782) (lf 9002758780282980319240) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5301739535) (lf 3416479) (lf 909834889485434940) (lf 5301739535)) (node (lf 26941189333009) (lf 138546787221528) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820755) (lf 9298276019115222040654) (lf 6241820755) (lf 6241820755)) (node (lf 16577880247) (lf 7674593209172499939340) (lf 16577880247) (lf 16577880247))) (node (node (lf 954848892909928580) (lf 13087801408) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813337) (lf 100066832859176) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020867820241050) (lf 1062930883168428052) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1056887) (lf 7674647256766074994708) (lf 1056887) (lf 1056887))) (node (node (lf 6936696433977169445004) (lf 136352529055856) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105565801365660) (lf 12482871354) (lf 105565801365660) (lf 105565801365660)) (node (lf 1876165) (lf 120959433957468) (lf 1876165) (lf 1876165)) (node (lf 3375389) (lf 8117414159328276348964) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3211609) (lf 990906273405468720) (lf 1122313)) (node (lf 26940786663433) (lf 92362466721816) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 9298023806540972556346) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 6789203534629336137736) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 954852740864573456) (lf 990902981850005578) (lf 26939175854089)) (node (lf 92487031319405306755432466) (lf 7084306414808068325404) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206597) (lf 666607515869544456) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615707) (lf 882806691430072332) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910037) (lf 16913031292) (lf 1677910037) (lf 1677910037)) (node (lf 66524279021593) (lf 7822239234749645635624) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353243) (lf 105014500917286) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 8707709960891962720276) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 92368640737296) (lf 1319063) (lf 1319063)) (node (lf 35738222010417) (lf 917580) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577781959) (lf 990906273606893648) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 107763279986726) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 6936777505910978658346) (lf 1138821)) (node (lf 1319057) (lf 7084333429808762830864) (lf 1319057) (lf 1319057)) (node (lf 125358554259650) (lf 16643981424) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943787) (lf 6567707497755597504520) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3178861) (lf 1098986073164251186) (lf 9597722763)) (node (lf 10994736874783047434250) (lf 864786790262095896) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535523155985) (lf 113257214492748) (lf 44535523155985) (lf 44535523155985)) (node (lf 112434528969722038816768052) (lf 936856483760046088) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936836693155233932) (lf 117660831105048) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64325255864357) (lf 783712100559470620) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108003719927611542) (lf 105012756086796) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792889672658419804) (lf 6125057704176870785044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 927848738507571264) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 102266258800686) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 103360468844592) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 9002758795676143108132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 107764488011824) (lf 2483101701)) (node (lf 125355601207458) (lf 981863889644388368) (lf 125355601207458) (lf 125355601207458)) (node (lf 1035941177349128326) (lf 9298276001523035996206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16913375460) (lf 7305649318299359805448) (lf 16913375460) (lf 16913375460))) (node (node (lf 9887797112474236461060) (lf 3342709) (lf 8707709980683172020280) (lf 9887797112474236461060)) (node (lf 61026049810471) (lf 105558217064472) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222074355730) (lf 8043735292514105196622) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 6936642381429482881036) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 1116999920441557020) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 9298023790048298139676) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 765693306889125908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224522429) (lf 846758097833033748) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572230805) (lf 1117005970372755534) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504349) (lf 14362001460) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925315) (lf 107764756766780) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 7453286336677250744356) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 115461874925616) (lf 4764803079)) (node (lf 100616656707719) (lf 1116971880479064080) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 113257214492724) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577312605488510795824) (lf 8707628889501600137224) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5301985295) (lf 3359103) (lf 1062957276816310332) (lf 5301985295)) (node (lf 62125695688721) (lf 981901273039798296) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995624981) (lf 981901274516242516) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 107761535156236) (lf 2039929) (lf 2039929))) (node (node (lf 116558702747780) (lf 13826023502) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524816023607) (lf 113260972589096) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 105014366699556) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 6936804515414115024916) (lf 1007727) (lf 1007727))) (node (node (lf 8117414155484147122316) (lf 79168327057424) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138551150198940) (lf 12885524544) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906676901) (lf 134153573490804) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 909834887874822180) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2751668233) (lf 3391835) (lf 1062970465587003440) (lf 2751668233)) (node (lf 31338833158153) (lf 981877083783626776) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967755) (lf 1116998268757835840) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880275) (lf 8707664918298619166728) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398537) (lf 107212048302096) (lf 990906280384888912) (lf 44533509398537)) (node (lf 1089973376418857106) (lf 8043537106642709839900) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653364932) (lf 738665112055087112) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980599019) (lf 7674692288364302270476) (lf 16980599019) (lf 16980599019))) (node (node (lf 3825410057) (lf 927848737299611694) (lf 3825410057) (lf 3825410057)) (node (lf 136902151184567) (lf 7896071247040891846696) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353237) (lf 107764958674982) (lf 16980353237) (lf 16980353237)) (node (lf 1153058960071049406) (lf 936856484565352468) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1269903) (lf 8043537100045640073232) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268019740704) (lf 117661569302606) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16711983273) (lf 1062964968028889170) (lf 16711983273) (lf 16711983273)) (node (lf 3260711) (lf 882803394639970342) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 882806693443338282) (lf 1138823)) (node (lf 352291) (lf 864770297587728400) (lf 352291) (lf 352291)) (node (lf 1026937276495052932) (lf 837765192095268910) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224444023324234301610) (lf 7305577260705321746440) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3342701) (lf 7674755359649806499890) (lf 11476787339)) (node (lf 129205167055019) (lf 105557411659800) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965261) (lf 981901273039798348) (lf 7583965261) (lf 7583965261)) (node (lf 136905641320661) (lf 8707754990291166740488) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422724115) (lf 136352529055768) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 837755296490618908) (lf 64325524299797) (lf 64325524299797)) (node (lf 712729) (lf 107764958461964) (lf 712729) (lf 712729)) (node (lf 114852675792886373586534460) (lf 6936714443421567451156) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 107215269527616) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109995) (lf 116559910174766) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 115461539381296) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 801730896981262372) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 945857082320945200) (lf 9463472261)) (node (lf 30239724216359) (lf 8043708236831480463376) (lf 30239724216359) (lf 30239724216359)) (node (lf 581641) (lf 1116992771199516724) (lf 581641) (lf 581641)) (node (lf 7584210991) (lf 8707601867903835865096) (lf 7584210991) (lf 7584210991))) (node (node (lf 702640716170477700) (lf 3424633) (lf 936856486981271608) (lf 702640716170477700)) (node (lf 131403384971431) (lf 105560632983576) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361361107) (lf 963883577471844430) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986798679) (lf 9002677717688710758412) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 963877533915988008) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 7896161312436369653788) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439131) (lf 828743701672427540) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104127525053) (lf 990873288056373268) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521223348365) (lf 1117009268907638868) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311925) (lf 16912449588) (lf 68723839311925) (lf 68723839311925)) (node (lf 1597603) (lf 1098981670956818492) (lf 1597603) (lf 1597603)) (node (lf 3522833) (lf 8707664933691781955620) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 936857579513495600) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 85765396856856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625469003) (lf 864791189114060854) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990771) (lf 846751500763267080) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 3506559) (lf 9003002003250161090620) (lf 13892722831)) (node (lf 62126769446929) (lf 1117010363385823256) (lf 62126769446929) (lf 62126769446929)) (node (lf 7852433429) (lf 1117010363386036310) (lf 7852433429) (lf 7852433429)) (node (lf 136905775554745) (lf 990868890009862156) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838659591) (lf 14362894422) (lf 5838659591) (lf 5838659591)) (node (lf 35737953542169) (lf 11275206696) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718556749) (lf 891802892548751396) (lf 68725718556749) (lf 68725718556749)) (node (lf 909407) (lf 7674674278363839266836) (lf 909407) (lf 909407))) (node (node (lf 778273) (lf 981863889643962384) (lf 778273) (lf 778273)) (node (lf 516155) (lf 119859653066816) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1062958370959122502) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 1062957275205697572) (lf 3440927) (lf 3440927)))) (node (node (node (lf 756683911430455428) (lf 3178845) (lf 882806693980209202) (lf 756683911430455428)) (node (lf 92919941079177) (lf 12214255640) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967695) (lf 7896161332227578953792) (lf 131405666967695) (lf 131405666967695)) (node (lf 16309182643) (lf 7453313342881852227592) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072136) (lf 1597464) (lf 1062964973934575698) (lf 82209907429036952849072136)) (node (lf 31339638579221) (lf 10469408796) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 107761267105800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315707) (lf 936856484028481548) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 1116999921649516590) (lf 6107144219) (lf 6107144219)) (node (lf 136352328261814) (lf 92366493548584) (lf 136352328261814) (lf 136352328261814)) (node (lf 1135028616763703452) (lf 1062954526560845862) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034801) (lf 1098986071150985236) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564815) (lf 100065222246416) (lf 1564815) (lf 1564815)) (node (lf 1153027620231151800) (lf 117661971955796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136354878750888) (lf 1099008059235991647) (lf 136354878750888) (lf 136354878750888)) (node (lf 3195179) (lf 7674674288259443916838) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 1062957275339915302) (lf 90119)) (node (lf 2214797329) (lf 116557896908816) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 119861129461846) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 882782501905465352) (lf 7315742763) (lf 7315742763))) (node (node (lf 92368641532036) (lf 3318163) (lf 9002857882564526833714) (lf 92368641532036)) (node (lf 101716168319113) (lf 14227767320) (lf 101716168319113) (lf 101716168319113)) (node (lf 936862535504150670) (lf 963875880890449984) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727597867093) (lf 7453331357280361742344) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88520417976457) (lf 105564055535640) (lf 8707773038774536716358) (lf 88520417976457)) (node (lf 29140480991253) (lf 113260167282716) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 1098953083654234120) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 7674737324360576057356) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 878307492667850806) (lf 14698127515) (lf 14698127515)) (node (lf 33539064487979) (lf 954855487496159272) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832771233) (lf 945849386612178986) (lf 14832771233) (lf 14832771233)) (node (lf 17249050817) (lf 9003074038853966594068) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335435) (lf 3391803) (lf 936856486041747498) (lf 1335435)) (node (lf 1466531) (lf 7600923328666862616592) (lf 1466531) (lf 1466531)) (node (lf 6912925767) (lf 7822284274044454305838) (lf 6912925767) (lf 6912925767)) (node (lf 13429734148749317144652) (lf 6125057697579801018376) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7748569357542543196210) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 136347495333912) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14027440272) (lf 117655261069388) (lf 14027440272) (lf 14027440272)) (node (lf 139104664461525) (lf 9002947931467330224136) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10403094675) (lf 10469531676) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 85769423585308) (lf 65424633258023) (lf 65424633258023)) (node (lf 991257) (lf 945832893937762316) (lf 991257) (lf 991257)) (node (lf 139105067180221) (lf 747678905225494548) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127537679366701088780) (lf 116561319460940) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227824150620029082) (lf 138550143057966) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 107764085678130) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 936838887815643172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 909830483788398640) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 9150539902853831098384) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 954868679756480564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 882796795556839432) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 3219847) (lf 7674737348549831868472) (lf 1140973579)) (node (lf 1071961176664260750) (lf 117653516156952) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206032956583854226) (lf 9298140911126400680014) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 9002749775282748817420) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 13087719478) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 981870488190664732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 936830092729516052) (lf 138003407855771) (lf 138003407855771)) (node (lf 9335178535360133824700) (lf 882803393432010772) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572181645) (lf 1135024766928781398) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187741) (lf 136351656640566) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564517) (lf 114362363404368) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 9002839860469435924516) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 1062960569982206000) (lf 11208417415)) (node (lf 31338833174565) (lf 85769423388696) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162573) (lf 7600923351756606799930) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255332435) (lf 945830694041813000) (lf 8255332435) (lf 8255332435))) (node (node (lf 7600842263877932630150) (lf 864780748316999696) (lf 1098987173883838534) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 138546787516440) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319301) (lf 13154902111) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249018041) (lf 882803392895139852) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642887) (lf 16644333688) (lf 14429642887) (lf 14429642887)) (node (lf 35737953443865) (lf 864783491727261736) (lf 35737953443865) (lf 35737953443865)) (node (lf 12839352759550854397980) (lf 1062939679261450276) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105535) (lf 7305757411287486660628) (lf 2105535) (lf 2105535))) (node (node (lf 778255) (lf 7084252365015470014480) (lf 778255) (lf 778255)) (node (lf 1564855) (lf 14227767372) (lf 1564855) (lf 1564855)) (node (lf 1892519) (lf 1062960569982378058) (lf 1892519) (lf 1892519)) (node (lf 3195173) (lf 9003074047650059616292) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3162419) (lf 846770192460939306) (lf 286739)) (node (lf 12953329821) (lf 136349106503696) (lf 12953329821) (lf 12953329821)) (node (lf 1630403) (lf 14630649946) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 6124985639985762959368) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885804043) (lf 3260771) (lf 945863685833375794) (lf 2885804043)) (node (lf 828755251310133384) (lf 16643981336) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712209) (lf 954876376337989708) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 9002857859474782650376) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 720655664502898824) (lf 113262784528408) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538930286613) (lf 10469900316) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211594469526) (lf 738667311078342668) (lf 118211594469526) (lf 118211594469526)) (node (lf 68727329366077) (lf 9002947933666353479692) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 864793393975787578) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 9298140890235679752232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140752254009504) (lf 105015708942384) (lf 140752254009504) (lf 140752254009504)) (node (lf 3162371) (lf 6936723459416915230756) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3350935) (lf 936846584397054000) (lf 1089541)) (node (lf 10773348921001831055364) (lf 9150449830861283524624) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023109831) (lf 954858786031042606) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906717924) (lf 6789140484234552836104) (lf 15906717924) (lf 15906717924))) (node (node (lf 9887797105876965343236) (lf 3178869) (lf 9003074055346641010738) (lf 9887797105876965343236)) (node (lf 26941189316623) (lf 954863182198259736) (lf 26941189316623) (lf 26941189316623)) (node (lf 102157552558725185994768402) (lf 1117012562409111628) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1117027414004498644) (lf 666609713886167052) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161207443) (lf 878307490923020316) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 9297996768450533867548) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694859) (lf 738671709124853780) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719037) (lf 9002758786880050085908) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736230924) (lf 10939662412) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026805) (lf 622644) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 107764488331320) (lf 1892547) (lf 1892547)) (node (lf 3260685) (lf 6936777502612443775012) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3260747) (lf 108864805060656) (lf 13221798021)) (node (lf 100617059377319) (lf 9298122862643030704144) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314800843) (lf 1135012667535654964) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722499121) (lf 765686706665242632) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5301723147) (lf 3473789) (lf 936856487249707068) (lf 5301723147)) (node (lf 62125695688745) (lf 954876376337989656) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852433491) (lf 8043744303011894837332) (lf 7852433491) (lf 7852433491)) (node (lf 16577781975) (lf 801717702841729036) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747794) (lf 1335372) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279136309) (lf 102265856147496) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020867820175514) (lf 1098983322371915796) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1056879) (lf 7748434233061047418900) (lf 1056879) (lf 1056879))) (node (node (lf 8117288054694580748428) (lf 1135043458626453624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138551351550138) (lf 116560715481146) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876133) (lf 120959433171036) (lf 1876133) (lf 1876133)) (node (lf 3391773) (lf 8707709969688055742500) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3277145) (lf 1062963868517138480) (lf 22541666230281)) (node (lf 31338833174537) (lf 864783491727163416) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 9150539925943575281722) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 882803392626704392) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175837705) (lf 954870333050617872) (lf 1062960575888064586) (lf 26939175837705)) (node (lf 837769598262853778) (lf 756690504405811228) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330671253) (lf 860268901815189512) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 7674674273965792755724) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 864786790463569966) (lf 31337759285257) (lf 31337759285257)) (node (lf 94300641405253634983526424) (lf 8043600163634562908200) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832853149) (lf 860285396503117862) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 9002857866071852417044) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 7084306408210998558736) (lf 1319055) (lf 1319055)) (node (lf 96716463925156082222497824) (lf 16643981388) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16577781927) (lf 1062963868517261392) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 936839987327270950) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 882803394908405802) (lf 1204357)) (node (lf 1581217) (lf 7895990169053459496976) (lf 1581217) (lf 1581217)) (node (lf 116561454579844) (lf 16912449648) (lf 116561454579844) (lf 116561454579844)) (node (lf 16846250187) (lf 6789068426640514777096) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403029131) (lf 3244397) (lf 7748524321546269409330) (lf 10403029131)) (node (lf 10994736881380117200906) (lf 1116988373152940056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7583965263) (lf 1117005965339246668) (lf 7583965263) (lf 7583965263)) (node (lf 112434676543674628493180980) (lf 1062957273326649352) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 936836693155233928) (lf 119859854393368) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325255864341) (lf 6715398554930970476572) (lf 64325255864341) (lf 64325255864341)) (node (lf 712789) (lf 860285394758287372) (lf 712789) (lf 712789)) (node (lf 114852675792889672658419772) (lf 738671705970737172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944730714125) (lf 954870336271843392) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 105564793733166) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 13154902064) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 6567806592340562624548) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 891813885987192880) (lf 1409392645)) (node (lf 1026913085091496068) (lf 79172354015248) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1035945575395639430) (lf 864791188308672564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 7453223270889304653832) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 3252619) (lf 9002857885863061717048) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 927847081589604376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410953392339) (lf 954876378217087054) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147507) (lf 882786900220477452) (lf 8121147507) (lf 8121147507))) (node (node (lf 7748434236364146507923) (lf 1135014318951071772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 963856087936237596) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 105013292957716) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527069) (lf 107762072027156) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 103914386186381) (lf 1135020368882270286) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 14630469684) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925283) (lf 909830485197799484) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 7674647265562168016932) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 120959433146416) (lf 4765048839)) (node (lf 100617059360903) (lf 9298275985030361579536) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173196812426) (lf 963886874261880884) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111225898279995991998988336) (lf 9002776794681489833992) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731956875) (lf 3383707) (lf 1098986073835339836) (lf 9731956875)) (node (lf 35737416572945) (lf 116555749425176) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135158293) (lf 9150566961834990714964) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131065) (lf 909804095509233676) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237015) (lf 14228414548) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 116559507521576) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605901) (lf 828752497765449764) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007711) (lf 882806691966943252) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615890572) (lf 864770297587499024) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138551351550108) (lf 113262583201856) (lf 138551351550108) (lf 138551351550108)) (node (lf 16443547845) (lf 134153572876383) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 936856485639094308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79790579942186610048679940) (lf 3473755) (lf 1098999263142838320) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 1134999473395925016) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858300559) (lf 1135012667535753280) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880243) (lf 9002812823478508863496) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 107212852920344) (lf 1062963874422947920) (lf 82209907356971112272592904)) (node (lf 8929061901273685835922) (lf 756690506821730332) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 860278797419986952) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599003) (lf 8707709956493916209164) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 963877534318641198) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136901614297257) (lf 8043645199630836695080) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832803997) (lf 107763280371750) (lf 14832803997) (lf 14832803997)) (node (lf 8658067577) (lf 945863683820109844) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 9297915697060171284496) (lf 1564827) (lf 1564827)) (node (lf 106115557171361) (lf 13825343566) (lf 106115557171361) (lf 106115557171361)) (node (lf 16644882660) (lf 1098993765584724050) (lf 16644882660) (lf 16644882660)) (node (lf 3326247) (lf 8707664934791293583398) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 7674674290458467172394) (lf 1204359)) (node (lf 417827) (lf 927820693310439440) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 864786790262145070) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 7453151213295266594824) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3285391) (lf 7748542335944778924082) (lf 13624270987)) (node (lf 129205167022219) (lf 5100699672) (lf 129205167022219) (lf 129205167022219)) (node (lf 5436448785) (lf 116555749425228) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 9002902895471056437256) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570207763) (lf 138551552344088) (lf 5570207763) (lf 5570207763)) (node (lf 64324987297813) (lf 864776894657495068) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120885273) (lf 107761535541260) (lf 8120885273) (lf 8120885273)) (node (lf 139105067245805) (lf 882795696850501652) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 1116999922857476160) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109979) (lf 117659421818926) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 129755190755376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 828752495148138532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 990893079265738800) (lf 10000343173)) (node (lf 56627600613383) (lf 9150512881256066826256) (lf 56627600613383) (lf 56627600613383)) (node (lf 663561) (lf 864793387331960884) (lf 663561) (lf 663561)) (node (lf 7449927727) (lf 9002749773083725561864) (lf 7449927727) (lf 7449927727))) (node (node (lf 79174300680324) (lf 3449251) (lf 945863686236028984) (lf 79174300680324)) (node (lf 131403384971407) (lf 1116998268757737496) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361377491) (lf 9150548944137946316878) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798647) (lf 738667307924226060) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 11678277678) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 954848890426392604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 107764958527508) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131228) (lf 1062930883168043028) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914654638229) (lf 1135023667417153620) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311901) (lf 105565330604086) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 108864806051910) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 9002812838871671652388) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 945864778902454320) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 864776894657298456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688525) (lf 7822284278442500816950) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 107761266720776) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 107212047581200) (lf 9003074060844199149628) (lf 11745222795)) (node (lf 11215908654132681310224) (lf 1135024762163740696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 64327672045589) (lf 1135024762163953750) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130745) (lf 1062926485121531916) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838921751) (lf 14631067738) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023605) (lf 136350717116456) (lf 66524816023605) (lf 66524816023605)) (node (lf 51132995575837) (lf 909817291058266148) (lf 51132995575837) (lf 51132995575837)) (node (lf 115457138689183988937637950) (lf 8117396136133673811988) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221207) (lf 1134986279256260624) (lf 221207) (lf 221207)) (node (lf 516151) (lf 12885819456) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 1098987168514957382) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 1098986072224727076) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79174032212100) (lf 3244381) (lf 7748461271151486107698) (lf 79174032212100)) (node (lf 11342766245) (lf 12482723864) (lf 11342766245) (lf 11342766245)) (node (lf 131405532717255) (lf 954868681635692608) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 7674674271766769500168) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849055752) (lf 107214061027352) (lf 1098993770953605202) (lf 82209907429036952849055752)) (node (lf 64325255864371) (lf 100066027552796) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653250196) (lf 909801897895477256) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846250203) (lf 945863683283238924) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 1135014320159031342) (lf 6107389979) (lf 6107389979)) (node (lf 136351858475176) (lf 1116985074618302504) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 1098983323579875366) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 9002902902068126203924) (lf 8658034753) (lf 8658034753))) (node (node (lf 855771900466610318) (lf 102264245534736) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 9445602264933595545760) (lf 119860995244116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16644882600) (lf 5460866824533992112136) (lf 16644882600) (lf 16644882600)) (node (lf 3244331) (lf 8707691956389057855526) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 8707773021182350671910) (lf 155655)) (node (lf 4362346521) (lf 117657408552976) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 14362214486) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 7305541231908302716936) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3514795) (lf 891820490304831538) (lf 1138699)) (node (lf 12416524453) (lf 14362001432) (lf 12416524453) (lf 12416524453)) (node (lf 1071971074416656526) (lf 9150548936441364922432) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727597867061) (lf 7674692286165279014920) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697043081) (lf 107215269134360) (lf 8707809069770579001418) (lf 114908697043081)) (node (lf 64324987412517) (lf 116558702215196) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 1098983321566609416) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019261) (lf 7748569336651822268428) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550627475) (lf 954870335600754742) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 9298113868637915480104) (lf 32439015923739) (lf 32439015923739)) (node (lf 17181671632) (lf 990885382885965866) (lf 17181671632) (lf 17181671632)) (node (lf 2105593) (lf 747687701318516772) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597579) (lf 3440955) (lf 828760191729549360) (lf 1597579)) (node (lf 1351717) (lf 7896071233846752313360) (lf 1351717) (lf 1351717)) (node (lf 56630151012359) (lf 7896071250339426730030) (lf 56630151012359) (lf 56630151012359)) (node (lf 13429788191944845590604) (lf 6272631650169745866760) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1155085) (lf 3482023) (lf 8117504239017405317170) (lf 1155085)) (node (lf 8633913991695749628042) (lf 138546787024920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 1117010363385823308) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 9003001974662858768392) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013707411) (lf 13087506460) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 1134992876326256668) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248285167640) (lf 990868890211549196) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 139105067049149) (lf 6567788569145960087572) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280084) (lf 117653516156963) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 12214255668) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 936846585403932722) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 1062939679261065252) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 990895278289027120) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 9298113855443775946768) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99740291179273090748661770) (lf 963875879145439284) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 7674593206973476683784) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973575) (lf 3375485) (lf 8707755016679445807160) (lf 1140973575)) (node (lf 1071961176664227982) (lf 119852807847960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 1117005965339525198) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 6567788564747913576460) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670533) (lf 12483584058) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 95668786282536) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241098) (lf 945837291984273428) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872510601273245884) (lf 7305712375291212873748) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719730837) (lf 1117012567442522202) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472891) (lf 138550679928886) (lf 139101174472891) (lf 139101174472891)) (node (lf 1941733) (lf 115461875818578) (lf 1941733) (lf 1941733)) (node (lf 3424537) (lf 882808892063973412) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 1098989367538040880) (lf 13355901063)) (node (lf 22542605918217) (lf 1116978477548142616) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625468941) (lf 7822284280641524072506) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332403) (lf 1062924286098276360) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187857) (lf 878307490117713936) (lf 936859786321461322) (lf 1187857)) (node (lf 92484965266054652776169490) (lf 1135043453861691416) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 117112149942421) (lf 860264503768612872) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284664) (lf 7674647252368028483596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429905047) (lf 16644595832) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023593) (lf 954855485616848936) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788973043740) (lf 1098968476817285156) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056439) (lf 7453331363877431509012) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 7822122127965194256400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 14362001484) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 1098989367538212938) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 828753594659766310) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 107763548422186) (lf 77978150488493595035746308)) (node (lf 1319069) (lf 138548129792016) (lf 1319069) (lf 1319069)) (node (lf 1663171) (lf 136354072559706) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 6272559592575707807752) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885902347) (lf 3309923) (lf 990899682107162674) (lf 2885902347)) (node (lf 1400875) (lf 16912449560) (lf 1400875) (lf 1400875)) (node (lf 5436465229) (lf 963883575726948428) (lf 5436465229) (lf 5436465229)) (node (lf 112434676557187077582389332) (lf 891820487486259208) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7674566190327676371080) (lf 116561319460888) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325524332597) (lf 136349911810076) (lf 64325524332597) (lf 64325524332597)) (node (lf 135254360342678) (lf 860278797688422412) (lf 135254360342678) (lf 135254360342678)) (node (lf 68727329235005) (lf 8707854071681992327180) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 878307492936286266) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 11677368366) (lf 103916399648939) (lf 103916399648939)) (node (lf 17181573280) (lf 101161445556272) (lf 17181573280) (lf 17181573280)) (node (lf 3187075) (lf 882796797435887652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1098976173398310960) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 927820693310636048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575865442498) (lf 963865985285799982) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16913375466) (lf 6936714436824497684488) (lf 16913375466) (lf 16913375466))) (node (node (lf 9887797112474236461066) (lf 3277173) (lf 882808893406150712) (lf 9887797112474236461066)) (node (lf 61026184060967) (lf 100063074762776) (lf 61026184060967) (lf 61026184060967)) (node (lf 102158438002440724053245970) (lf 1135043453861691468) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980628) (lf 6567707499954620760076) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013756563) (lf 954870333855924252) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 864776895462899740) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961290) (lf 860278798225293332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224653533) (lf 801722100888240148) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86322065875085) (lf 136352529055820) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026781) (lf 13825065012) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 945857083193573432) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 882803394505752612) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3293515) (lf 111063828348976) (lf 7231862348606289805445)) (node (lf 96218610196615) (lf 981863891120898064) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 116553870311476) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242064) (lf 882798994580127752) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3154239495) (lf 3506557) (lf 945863686504464444) (lf 3154239495)) (node (lf 35737416622097) (lf 981897974504865816) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704933397) (lf 963886876006727764) (lf 5704933397) (lf 5704933397)) (node (lf 16577781943) (lf 828739301008605196) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 1597516) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953558569) (lf 105564391079976) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126020317460381850) (lf 860278799299035172) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1056863) (lf 8707664924895688933396) (lf 1056863) (lf 1056863))) (node (node (lf 8117414157133615939732) (lf 702640708586242064) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1135012671898730652) (lf 12483166266) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443613413) (lf 129755526979692) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 9002857874867945439268) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1677860873) (lf 3293529) (lf 1098992666072973360) (lf 1677860873)) (node (lf 31339370061861) (lf 92364077334552) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929432590) (lf 954868679756578880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 7748434226463977652232) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361882121) (lf 963877532305375248) (lf 1098989372907094090) (lf 44531361882121)) (node (lf 1089973376620322978) (lf 7822176177757792567324) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206549) (lf 666607518017028104) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255135803) (lf 9002839847275296391180) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677893641) (lf 878307492130979886) (lf 1677893641) (lf 1677893641)) (node (lf 94300641436780481642561560) (lf 864783492532666408) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 139103053766869) (lf 860288695038050342) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023615) (lf 891820488291565588) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 7822176171160722800656) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 16912449612) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 1098992666073096272) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 1098969576328527910) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 9002812842170206535722) (lf 1335429)) (node (lf 303139) (lf 9150368766067990708240) (lf 303139) (lf 303139)) (node (lf 125357547602052) (lf 138555109113976) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250155) (lf 6936642379230459625480) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3260781) (lf 8117459203021131530290) (lf 11476770955)) (node (lf 90068884532267569981440010) (lf 1135002771930857496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465169) (lf 1135020364117164108) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187076642734132) (lf 1098986070345678856) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 936836693155217544) (lf 10939662360) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33538661720085) (lf 6862972507520915324956) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167513) (lf 828739303625916428) (lf 5839167513) (lf 5839167513)) (node (lf 114852675792889672658288700) (lf 6567779561946705330196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143888187405) (lf 981891934036115520) (lf 18143888187405) (lf 18143888187405)) (node (lf 138001394393259) (lf 11677564974) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 13154115632) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 6936741473815424745508) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 909828284765110320) (lf 2483134469)) (node (lf 125355399856260) (lf 7822347307946563190800) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486466157489704943750) (lf 963870381587218484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 7674584199774221926408) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321394720901) (lf 3375481) (lf 891820490707484728) (lf 86321394720901)) (node (lf 91277957943850287122137102) (lf 954868679756480536) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605092925651) (lf 9150539936938691559502) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147495) (lf 7674512144379207122956) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 11275624488) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 1134992876326453276) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 81370236190740) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527037) (lf 891794094777827348) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506572230797) (lf 963886881576763476) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860061) (lf 917556) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 936852082962071612) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 7748434241857140441124) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79187223900077411688054791) (lf 3408207) (lf 129755526299696) (lf 79187223900077411688054791)) (node (lf 6715398561535624495238) (lf 756690501989793816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162635) (lf 116555749425204) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577380161132323012656) (lf 801715503818473480) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 9731956871) (lf 3408255) (lf 9002947960054632546364) (lf 9731956871)) (node (lf 62126769446953) (lf 1117009263874179096) (lf 62126769446953) (lf 62126769446953)) (node (lf 7852499029) (lf 9298276022413756923988) (lf 7852499029) (lf 7852499029)) (node (lf 13872528070710259515448) (lf 936825693676109836) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3691192343) (lf 14228676692) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 117659019165736) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398229021) (lf 107764958658596) (lf 51133398229021) (lf 51133398229021)) (node (lf 974959) (lf 7305739396888977145876) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 79169937670160) (lf 270363) (lf 270363)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 945864779774967878) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 945863684893851684) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92918464454791) (lf 3490139) (lf 1099008059235991600) (lf 92918464454791)) (node (lf 10920724719606218145800) (lf 11677319192) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131405666967751) (lf 7896134310629814681664) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 6936804508817045258248) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429028706310520840) (lf 92369915805720) (lf 1098992671441977424) (lf 82209907429028706310520840)) (node (lf 33538930286643) (lf 9297915703657241051164) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269653364884) (lf 105012487651336) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980598971) (lf 891820487754694668) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 981891932828155950) (lf 1269787) (lf 1269787)) (node (lf 136902151184553) (lf 9298023796645367906344) (lf 136902151184553) (lf 136902151184553)) (node (lf 16980353181) (lf 945860936248999974) (lf 16980353181) (lf 16980353181)) (node (lf 8658067569) (lf 990899680093896724) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 95667175669776) (lf 1237135) (lf 1237135)) (node (lf 141300197728441) (lf 136353267253326) (lf 141300197728441) (lf 141300197728441)) (node (lf 136354878750888) (lf 1062970465587028060) (lf 136354878750888) (lf 136354878750888)) (node (lf 3375401) (lf 9002812839971183280166) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 8707691958588081111082) (lf 1335431)) (node (lf 1351843) (lf 954842291477315600) (lf 1351843) (lf 1351843)) (node (lf 5839118407) (lf 954858784151732270) (lf 5839118407) (lf 5839118407)) (node (lf 62129722712141) (lf 7674512142180183867400) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476885643) (lf 3375473) (lf 8117477217419641045042) (lf 11476885643)) (node (lf 837765199679471754) (lf 116553870114840) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843418129) (lf 1117009263874179148) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104933028069) (lf 8707773004689676255240) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570256915) (lf 756694358065217564) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 85767007666204) (lf 1499191) (lf 1499191)) (node (lf 991317) (lf 891789698409218060) (lf 991317) (lf 991317)) (node (lf 139105067245789) (lf 7674584206371291693076) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569877) (lf 1135014321366990912) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260044443) (lf 119858445107246) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 134153237332016) (lf 1892581) (lf 1892581)) (node (lf 3408135) (lf 846766893926055972) (lf 3408135) (lf 3408135)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 1062950674377408560) (lf 11074084997)) (node (lf 56628540203047) (lf 9298086833846011674640) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 954865381221548084) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 747672308155727880) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771571798154) (lf 3473785) (lf 990899682509815864) (lf 85771571798154)) (node (lf 131403384938639) (lf 1135012667535654936) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056162730178) (lf 9298122896727891165262) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 6789140486433576091660) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 1335348) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 9150539909450900865052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 107762072412180) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345131196) (lf 1098959680723877908) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914654638221) (lf 981902379597906006) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570810909) (lf 12214435894) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 108864805265478) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 6936804524210208047140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 1062958370958917680) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 85767007469592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 864791191529979958) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 891787497708060680) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 10939924496) (lf 909835989533933638) (lf 13892706443)) (node (lf 11216124835161333678120) (lf 119854284357656) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510330785989) (lf 9298276023513268551766) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249018101) (lf 1098955282677366796) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282159251) (lf 14631329882) (lf 12282159251) (lf 12282159251)) (node (lf 31339638497305) (lf 138549740404776) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718556701) (lf 936838888822538276) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 8707691946493453205524) (lf 2105595) (lf 2105595))) (node (node (lf 221199) (lf 6198808649475800924176) (lf 221199) (lf 221199)) (node (lf 516143) (lf 136352327729216) (lf 516143) (lf 516143)) (node (lf 1958119) (lf 936859779543466058) (lf 1958119) (lf 1958119)) (node (lf 3490079) (lf 8707773020082839044132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 756683911430455428) (lf 3277149) (lf 9002839868166017318962) (lf 756683911430455428)) (node (lf 101716168335497) (lf 12885426200) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813078204559) (lf 9150539929242110165056) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 8707691939896383438856) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 13086654488) (lf 1062970471492714588) (lf 79724190736521)) (node (lf 33538661834789) (lf 102265050841116) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 945830694914506760) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 990899679557025804) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 116561319460916) (lf 10537361555) (lf 10537361555)) (node (lf 1116998273120780456) (lf 1134999473396219944) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778327) (lf 107764958707754) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 7674755343157132083220) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830105) (lf 105562780467216) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231151776) (lf 14227996756) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16644866216) (lf 630578717843881992) (lf 16644866216) (lf 16644866216)) (node (lf 3309867) (lf 9002857875967457067046) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155659) (lf 3211569) (lf 8707800042780114944038) (lf 155659)) (node (lf 4362346513) (lf 119856431841296) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 136353804124246) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 7674476113383164837896) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3162467) (lf 909834888814346290) (lf 2885787659)) (node (lf 11342749833) (lf 14630469656) (lf 11342749833) (lf 11342749833)) (node (lf 1071971074416623758) (lf 1116998268758130752) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 66528306044981) (lf 8117414143935113560072) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 114909770817677) (lf 10939367448) (lf 8707854105766852788298) (lf 114909770817677)) (node (lf 64324987412501) (lf 117658213859356) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164759) (lf 1098953083654496264) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926889558125) (lf 8117504218126684389388) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111123) (lf 963877534855512118) (lf 14698111123) (lf 14698111123)) (node (lf 67623924949035) (lf 9298122875837170237480) (lf 67623924949035) (lf 67623924949035)) (node (lf 14765654176) (lf 1098971775352168490) (lf 14765654176) (lf 14765654176)) (node (lf 17249018049) (lf 6567788577942053109796) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597587) (lf 3506491) (lf 846774590507466800) (lf 1597587)) (node (lf 10773132748219717271556) (lf 8043645186436697161744) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 56630687883271) (lf 9150449847353957941294) (lf 56630687883271) (lf 56630687883271)) (node (lf 138554371817700) (lf 738665108900970504) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 42333143965709) (lf 3506545) (lf 9002947954557074407474) (lf 42333143965709)) (node (lf 1433647) (lf 864791188308672536) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 1135024762163740748) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 9003074032256896827400) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161191059) (lf 107212853116956) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 7084387479601361141788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 1062926485121916940) (lf 1794139) (lf 1794139)) (node (lf 141304224719085) (lf 882796796362145812) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280076) (lf 117660831105100) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 12482723892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1098983324385181746) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 1098968476816900132) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 1062952873400696880) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 963849492611383312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233316286277107722) (lf 105560632983604) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040714415) (lf 8707610875103090622472) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 3391869) (lf 891820490975920188) (lf 3154255887)) (node (lf 35737416622121) (lf 136347495530520) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 1135020364117442638) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 6936723446222775697420) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771907383428) (lf 12886237248) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558581) (lf 11274715176) (lf 35737953558581) (lf 35737953558581)) (node (lf 990912328639266970) (lf 990873288258060308) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1056891) (lf 7453286327881157722132) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730829) (lf 1135026965952036954) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472861) (lf 105565599039546) (lf 139101174472861) (lf 139101174472861)) (node (lf 2007269) (lf 115461875032146) (lf 2007269) (lf 2007269)) (node (lf 3490073) (lf 7674692301558441803812) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 945870276460675120) (lf 13356032135)) (node (lf 31339370061863) (lf 11274616856) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249052440094493458444) (lf 8043645209526441345082) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7718199347) (lf 1098953083654111240) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175854093) (lf 89619861962768) (lf 945866985576218698) (lf 26939175854093)) (node (lf 92487031301390908245950482) (lf 92369446043676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319253) (lf 630578720997998600) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056315) (lf 9002812825677532119052) (lf 2056315) (lf 2056315))) (node (node (lf 963870385950048390) (lf 16912769148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023577) (lf 819747496258879528) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853205) (lf 860280998456541222) (lf 14832853205) (lf 14832853205)) (node (lf 2056431) (lf 7674692292762348781588) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 7895909104260166680592) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 14630469708) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 945870277333106768) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 846767993437683750) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 1098971775351783466) (lf 1106053)) (node (lf 12953329809) (lf 783705503489703952) (lf 12953329809) (lf 12953329809)) (node (lf 1728707) (lf 138553095848026) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 666607514862911496) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3342691) (lf 1062957276145221682) (lf 5033517067)) (node (lf 10994736881380318601250) (lf 95661001654296) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62127843434573) (lf 981897974504865868) (lf 62127843434573) (lf 62127843434573)) (node (lf 112434676557187077582258228) (lf 909834885995773960) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 936828446616682632) (lf 117658683621400) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638464533) (lf 138548935098396) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254360244374) (lf 765688908842614796) (lf 135254360244374) (lf 135254360244374)) (node (lf 68726792364093) (lf 9003074034455920082956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8043618171440365453450) (lf 107215269232704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 100067235512366) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 105015977410608) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 7674593222366639472676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 846777889042399280) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 963849490866470928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 963883583311200390) (lf 1116988373153480750) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 138554371817700) (lf 882795696045195272) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9887797112474035109892) (lf 3309941) (lf 7305757431078695960632) (lf 9887797112474035109892)) (node (lf 25841409253391) (lf 1116992771199516696) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020455122562727954) (lf 7896161339924160348238) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982748884) (lf 6789068428839538032652) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161240211) (lf 963877533110681628) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 7822284264148849655836) (lf 135802102669491) (lf 135802102669491)) (node (lf 104575551798932480008470554) (lf 747678908379611156) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224653501) (lf 828743699055116308) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386186389) (lf 963883583041880142) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311931) (lf 14227767348) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 107764958855228) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 7305712384087305895972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3342667) (lf 114362363281456) (lf 2617319431)) (node (lf 127005338443943) (lf 9150566924451595370512) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 138546787221556) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242032) (lf 7305676339897124077576) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5301723143) (lf 3539325) (lf 990899682778251324) (lf 5301723143)) (node (lf 62126769446959) (lf 963886874261880856) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045651) (lf 9150548947436481200212) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 846753699786522636) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 13825761358) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558553) (lf 11274911784) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 765702102982148132) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 9002812830075578630164) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939724) (lf 9663873040) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1135012671898730652) (lf 138550948364346) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906676933) (lf 129755526299743) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 891820489365307428) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2751602697) (lf 3359067) (lf 1098993765584617520) (lf 2751602697)) (node (lf 26940786647049) (lf 954855485616750616) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858300615) (lf 963875879145537600) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662515) (lf 8117369107938839773192) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398541) (lf 89619862257680) (lf 945870284111102032) (lf 44533509398541)) (node (lf 1089971177395601554) (lf 7895963154052764991516) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 860277697908342792) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599027) (lf 882808890453360652) (lf 16980599027) (lf 16980599027))) (node (node (lf 3825410069) (lf 107214061273134) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719529) (lf 7822284270745919422504) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510733455517) (lf 860290894061338662) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958079) (lf 909834886801080340) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 7895963147455695224848) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288176160) (lf 116562057658446) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16711999657) (lf 990907373118521426) (lf 16711999657) (lf 16711999657)) (node (lf 3211559) (lf 6936777503711955402790) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 6936804527508742930474) (lf 1597573)) (node (lf 319523) (lf 819734300642934800) (lf 319523) (lf 319523)) (node (lf 1026937276495052932) (lf 819750793317351470) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772246187) (lf 882786899952041992) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3309933) (lf 9002902918560800620594) (lf 13624254603)) (node (lf 102816082649227) (lf 100059182432280) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434513) (lf 963886874261880908) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028083) (lf 7453376393276635529224) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 13087146008) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 8043564128240474112028) (lf 64325524299813) (lf 64325524299813)) (node (lf 991319) (lf 846753702135431180) (lf 991319) (lf 991319)) (node (lf 114852675792889672121417788) (lf 6789140490831622602772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537319477269) (lf 105564055928896) (lf 33537319477269) (lf 33537319477269)) (node (lf 102816351084699) (lf 113261375242286) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 111057050353712) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 882798996459175972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 936849882931986480) (lf 2483200005)) (node (lf 1368103) (lf 7896134284241535614992) (lf 1368103) (lf 1368103)) (node (lf 663623) (lf 100063074762804) (lf 663623) (lf 663623)) (node (lf 7584211023) (lf 8117306057544056471560) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 3408249) (lf 909834889216999480) (lf 702640716170477700)) (node (lf 96218744414351) (lf 981890277923356696) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211795902611) (lf 9298113889528636407886) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 8117234002149041668108) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 13087604776) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 8043708243428550230044) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 801722103908155412) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664395965) (lf 936830091722620948) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730843) (lf 981901280086278228) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977629) (lf 16643981364) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990819) (lf 990895278490615868) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 8117369123332002562084) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 134153572876336) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 10469212184) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535388921869) (lf 1135023662652096564) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577380161132188794928) (lf 828737101985349640) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 11745239183) (lf 3473791) (lf 8707854098070271393852) (lf 11745239183)) (node (lf 62125695639569) (lf 1135023662652096536) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241820693) (lf 981902374027870294) (lf 6241820693) (lf 6241820693)) (node (lf 16712130805) (lf 945832893065068556) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838675991) (lf 14362632278) (lf 5838675991) (lf 5838675991)) (node (lf 35737953542185) (lf 119858042454056) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605853) (lf 107763146154020) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 7453313349478921994260) (lf 974943) (lf 974943))) (node (node (lf 270351) (lf 954842291477086224) (lf 270351) (lf 270351)) (node (lf 532543) (lf 117660629778496) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 990900776048754758) (lf 15369543845) (lf 15369543845)) (node (lf 3408159) (lf 990899681167638564) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92918464454789) (lf 3539291) (lf 6936804531906789441586) (lf 92918464454789)) (node (lf 101716168335525) (lf 426008) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858267791) (lf 8043708263219759530048) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315699) (lf 882806691161636872) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072140) (lf 1335320) (lf 990907379896516690) (lf 82209907429036952849072140)) (node (lf 31339638579237) (lf 95667980976156) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098995421161226388) (lf 107764958429192) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315739) (lf 909834886264209420) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 107214061568046) (lf 3959660571) (lf 3959660571)) (node (lf 105565532897448) (lf 927833887450169384) (lf 105565532897448) (lf 105565532897448)) (node (lf 139103053717661) (lf 945847187588923430) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067521) (lf 1062957274131955732) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 9664102416) (lf 1564823) (lf 1564823)) (node (lf 869299194305118368) (lf 138552290541646) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15436906664) (lf 1098999263142862940) (lf 15436906664) (lf 15436906664)) (node (lf 3162411) (lf 6936804525309719674918) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3277113) (lf 9002857878166480322602) (lf 1597575)) (node (lf 1368227) (lf 79172353818640) (lf 1368227) (lf 1368227)) (node (lf 6912860231) (lf 95665028235310) (lf 6912860231) (lf 6912860231)) (node (lf 68727060930637) (lf 8707529810309797806088) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624369291) (lf 3408241) (lf 8707773027779420438578) (lf 13624369291)) (node (lf 1053944579064422562) (lf 117653515960344) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7583965201) (lf 1135023662652096588) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 9002920909869565952008) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570453523) (lf 878294296783290396) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 954848888547082268) (lf 31339772796967) (lf 31339772796967)) (node (lf 696345) (lf 909804096918732812) (lf 696345) (lf 696345)) (node (lf 139105067245757) (lf 8707601874500905631764) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569869) (lf 113262784528460) (lf 51131384569869) (lf 51131384569869)) (node (lf 7010609527555859234970) (lf 11677859886) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 134148203995184) (lf 1925349) (lf 1925349)) (node (lf 3457287) (lf 107763145768996) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 1098979471933243440) (lf 13221568645)) (node (lf 56628003266567) (lf 7896161305839299887120) (lf 56628003266567) (lf 56628003266567)) (node (lf 50033081294923) (lf 1135009369000722484) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 6567788562548890320904) (lf 16040943823) (lf 16040943823))) (node (node (lf 85771370446980) (lf 3539321) (lf 1062957276547874872) (lf 85771370446980)) (node (lf 855780147877691534) (lf 113254932774936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8043744303020015894674) (lf 981897975981359182) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130803) (lf 882795696313630732) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840614172431630340) (lf 1597492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 963856089681149980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 891794096455729172) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 6789203541226405904404) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682637) (lf 117660831318102) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658900736126696767540) (lf 116560447045686) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7852630117) (lf 111063829307466) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 882806693040685092) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 1098987168514752560) (lf 11208351879)) (node (lf 1384489) (lf 954848888546885656) (lf 1384489) (lf 1384489)) (node (lf 59929625501773) (lf 9150449851752004452406) (lf 59929625501773) (lf 59929625501773)) (node (lf 7986896979) (lf 909801896485978120) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222791) (lf 13087408144) (lf 936857587298205766) (lf 11745222791)) (node (lf 11216124826914795094032) (lf 1135026961187029016) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134705007206611) (lf 1117012562409291866) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283577) (lf 6789203536828359393292) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 1335408) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119913) (lf 7822203205952626606120) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718491165) (lf 945846088077295652) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 9002839851673342902292) (lf 2105591) (lf 2105591))) (node (node (lf 778267) (lf 85771570872336) (lf 778267) (lf 778267)) (node (lf 1581247) (lf 138551351017536) (lf 1581247) (lf 1581247)) (node (lf 2023655) (lf 945866978798223434) (lf 2023655) (lf 2023655)) (node (lf 3522847) (lf 9002947946860493013028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92368171745412) (lf 3293533) (lf 882808893003497522) (lf 92368171745412)) (node (lf 12416524455) (lf 622616) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717199) (lf 9298113881832055013440) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306159669) (lf 9002839845076273135624) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 114908697059469) (lf 107214597963800) (lf 1098999268511744092) (lf 114908697059469)) (node (lf 33538661834773) (lf 105563585773596) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839151175) (lf 990866691188293640) (lf 5839151175) (lf 5839151175)) (node (lf 16846119099) (lf 1062957273595084812) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 117660831105076) (lf 10537361547) (lf 10537361547)) (node (lf 136352328261800) (lf 927833889731887144) (lf 136352328261800) (lf 136352328261800)) (node (lf 778319) (lf 107763548807210) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 9002920916466635718676) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830097) (lf 9664299024) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231119008) (lf 136353669906516) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 6789032397843495747592) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 891820489499525158) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p31433 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x66476c523d899613647b944c1881e130291dc4d91e4d48e610e85e32366003c12d523789a643da91ac18b01a607ea3e9c8390fa548ce0bd86ed094e14c2918c6f50741105e01f8416917322ec45c522f8bc617d28f8c5d723e148b67bc84cd21f5130633c84c0a457103c20484f6898304c42605229881a185c2dd52278b56007c12d43a387c20e8a912c03d00b601e2911c603010e166c148888f0fff20ac3ff52218096106290fc1270985487600b801f00f1486e90b921980b6096a90bc5eb0bce1dc2173c21b05cd48561688c2698d72cf463583ad18f9484e20781270981484637a83a2a41f103c26047a591061e92897c21f0bc6095a400d12f1001483606382b4874b0f841d2520b87c21bd41d252098c2e028415152078ee61a1438a42c587ca0b12902c3df04160fda11ac21d0baa08d2901c2c12403191432085baa3ff08640438292a2e305c40b68eae87ff1e241ff4c499dfa3bfc22c8ef69873180c10c808722e20a4c3fb87a681e303c472b80ed1d9903c607780f11bfd2a8e797816d1cad2a5e5538a97154630cc1b38c3895470d3c1aa8c48952f2a9c5518a9706a22a628fec047028d47ee3ba8714a3f3116c87e51f78432023c1494043843a010a8fac11b006e0c6c269914f23e71ef409f47bf91061efa431c5c3042a218c42e889b11821f9c455822d06d21a42021c04304691f0641587c0a3e3012c89651ef8b4e16a43804c5f8bda317a8f6c13d034947ae2e285e3234947a625080d90909479e1ef878904260fea8f2c8a5114619528f1c78904260ff244fc8c71192227a8f0c0d702210f1e1e391df8f060ff28eec77707d9476e10783fca3b316fc0189164a2e3021c8b851d78b7e1c2c31251d58b82180c10c808722d20a448e9c7f70fc147462e585c51fb1473e748864b1cb547367cf864b1fa5472e08a87baa39346943bf8770a34308448d051bf8f1246fa8e3c17102da3d4a8e2c6db0dc61dc28e1c16d09b204fa8e0c08f0521202e2b3856918010456460880a821f04540f5810e846708740238232a37f084c2c651bd81b204328ddd1bb0b86170488051bb9fb216fc7ed51b984de09a47c64fe99f3e09947f451b7a1e616fc87a51b582621312193c3db064d46ce2e5912ca363102c03080e1086946be2e58043225946b604b844ea35718c4014817d03f546a641691a791a62002791cf1304ca3c8a3e5c8c90f95469637886ef0b75468e10791a181ae044a8cfcfa31fd6099473040c18c1e192205ec0bd0022030212cc21f04b1467604b845098bf087c62f519187be1e1c1b883fea1cb43cc8c890e4a337184c228844d00461bdc2dd519987be0ffa8cbc5c70dc217d28cac1dd01ed464e0bc8532a323117477c518f8c7208e415a513381c244ca8c6c09708a512e637b84b90a91462e87984651df146262e2860b0c55461e020913700514616376817b0711460e2b98588a3030f8437f8770882b012420a517f8d3e1cfa8bec67902620bba0e9c0d7041e042a0e8c1d103ce074a62cc36306a631623d1c7e311861e8a8bdc041028d45e608280b8a2ef01040e08146a2eb224c3f251738e1211943125171805a118c07680aaa2df1ce4316516d8b461674218516b8e12136c3495169842a00d411751678c02188a8b2c215062e08ba8b1c6030c45458605b81ad037207ea8afc39303f5224e4598892a2bb0c5c8adc70b0d2545663678165067d455e00c801100f5211642288c10fc1455601280110829454e33b86ff05e14546269811b0281453e2e1831b045d453636781650a19452e203865b023612ba8a4c1410f7b1f9c44d87bca28f211446087a6a28b1b5c36e8770a287011420a514183d607a4162876b0681054637985488297172c118408382a2004c0a540818106003c040513b881a44ea89fc5e304fe0cc4031825aa27b44dc0a3513b8c2e028422851398dfa0e8289bc123024207ea89ac4090b9e1052899c647090944c61f2864705894456204846f082a167c22842c387ca0b0a3a2c64709111d0e3a1875d0e891fce11191148f371e6c3f9484191062102897c8d3113920ee46088448f1b1e3441d512d843a08ca428c8a510a1448620491208fef23043fb483d88b2414a3c9c79310c520463c988108f231e4441e512b8bae4472406c849116621823f7c7ef11862032894c625108a2304448512791861fba892c5c70b923f6a890c5d32241448e20485c9082944862778416857f0f9415f484d881210523cbc7971099447e3f788c30ff11fb646087ec8ff722cc3fd511d843a08d23dac8a50f6918c60af8163005118b6318859f0c59446e0b0815d00510ff61ef83fca233060c2a45117818e0b3407c4c5f80ce096a557c3c304160ff21f7c3d707dd1abe09282ee8d531abc2d086a8954f2abc62f836106962a9a62fcaaf18be0d2455d4aaf86b60d1c1ac8aaea22b049433782eea22307a40f781cea21b42f422d90b691e342dc22e90be8457085411542f585ea44344788fcd05ee420a17ad111061a0bd41848fbaa21f443c18683091f4d25de3b1875d03020e8a478c2fb06223eaa470c8e113322394168896c91c323844bb82cd11e1444e7ce8305204d44368869111a2220c0418b8fa8a2233f0c17e907ca21f3e6c18b903ea21b3ef483b83052165238616782d911c1442e02f806303f5285616782d91429) (ReplayFast.packedGroup 6 0x4a82937c78124dd4b0637688b2a57f172c2fc525b8f02496a8d5c0b523550e2e0bb838a82ff05f40bf802887170ed41c551df841e477a95ec06f0ca21ee407d485590e221528f5c06f23d54aee3af87650e814ae63d78898a56f1e0437a8740a56b1e042c452b38d8e1dc2958c43f255f18f423552ad8df20e8c955c6730ee14aa6023911ca54f414c22d904ca54b1bf41d252a38de615a43a052a1818e18e48e0529f82ee0eb40d3529d87761ddc1f7529b8ece0e921c5c6eb07154a66306829ea52f174c20c52958eee4a4e1f787172523226c417528f9066228c328528d808a104a945c2bf058a1904151528983ba49da943d1a70f614a162b48588a5071bb421f8532a503122c2c2527f8f7203da93ec6ff0a991aee08a87df05ce1aec31a8888a4f7004c1775279808202e293bc3ef24be03da932c61f0eea157c0bc86e9087e1c5c9328532a4eb21bc3e448cf8e2e1f4e3e988cea32b46540d352738bc60962938c5cf082149be10685750b1549b6106858ca4d717b4219526982f2155c933c6e90a65499641588cc8e97063437f854a8caf04e40d246518cae1d2c3285263840249863be83eea4bf1edc41a525d81ae0b0a92dc57524594966351873aa4af03242355243906e22a291ec2110b1148ce108858c8f8f1f1c41a522d841a1622911c4a70a61486e3dc80f8a41b214c3d852038c8e0b0a15ac63d056947e691e9056a3eb172420851eb81f21ee432a43ff87be0ffa8eec7ff0fb946ce02391b280af015c02c81faa3871e543ed488b83ca222a8e0c0f70ca61ee63dc88a880f3006403c51b98dd222ca8cdc0c901f1464e01e91b2a31f036c15f518b826219e4178517f87ca490a8b0c04122c145ce10c9222a2d70f949015165843e486a431c31110c5457691e922c9fd346e47f4514f805e470a8a0c5bf22d5445e2e1915ca1e316fc8b948d98596463a46bd18b21e123562bd923291a711748fc48d187ba4832464c21f23d5231e1eb91dc918708548fa48c18c0a4702459c57b232522b60f69140914b00dc8a748858b864592441c40d233521d63bf917e85cb086c1724227842a089a1f8c3d707e10ace1ee82b2851f0864147429384320a4a14ac21905290a4610c8290889310142244839840e445a194c3db0651092610b8248848b085c1224247842e091a121c21704850ad61ee82b4888b1014222432587b60c92116c215045908a610a8228845f085411742e984360ba21f6c3d707d90fae1eb83ea895b101c2564429880610a2254c407095112c620384b08957101c255452f8af614ba299c57b0a6511ae2bf846a8a5b15ec29647d590721f5241bc839106d1ee641c87b883cb22140f247d1910a1f4242cc88510b120ae44288748f6f22143db47c7910a1f1a006c82b00191fae41587ea8f5f20ac3d74815905620523cac8830f2921fe441887e90db220c43647ad91061eb2432c88310c91e664528798914722944514857914a215a401c8a51005226e46488c690e3232443848239192208a444c8d311111e76469879c90df234c437485391a6214a410c8d31041205e4698816911f226c456487d913621f2435c89b10d520a644d8828903f226c40f487b916621ea424c8b31091202645988088f5322cc3d44869918621a2403c8c3100d1f7e46087de8f1723043c5485d918221723adc8d70eb5223646a875a911723643ad488991a21d6a2cdc88b0b35221e444859a8fbf221c2cd47dd911e166a3edc88d0b3507963ee81e48fb31f6c0f247d58fbe07923cfc7d903c91e763ea81e480ab1e7402a47998f3e0152006c79900191e563ca800c8f1f1e3c006478b8f16003292ac04909d610621c4c3d907110e2e1ec838a8a6315ec298446d8afe11b2221c4050885111e20284468883101422044af880e12ba918c27b247148961f09230882f102420b427984f248921ffc21307fd486610f9218a44310249105229844248a2908c3e12421487e207921ea3a317248e851f78c0a47da929c20f23c146b620691aca36b19e48da518d881a46328b4c5c122d1460e1069182a44f01748b651538446454a8c2c3d92309052e10e814aa33b10348ce4415881210528a1c409228544e61f09138a24b172c89242c187ca0b02118c21d04610a76110829c85430884150429f84420a7a209c40908251066204841888231024208444f881a113a226c40d08991abe11186ae867b0f8c19e434187c60d021a1c3e3068512f620784bc874f0f841d343a187c20e821cfc3e1073d096e10f825a84af087c12b425d843e0972151c22105450bae11182ea85df088c17744c5881e131225fc40f097d095610f82548867102c219433b87c60cea19fc3e3067d2abe1f08aae85e7088c17942ed84460bb2178c22305e10a9611082a4886b102c21a4431881610c2216c40b085910be205842e88a310342284453881a114a261c40f09850fe61ef83f887f70f7c1fd43f787be0fda904c221241116e62dc9226a4a3175411943c784160f1a8bec22322f945661f19158a49f0114891513f843e44fa890c049224122ee2e386a68f8b22ec3e2524d824e053a925c2bf01be035c03c47d78fae07922fac5c70bea49262d486a6903722ec40d47f5a34e1fd2923c20b07f949163df88ae8317062c0a852438ee20af40fd524181be036c014523f8ae2162279ccf39208a)) (q (ReplayFast.packedGroup 6 0x16a400d825ca7430f841f18dd127063682152c09505494e7e1f083e5273b185c05082a4a72717249c9539b8b4e11429c9c235272621329ccc3e107c64e0a9cbc7a304554e562bf80d103c94e4e1f183e5001e178c12e539188d24e3e07284a2a71b21943f4538b87c60f949c4c5ed00ce09729c3c5a7003209729c2c5c908294dee3f087e90fca20ec3d68893088a02ac24b8622a6f3172492a529981121fa43d680aea48b11bc89d4d7b8a6a46326b7c05d086535b604480ae9ad70f841f18d69826219e41794d678c16189a6a6c5c926e134b63d480aa9a1b0f841f2937899e72f741a78bc296c70f841f2929896c304fc9228690846b35a411a8d2d1a1a35bc6bd8b631a9a2d8414282871ada33cc1ef83e902d62a62686c2351ace2d8c6a6937b1a1a1da41f0876307be010c1e485d5038e1cea686cd2d16c635345b08d0d1ad60a146b64d0d9a1a35a45b18d4d16c24e14075828719e5307e62382cd183d4e165b18d4d16c20a1c9c28d6d1a5a07e40f68cf3021605ac4e8538596c635341428b60a6f70f841ef83ca9ad70f841f182f9062635aa6b3c3e107be359c1e58d6716c635346bc8d0d1a5a0f840f681f307be35bc0e48199163235ee1f083e31af5359e6968b631a9a0f841f1937b1ade359c6bdc31905fe35ae6bd8d6b270719bc1764d6796c635346bc8d0d1a5a4dec6b7819903da07cc0e483df1ace2c6a9bdcd7907c207b40f983df0e724dea6b3cb631a9a35e40f681f31ade359c0e48af89af317440214d6787c22c961d68ba6846b2d8c6a68047046a4b2c6bc42359ace08d46bd83e307c24bec6b587690ec60f7c30d93831ade1cf4180870b18962c9461fc3ad187d4e0e6b383e107be0f226b3c23507c60f8497d8d6b16c6353402387690ec60f941ef911d0b3e174414f8d791ace4e0c0e2873b07954e0e30d8d7b0ed20f843b18d6f0e7a0c043858383187d08d65b18d4d008e08d2928c087015d35c60e18082986700840a64b6396c635ac61982f7060a35b46bd86e11ae11ea63d487e49ae32d8c6b58c3305ee4e046b64c33a4a22d841448cf300622d8c6b5825f1ae24e0c36886e11af6170c32e8c3304594e0e928938187c60f7c1bc4d719ae24dfe26391f4a6fb171c355537b83960f2258ccb1b16320ebc5925379812a0a729bbc11b0b864dd601b813f0f7a08b29b4c5e108654d96333811f095949469288d710b8e10443b181ed09d21622928c3e307be35b454b8d758ec61db43724b6396c2097c1f083e307be0bb48be92fb0cde35d46968d7b09a60c6c01b85c3045a1f9c44792510da20de454b8d6c96c32d8c6b5936516c14d9e1178c338d22305e44787e696c74d9c6a683e307be4da45b0c3e316c60f7c6198b6107ca305a9b9c70303220f329b3d1f11ae1305e9b38c16a6e300fc4264b6387c60f7c1bb8b62a6df1974348536d8e6a0f2a928c3e107c60bb432c866f0d2235ea5b1d25107be35b45b1834d06a62a625b1ca69069e2d8a9b5c3e307be0dda928d3651ad64dac6a692511af60c1c8d98d2ca6d74d946b583e307be4da617b9368a4a34d946b583e307be494469682f926d30ddc6b65367858e35a29b2c3e107c60bb417592fb0b4219bc0098d2d225a35ec18d8d4ca6c70f8c1f2805b04a94c1631c9304a4ef1df410382d924ed4d86110821f05814aae33b92aaa6bf1bac38b535d806e089a9adc5d322854d6634d86a324014d5e31c849f05a219529aac7610b194d4e3068626a55f03449575351831a1bfc2a4534f8efe1a7c372534d8f0a1b929a5c0d301aa00a29a4c573268f1e149165345a4be0fc2975c21325d54d0e3668342a6831e1499fc4a30b191af635e815b06514cf6107933386ea4cca99dc2c525161d845575339876a2f3299bcfcb1d1209bc82348cf8abe233a99ad319017d4cce3c39198919f0ed446753318c62143a8c3c0950442461a288c1650a2143a662488d321d14cbe097812b03f54cb630f8b5ca657187c60a5329807e01fa993c61f15114c962598508a647187c5f55321801e006405f531f84fe17e298dc20526354c7610685730b0d4c6e1dc877706b20fb298cc3e1030207ea98bc18107494c5632380e1090d4c4e97d82f4a3db1834150519582f215448f6479f83fe1dd405392a08bf717ec2ce85fc834307fc3db87d1232903a6259850c81cf05dc1ec81ff01d2068407380eb0f3e1f140b940e98f9a1f243e2879d01d205ca124c04f04914bc632392f0a6231e242c4530f8c2a0a8a986c78923054c2e451864ca61304dc0fe81a4a60f1ba438b530585a2194a981c3051ccd4c0601d807aa5ff057419d52fd85c6461297dc12505d54be60b2850ea5ef0b445d052f5a4820b12979c40f081a151a978c0e105894bbe0f080f8a5db006c0a3485b8faa216a0c3c18703f54bae3c4858aa41b483407c52e98eba1d842a581f109094b9e1b791990ebe1d8497052e5827a06aa971c7d3034d233e0bb86eb119e069a298c1790a614b7e12582c1057e1dac96f52e184960b1496fc1f50681480e0709202a55b0f8495652dd8076015c01452db83e2044a96cc03f0825140641581790dd207942808530a5af060c2b581cea5ab04940a652d384221e042c652d18b3e16bc35552cf8baa08c2966c03d2597174488e52c98272068a963c3ef034e4b163e88834a587171431552a18c3e) (ReplayFast.packedGroup 6 0x38ec0248e211a0a172418a830f1d1639fc057845b1d4a111639c80e38c4e169c3048607238a4f2a057c011007e012c71d80491c420c0c73983151d160c3c73f852b1d4e022410a811b23ea131c2e4802b0026003c057865f0b22164c22280e30f4d11160078013005600fc2e491f5009238840258e3b0a563a9c00883031ce60c547458215061e39fc057865f0b261644044811b098e101c0558445109e212c00687930c4a20a625684fd09fe20a2222c0e50112111423484a327823a8a071c407107621743c58445095a189423484ff08623a6a057c0891a0a1f843f487f710761eb405780ab0322066c0728ea50e724f64729860523fe2304222844707020a9c234852705d60f340c780e3065a0fcc0fd465f861e39fc18a865e8a5700fc0248e210236012c71d91f5098e172401580130b824ef42958e49113245a2724c45d0fc24dec41d93911d4522662e0811b277a0c3c73f865f860639cc7458d050456097c2fe46258bc6178472480531d3517f62fb85fd0b5217741788391238914ae22e86010b82022410a8d031a0e101c3d387af0f5a20ec44c87e9101e111c3118625045614a429587750c6e47ec12f85f7118a1764444865f0fb54dee044860126f54fa61788381071a4fa29f5c5e108614fa66108e52a7cf4f9c0a05149a29245a29f3c4af10ba1eea9f2c42f1c6144a62df83071c520bc41c0838d1c4a086489453e3886238c2174c381071a38a418382e8a7c310cc70c53df89fe38629eec60d27b24d4415153d98e724d4a9ebc319033245429e7c6f30a894e8646193a111494f26306862aa78303bc73353bf8b52096a9dec3150332452411753b98c1611429d0c7e10fce217444793c8a73f185c2295391901e4e449b9c08908ba02aa9b6c38d05e147ce8a682ee901f0224300880ea3bb0bc41c0838d18423832894c60323ba30826e4c381071a30847124d138632456c0cc88af0f7e4542610c60323fd3076195825a98331bd439e496b894210c23c7d1270f1d20a62198e9a901f117422247ef86560bba383c8670f8204fa35dd1f322d119960b688c28a231b3c28843d58b3e16742378431003211421e0c0890c0211748948444856300d40188e02855f01040a782ab804202fa149d1270fc5091629a921e811b02342638d55274208d41f083e307be368468c8d3b006e0c0c08c8245063e0c841918da905260f041588dcd045e1fa43df814103220aac6e883cd0d3e0de2155c0372742368408c83031a3234346be822f0fd21efc0a0813f03fa1f9440487e7111e1f8408a86030752338c11a821707aa0f941ef865d05d21a4c8a08385070e1c1c15781a71b260aac4b587c904c21aec16e42b182320c0c11a82a51ba219749e782b087830f841ef85c30b8237449b68dcc8527368411a8d3b048a0c7c6d48119060600dc6d78293045e16442c985c11b9a4ef46be838326ba0ba411c880f0ff60a3a149cdaf1b4234ec08c8303006e131c1f183df0fc21fa43f3885d0f7e223c0a0813f033a37241498dd106f2170c32e93b88527046426384df1b8a199c9ec4245846a4f3c01b8303023208d41e08244811b3554149808c8cc3170c32e822d05ce04543f042458cc21f8411685930b1e0b9c3f782448cc31fb408a93d6878334349e042939a324e846d08d3b06060f941498c1d1a1a35f49df8234856300dc2e182b104590a4e69d84d909ae37441498dc8877f1e7441642e584024b1a158c3e107be1fa43f387bf111e05049b98692855f0b9c174831f070a069c96288c6854b0f841ef936c847b047c11e429387c20f7c0e38737079908f633384ae811b36bc6aa93a103da07cc0468d1303920bf41f083df032f2e9c5d483ad15f102366aa8d3b2742368417e823507c20f940468d7d07064efc60c408d823200dc17e82350ed21d8c9cf93bd054a36fc6e685ff0b3e16bc6c984050b82098411787e10fce1fac08a881f032e1c0c39e808d0da21b846d4816f063e0daa0cbc235042e0f943568dd10cba1c2c3ee82e7047a3082046c03705fa338c2e0822f0fc21f9c3f287f7022a20a4449808d1afa0a942d385f2811b046411a83d50706180c147829305d20efc1e082e50c420ac4157808d0cc219943be81970642222a45fc3af17510ab641b88be855708d41ea82ab055a222a9edc6030c494f6628c84aca7af09149eac59705cd4e869d08d5507c20f8c17685a1008634629e2c7ed048d4e8617093c50b864e829e9c01901754f46009802101714f3639c862ea79717142f953c5a78635ac17082351b8a34ec01b93cb278a4f3411693cf84c2364a9e6c65b09a6046c3f087e90fce21743df888f095a04fc28d8690a7970c6c9d0515b89a6196c8ad53c98d224f1e28d84aca78b0b849d053c387c20f8c97d42a587c20f9415251c18c3e47029e0cd7d277f0aa46c953bd87c20f9430682a4a1e3180c87853bb80420bca8bac22922ea188a9c9c16f027d4e2e1688622a25f13bc0a64dbb869e27e211ac23527260f8c1f2912f05024e2c6dd843919ed4ee63688690a76f05c403953b587c60f94897827f1b5147de30291dd23ed4ece1aa836717754ec61f183df152d4e1e1f083e307ca0a7c9c3829ca75f169c31353ad838a0522400c2d1260a200446853ab8b9a1ccc35253a98c4e16bc35353a7860a36829d2c3e107c60f949d1c2ed05d6))) (q (q (ReplayFast.packedGroup 6 0x2bc2e182150cb647d4009800f080e1fdc41d885d00aa0c5c70a81691c3e47742d4819508a6386c300880f0fbe11a4218841f1c31065632d84c7007e01240078527095213f421993de82d3046c024803f015e47d40058055062e385425281590e7213d20acc5c90c5d01560098049007e172432d811b023e38443fb85c3005608bc3f3888f098e170c34886d10d261c0c3178e1f00aa04762d485f280ab445c8ee8e14801702bc32d91f5098e172401f804b009200ac009800f080e17fc2d385af023a0154005811f023638447048ceb1c36170c0ac87e10fce1fdc41d87df111e05a434986910e061b443698e130bf209fc70585db1c3210c4234880f01c6387a0b4c31705e238541c0838d23fe38320acc5c30b5e08bc18882ef1c260cac705822b019b09847074055a3ea02bc08e85af0bfe196c263803f009601240158013001e101c02a8e091c3608542e18089019a1f841178193062e0c4417882ef1c2a384c1c0838d0656383470591ff045647dc3fe823b0f2903362d385ff080e21743ef878b095a13f421393e080ab47d4057811d0b4e196c26385c9007e012c015840700aa086c18380cd19de38cc0448141088e219c3c9885d1c6e1f0440a800d11564f5c09f82e71c5a05bc71581590b7e111471c41598b4e17fc2cd869104821b4498f8e22819b02bc2e191f500aa0c1c10d865b098e4e8202ac03f00960154066815902d205642e1831b0cb6131c43388b1095a1a4428d88c282d31fac4524159809600fc02a80cd023a169c2ff865b098e17240158013001e101c71c8e331c5218340448e250282219c42f88650f821ffc006886902d205643ed81951c560c4c9c941958b5e17fc17882ef07020cac14a823f1c450566303860919de169c263815902de38ac8e285f282b304fc34385248283131c01f804b001e05a425640cd842a086471c860d1c49015608e85af0b4e00fc025802b0026003c25285bf1a26015406682151c6638947148e2d08ba0e34179914d02d22692066c5bf0bfe196c2038141019a1f7a0a0c055005616fc68985af007e012c00987e1114a3894714936d1c590336015811d0b4e196c263803f0096003c203885d095a13f421980cd0f16109c718831b0a321aea066c08908463a5a02ac02b0b7e344c2ff865b098e101c10c80cd00aa1f7a066c087043200ac2df85af0bfe196c263803f0096004c00787e1114a03347144055810e08643fb91ff00aa0a4208ec5af0bfe196c263803f009601240158013001e182c30b81e5023a382471c8e25023616fc10c8087019b06542954055880e21743c584af095a0564066823f084e46144118054823b0794170800f002600ac024804b007e172426381410c2e182c2ff865b080e08542e1823d045e046c08e87e10fce33b46748e1f1c1a1fdc3ef888f222e47548ff86930d2218ec37587730d6a22342fec8230711079601f804903ca08f408f811b1c2108f626385c3001e004c0158049009600fc2e481410cb6182c30b822f0fce223c34886930ee608542ff84070fc21f7c42e85a7095e12b42bd84fd0dd210cc11e85fd09fe393a2fec6b9042a021c8ea878b07ba18ec0ac80cd047e109c3cc875a847b394474c8087084e1e2a0f2c00f002600ac024804b007e172426381410c2e182c2d385ff0cb6101c7048e391c4a38a408d85bf0432021c0ca8291054e05a425688670f262054006859b05ce08fc18e825d1c4505a627e84ff02d106562d385ff080e1ff43fd88650f2a221c25684fd084e05a20a0c1410327064c18283071c11064e708831b1c51050630b860b0b5e169c32d840705e20bbc1c083e10282382471c8e2502360c4c10c8087184238ac3fe832b10ca1e5471184ad00a613f40b4c4331c61050630b86130c1e182c2d3831b0b860c4470f8e0d1c2630843fb87e10456097c41440afa3ea131c2e4803f0096012401580131c4238ec682811b02823a9c2e093bd1d1602bc3f0916904560c0c187825f1ce617f473f40af807e00ac0248e210236012c71d91f5098e050475385c1277a3a2c0578e9f002600443fb885d02d20c0c739819308a6149c257865927d1064e2d7861705e2394c1c08c2082d321743fb803f00560124710811b009638ec8fa84c702823a9c2e093bd015e3a7c10a8d031a0e004420391490d7606540c9819b02d208f422986171ca6021c61091d50f1603340f287d5104e21dc33192c1095d08f626385270a3212aa0a0c03f015e3a7c0258e3b0092388408d91f5098e172401580130022129430584530a4e05043fb885d095e08f42cc85930cb239cc9de8e8b27ba394c295d1ff07020bc20a0d1f5002200fc0578e9f0c16114c293804b1c7608540248e210236341426385c90056004c20384a50fc205041818315061e39cc7458e7f27ba197c72985910b26021c25788670ffe00348ff862507020bac2fe83730be505063dd860b098e05040cc819b1d164f3475240af807e0124710811b1a0a012c71d91f5098e1724015800f0a563a9c05784471d4a1e9c3dd8141027e06640b78e8b088a39fa414d1c50bf11e9e04482150236101c42e878b0c4a1e9c2c988288f4f046c2238ea51a0a4ef41178e8b0fd21ce43df813f02de038c73f44478112046c0cd845b0a5205043dd883b10ba111c2cc84ae8cc7198c3338388815f00fc2958ea70096) (ReplayFast.packedGroup 6 0x44c056c209161e0edc5dc4001816200040564ec38ec24db43b3876123b61c2ca0583fd248e079c10780bd01023b0c71d80eb13d24be413483a526723e42a05c761280a476aa03c5cb280d4cd600780652669502602e93eaa80f17247e253fd85b22f428edcb5d27fa0b548ed8bdea80b187ca015401a80227f416a89e8a8072f4416a8b4ea8030b5c16c8b4ca7ff2d7430f8b4ea7fb2d7416b8a0ca7f72f6c5ef861f17a14fe63698bdca7ef035c15f53f58b964fc29f9c3b917694fc62e48fd895c34fc49f9835b06b22b829f9cbb706ce2a829f8cc87188e0d8455c53ef859a2e7a9f6cbb50d0a0d6c85953e9857219225e7d3e907720eac5e753e9978e0ecc5ef53e597ba2edc1ac8a8aa7c72d345ae83af16954f867e8845d1d7d4f7e57b82cf15fd4f760f381f102154c7e2d0859f0ece4c7c04a82a1017e02ec15d8181020e4f728c7c649231e11429eec3a326320cb49ebc12905dd4c7e1d29317031202fa988d311263d4f3608293c7807202ea9e0c20903914ef6238919ca75f017421853a18d162ed29b6d2d726da304a913c475244d4ce62cf859d26714e5e104810aa72b2d749c9cae707762d329bdc2d317b54db65da83b9077a2f6c5578b0aa5af304c5e692d7075e491c5ed53638e16304a99cc2b904b20064150531f8ece0e841d182b9013a0a82988c32b22c94be64ef89fb076a283296bcb0b2672304a729c0311ca538b624f8e2ca2eb17048ba46bb806a1aea963c45526f547de20291f6a57b0b5c95e4ea3840e3a8a346c5bf0d19456e18c915a8cc30c1433052c1806a4ef2400c63910011e7e24e879ea2cb4d8c8b251518bba4542958c035045533ae01b8ceaa54f0f749ca528381a24ac2752c17b250523661ee88d882c3058475240558ba6015294ec20125394a7e10692d6a5271e0491f48c184322302452c21511494a260438603052149ae29a8452a443011c9d651ff8d9e4be28fdc5dd0bbe1dc28f2c6b7064d47762e5828aa3ab025404882c2a36b00840098107037e02e28d4c20d0b0d464e2d585a30be54616032842ea2a3181c2e285baa2930a24040512b8bca10c2894c76f0ed6058c287911780c207ea752c25106813a8e16683eb2352234274fc20901aa07ea74dce9b06060c6c8534e9b9f020c147a44e97a1c60c148424e8b850e464a729c265272e01ca728c23504ca098467a4e4fa5560bc2488c0d903f5243e48789110b7539261008207040a273271bc87b10c138c6867845921912996532813b16792ad67188e33188604dc55a4e33827a04e454c4e3194b62c6c09d8b2e9c5b18dc2134e298c7e16ea712c7670909387e06484970c6e11b270cc2132621383604f853d08a5372604a82a29a271d843b3873a9a0b082c1fd4d0384024a7a676c66f0d4d33ae187822c8f7b1ef44584ce9845a1fa43df89a5823613349c948c389a61a42458c037027d226613e9218910f16bc2d0862e90cb0254150485b8b9e450a2ebc5d70085209e2658cce8d1b1c2434648238042053a40ac65b0d211fee01081468fb704940a347d58bae48823d3c60d05451e6639b86ac8f2f216c235478b80b601fa35cc66f024a0bc2343c73526a5198e30084590a52110232fc59d275d18ee2d784c48c4b012c895459ba5221c4a2b7c5d5008514ae1c683ca89eb0e341e44447a286042a222c3f1084f47944194425a5221c52211c2a9048d105e09291fc85d3103c8da4295863608b2120c5d1255108fe305844c847b157c24e80a703fe1dd41dd82d925124b1a0f2c6ff031a0e920a0c7770dd24a4a066d2a71da102be033926a80ab138c20b400b80aa00fc02580491c1202bc8fa800b019a0c4c71583191c5a064c08d8cef0cb6131c2e480130022129427a81411c66114422985270a7a15bc29d856d095e219c3ff81e51b9218bc71c41e585d60f34197832d07e60fd40fd847f0ee1050601f804b0092382406683131c560c6471681930236196c2e4802b0026003c20380890282219c4308793102a21249e68e390b7e180440781e5042e08647118e2506560ba417541e588d2003411f859a8283012c01f80491c12033418c8e2d0236196c2e48013080e05042d485d922524f3471c40cd809600fc0248e090236196c2638011001e079471c80cd10ca1e5c25784ad0a4e13f42298e33101e13fc23493e4819b012c01f81e51c7216fc0248e090236196c263802b115e1a4411e80cc847f176421293e2847b219c3e08523027d0796025803f0092382408d865b098e1724015801103ca38cc2298527095e219c3e09151033638dc2b6862683cb012c01f80491c12046c32d84c70056111c71b81e51c5a4f5c3dd885d019907962e493cc819b12b40a084ff0bc238c202ac055015e47d40f280cc84771efc43293c7027d07962e184c70636085432d93a0832b014c12340cd80aa02bc2e1865b23ea131c01f804b009200ac00780cd0326065411740cd815e170c32d91f5098e00fc024802b019a384c188822f0fce223c3698690819b012401f8055015e170c32d91f5098e00ac009800f019a08ac0cac7e110ba12b427e84ff26d23862066c25f032a307406641958b520bbc19580cd819a382a02ac0af007e0124015800f023e046c70880550fc2170c11783111c2608ac12f8e0f04c2382c0b4c5e3183901560088049007e002c08d811f1c22)) (q (ReplayFast.packedGroup 6 0x99c7114acf8a2e147456752538b3e16749299419a8320442a2cc5671c31511e04b80baa86b462c1a15417807251ba892c0d707e61e2c89251f780ce09627c6c0631f19474606d94349c77064c71d51b18ece1d84a0b51a383e2511c15f4f91871e0bc221ac6470ede10d48d880191f21383632384a3237d13d632391f682bb1284a0d40ad82ba02b4a2c947e815b13d414480ad0b96057470684f49f0f004400c807e9c1b383460891a315120dec28d8c05237e489c8ff4e0da3460fcc5ac859f0ece1d841b891650b9202048e88e0d15122f045da85a10b3e16743b78649173e036411c943b1f0e0b8c5e683c3161604dc788803b2279468e5ac8bdb05a60b1c5048b9f0b92167c8e88e0d81ae191c3b78761042216342c4810517d24f8489d8e0d057e44fc0fd405980b601641a15173871a0d0a27ac15d0b9602b42cf859d09ea0fcc2e3947706ea09fc5da8a89182252048b991a3290712843245481941201b4a148e3aa8ef2d642e48a8900e238baa3ac37525bd51ce2918c1089eb057427a94598be24b7e6088c5f8a462a2227ac15d17b6172c0568b5905a60b1c5048b9f0c8e1724a3c947727d6094c62f415d8b9602b427a947507fe16843b5947f0be20a04a2c942528e62a9c96f8341067a0e340ae82f0a8eb13d41ff85cb09ea52042f8828b28ea5162a40c4f528ff171c3b0876b0dca17eaa3ecb4705aa2ea2a3dc359169951d6a128a97049651cea2d836128ad51b65a68b4706b251029f8d32b17d53afe75f82cb05ae27d233fd293010513d627a85cb015a167c2ce85c90cfe45248e893f128d71924a21c4a1237d50ce53a82cb14cd50be1658b8ca7e30a242fd91490ece1d841b8916507e6035c892801100764a2c99d83c51e3650e48af81372865457e580861f161d19fe2e480ad09ea0fcc2e5859f0b3a19fc13f915f22e650bc8d1c80b22e603fc2e4859f0ede191c9fb8dc9072607eca3c8065225545ce2cf859d2345457e2e4859f0b3a4fc48af9173285f192423a9478a39b0b440368a74a2e74fc48b9915f8b9247327c8c0652516457c15f467f8b920fcc2cf859d0bf60dc433f880b27e251e48e68c5f08ea03fc324912b085a00647c89128a7eb003ca37467f8b92167c2ce944328f24fc433f8c5f0c9638d423a864923ef44ac216801901be44a49458393057d447e88f8246a2e7191c251512580fe1dbc00c8f9100ad3e5e15491729f2351b49fb4f8d8662096a75fc9e905a22d1233fc06d285d13d62e480ad0b9651ac2cf85bd0b3a51cc2f8827f23a2473427a864928ae11c423a94511f223f3c8928fd11f1a117410b85db1d7e21940e38f9707920aa41c08b8d0cfe47da27ac27f0be20a242e4876b0c8e13d49fa800f27d651e2a39c5c928d650b43239475281251cc8ff8376a8eb50b42e4859d27e24734a3a947728f338bc21c8fcea8ef4fdc06b86470ed64fac00c806525160e341a18376a8eb50b4323876b227e51c42879473a88a3f3a92cd25916a551c623a8067086151be04981b3017d51b61c9928aa8d75004a34c5f12862519e2919410a8cb273ca31c2d114e951865c782d113f1517e1a88a7906820594a2ec5171509516e53e82cf14e951662e48fbea8af512c5ee545588ea514e03393eaa8a32f44a27c2cf172951365ee82cf069e2e841258bc2a8970b3c5d05445a88a0b545e9841d17ad5116a228b50a8930d3c1a98b4ca83708442cf859d2342506aa23c393013a4a2aa22c41d16a950a63b387612851510e4e782d714cd510653382d514f950fe5dd82d5169150f61b09430a8771dbc17782ed071e04a40fd54399772187c5d55437838a020aa1ac095057d50ce53f861f151950c653e82d9139d50be03889e8a85b50b416782d5168950b65a682cb172550ae28d8c04a8531a243428bfd282e304a8c7c4712276463aa13c361151150965db8ba906ce29da45ed30b1179508e0b68a76a84327dc16c8ba8a83f280c16c8bd49017202ca0ec1f50215468e8d1941b8226506606c8648a82f15c439d5415841e4662a09cbdd05aa2d6aa08cbdd281f0b64505540da5ee282a750cf0901d63a82a05cba305a22832a03cb8d05a227da27ad3f701ae042c1bc81e9041213d41a153f58b46167c9fb80d71b92025405f81bd2632446c1bc53eda7da0b4416789fca7db2e4c16c89f4a6c7071c05e532385b2283297cd32f0989441e5e98bd917a2154c21f9106815b1d849fa80ad07f21d9c2e592f917b64c8c1f485c70e7a4d8c7e153238ec20fe45ed87670b8e1cf4609932316b217c49f68c10a6473ef43b083f917b61dac1b286e518214be63b080ad07f21d9c99185c70b921cf497c8bdf07d23efa97cc5c70c3e1c2c97c8fc2a7f32f749b6cba906c229f2991c761015a0fe43b38fbd0b8e1cf499191db17be17c47eb53238b8e3f347de876107f24db42f893f90c3e4c8c9fec36714fd4db63b083f928094be61f48bd09faf30541ad8bb8815b171c0564ec382762c125fbc7ad26e5202e2cf859d0ede4f74085891101ae1922058d3fd13fd02b63b387610e7a501c0568c130e164492056d1e30ece1d8439e85cb280e3b0c892870b17be0b3c16c8ba3141a035c2e482890be2305405880ad021502c65ef82cf17460b6450680b10c8e2fdc2cf93bd17da3e447e8843f0a3a202c6074f919fae11647e840b181ae) (q (ReplayFast.packedGroup 6 0x21463b0820f07fa50541f380e5054e449416d802b100e1f8c115471983aa5004056871917b62d64163826d173e191c06b8bf31c16084408888511511231e10083bb118d21469138be90ec21dac102851f0a3216245fe8c050a9e15cc2b385710a122c2c6058c13094a05e421f83bb118e214429747198e320b54056826128020754a20942d0c8e035c7058bd32806167c3b3876104220444913851f0a3216245ea8bd70ace15c48ff844d17b22f7c8b2843f0c3e4012705c21102151c66a36940104225104a01942d0c8e2d442478b4d0efa1d8431982051c161c641f688330a3e228c2c48b530c9a15c49964e0b8ec2147ca404d038a3e2d4a428c871105d1c665a6871915cd1f0ea168b588e330edca3e4467806a00043d4822a886b05e49719306864b3a4c129c43921c10756a0080ad0b42167c2ce876103aa09841378253282a083c1fe83252886192438c8bb5086a2144007801300821f0c1e282f108cd1f0e5da83d11a06096c1b892de8e330c943b0820f07fa50542cf859d0e320f146e4885127ee003c70547198c8e0c943b0820f07fa0ea4a0a859f0b3a0f4421a919d0e321f0c428800f0082340c705c25b1ae30dc42fd4d03a7ee382c1c683031c7d214605f946f012a3afc9fb47c38c8e2ee4a1c8bad1756391c9328ebf031a2eca38cc6471606457c5808e471d3a3afc21f818d16110c963b0820f07fa167c2ce80b30366071c192948325d5162e09b817288cf171c0c9c225032638841818e72886b1d8410783fd282a00e405f946f012a3afc9254325841e1d84a0a80d71d7e4cea129c0ad03aa09bc136940104a608443b08325020a1632192c5c91ced094e05681d504de0984a00859f0ece1d841298bdb058e2e7c3238bf3064a523458583d317d246745da84350e6e15a42b88c0b17fa35c421f813d1efe3ca470d830522ca0cac7a34435a80208443b08588864b1d9c3b084352802094c0ea8bdb058e2e7c06b8211015a098413680a50ede1d9c6098467161608041dd88c7106220d440d87d117d2157c68181a7179a076c0ba83a303f60b8419683251781119e12981d517b60b1c5cf86472802035c10880ad04de08942d1859f0ede02cc05a8be9233a119c2b981b517fa07ec3188a890a2a3012233c0b504221d842c5810508ce4c7c96b4467a66e3a0c22c8e8684a702b40ea826f04c250042cf82d5285a191c5e9948904a6523457f846728064674a3e87190ad215c45ec8bd51ae210fc09e8e1b020a3df238cc7670ec2171c39d446795fe0ea4a16864717a608442ce8bdf079e500c30f926517b2063475f9007020a391a129c7670ec2094c8ed84358b8e1cf2129d401015a075416a9489042209bc130826d044a094c57f82d5285a191c5e9859f0e320ed45e38435020a4ef4a01861f1c8e3a7499c843f03ca2f6221ac59f283610d4803870b08cd1c6638c8105280a4cda38cc21126a9094e3ba942d0c8e2f4c06b85a30b3e1dbc31980b3016a094ca01919d287e187c247864d1142206c35e8bd70c6207ec0da8183220d119e2e39008886b1d9c3b0931083ab0294a00876116b20754a0a8b4d285a191c5a884352806123c92d8ae704021c643e183a928fa42c439b856925ca2d5c3e7843f10a2119a858d47d28062b9c38c87670ec21cec351946d16a60abc09e8f5a8f872b9c5a687670ec21cf4a3e86a30d3a0edc5a982af282604f41ad8f50886b50045ac876103aa5054108942d0c8e2d4406b85a30b42167c2ce876f0ece2d7421a8ae7272a1f0c1e79403233a187c9328b57031a15342a581fb265e159c5a9920f02c60594a20825b287e04e49fb9449230e3d723e1cb590f8650b43238b512806187c93290d716ae159c5a9851f288110d65ae82110ec25054a16864701ae2d342d1859d0ede02cc05a8253280650fc30f9259216206cc0fd94770c62510421a944528924312858c761282a50b406b80b50166094ca1f90b1068e51f292cc211285a035c5a685a30b3a0fa49f193190c6210b4a2290c483ab0294a0080ad0b3e16743b0948b07ce083c1fe949115ce07545ae83c51b9251ac07285bd0b3a0a9c9fb82db1d7e201ca3787e3005608aa38cc7670ec2153c2ad925883ab2d1c3b083e716b203942cf85bd0b3a075411587e510120b6c153946a83ab1f0c10783fd07520d1401b871916b6524c0d4c1a903aa06aaa49c6850eea1f343e888b9119a481c3a786d48f87157c5a74719806e00c43ba834506e22d2453381fd02aa05cc3e187cb11361c645a754918ec2083c1fe948f838e3862a45c34516b20294a008761169a50b43be948b291e0ea4a4683d315ce08041f688350fa2084497287370b114b9668991b125c9523606b85a32919523ea458b59169a1df4a168345014a500405685a30ece1d84a478ae704020edc1f68835105e1f4444d94030e32476c39e87410d464b962a792e516a51c6630f855f0e320c6c0d5548f81ae523610480b3016a094c1bb548ba8fa2d62a44c2110ec2521e245858c84a71dbc88d931903f64a2c0be8253005150a633e9428a8034dec1ff94010bf60b24323937b07e64d02a42c1c5245952068c18b52a803478c9bd4ebf8ece1d843b58f8d22fd0b2675f8b5914120b245cf537ba8022d649bd8a08a83310c406f82bea3c3167c2ce91e1283151fe0e383d2a8ef018c12d4e2384e6) (ReplayFast.packedGroup 6 0x1e6e92d862c8eb7124c24c8be08e33057c26146b582aa4792310c89b116d13d62b4854a88db4fb45048421a7de2f6a20fc7c3285a2f6c1638b9e883b29f453a82cf151110168d181fa85bf474499d80be85bb44dc0b342db8ede1dac1a1839703f5090e2509232807f147c5fe4009801200fc1218c10807f16942f8803e8487002462f40b1825a07ea004c0b10b4a00fc144800882bb146460340098b4a00fc2f88008815b0d641a78ba480131d842d280090422521c2d2803f016200243b09415015a057416782810b92090c5d0864727ee42e4082913b04a62faa121c5a5001200fc05882810b92090c32393f72172041489d852314fe094e4788ee88487169400485c90b3e167432484a1217102b62d28009007e02c43b0941504220a042cf8243015a122c325849323c23fec5e9864717262194154901c815b169401f80b10502172400480e504be02b42de859d04a60a9c32382db275e201440387ed0fc61c641158105006a3ba2129c5a5001208443b094150b3e16743248b93094247847fc88650552406a121c7610b4a0024a0a93f882bb0574545835928490576140876b06ce517a058c5a5007e17c40588c110486169400480e5007e097c056859f0b7a16740ae8649054e0b7c40387e3045250a42e385c91d29090e05885a50012039401f825f015a167c2de859d006208ac3f2880905be0a9c12940b18486169400482dd01ae02c470542dd8b4a00242cf859d04a7057432442438b4a090c004880b03d6382a121c59d04a616940568225007e0a2ca3885f10b921d84004941501ca097c2cf85bd277a0b7415382b90496090c73b8e8f1c9a2a9c46091d30451090e12f803104561f843f487e50fee1e9440482db080a01440398243216e230480c4405a1ba230481042dd84a616742d280ad044a00fc14594710be217242e3876100125054a2b82dd1cee1b4c74a42dda8ae10e485a86d321c5094e2d2941b0011090e1b3944c842b176c21440b18b3e02b401f800928364ef408380ff04fe17242e3825f042a16f4153864727ee47446e48253048602c47218e8f1d2a3a342028601032a176c3f6879b0fba1f8432e822b1cd600ac1c6931e8487167c01f827f00124fdc6e491d10c8e0a9c08380ff0be21724072825f015a16f4018822b0fc21f943f6880905b60f9c05884391ffe013c121831d06f10a4e0c681850985094e13f941b0b923a4c2cf93f71b924744323810701fe172412980b1a66a4faa004c0ad007e11b40048647016228245cf82cd1d062f6a004c4a3001107560b28340801302b401f846d016217c460885c914122fcc24a859f0b3a1924153825f0b7a00241448281275e075495887e10fca1fb4404871905ba0d9c54441d584be3c0c7758ec9032a509c1498228801302b401f846d0162282424a82a704be08542de86331d420ac411587e10fca202444982dd0ef600246b891dd03aa03ac74840098c06002431041d5a8ea1072077c7eb045502c605881d501de17c42e485c70162097c2d085bd056208ac3f0883b083e108423484f5101e0ffc23884790c8e0dbca0391e3042650ec8768305210d13d6323940d1c7e473470144218946107e2de825f0b920ac411587e5101203bc2f880b1083e191ca068e3f0c964734748441f8c9617241f3825f0b3e167432482a705b6107c07591ce883f172477c40ef816203bc0eac28907fd03be2f885c90162097c2d085bd0c660ac411587e10fca1fb44048eff01de122c0ea864708f250343bc864d114222e41ff834506de501ca3091e304261adca1d86d5051f0c1484741d587ce097c2cf859d0c920a9c8f183ff04260b6c13f84f501d63a640ca8e4681df172477f90f301de12644ff40b1a7da191c42882a70162097c2de859d03aa4ebc2e482890be20a04a08841f25621f843f68421051e128c8004421a7da191c0ea84a321bd107e9f6864703aa214415386b50842107c3ad82470fda1f84114943d1dd11d6e2518ec88d6b4fb432381d509463c0a359d3c50fc1187600d807a851f108420f824681634fb432382a704be167c2de81d50b920ac411587e10fee280425180b10c3a439489d8451010a036c1488d71057d022e16c89fe80131fdc2bf88c105220a3c004808b07b21bac23588570eb61acc35a87de940317249f6864703aa128c879485197a60b64500446d90a211b2628ca1f092a3142741d47507fd38fe29189ce9ae30ae481148518ec202f4923820b038e162238ccff9218606562ed819488db1c645ed8a09059a2e7c5048647014a128c20ec64717e62f6c54484950192081c319806d01e61ec4429846d0836107460287610ed6143c0f4858c8e3351a401f41d5893e124c500403f815a50040ea871910a2098410792530b3e16746b89483041e494c40581010ec20ff4a0a9125002200ec01f8a8928e62ed43b0876706e2459499d8b0b026e3c9a6b8c20f24a612844288261041e494c405922702021d841fe94150b3e16743b38649224a004401f8d711c7e45941b88a8b0a2e47fc5424e3f94fe4a2c1e28a8d0c3e400a6b8c59f041e202c3b083fd282a167432491250022494c01f803b020235c43b083fd0b421d9c8b2943b26764a2c1e285c71c7e3a0c79283051e553a0e09b830322be3fca71fd4392005214610792531016167c2de859d10a2520a70dc12d1f21))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee2532c66f05dd120e06c84828fbf1f7c5324ad9860a3d32567cacf0a32148c28f8cce959f2b3c56a851315b14c1e2e39006a5d7172480352e780420bc2972c5e508594b7e0f4941ca5b70bfc83e52d7a1663d4418390768fbf1f7c09e8ad4953b1a2454e8ad6a3a7400c9985165932212344c74b2b87560edc1dc8b2aa03707a480d4c858cde474a63ccc790a2e32120d5c3b722ca4b140d552598b8a401a80bc76f0ece1d848fd90070b3e19227fbcff70552405a929c60f08a10246049809103f510163b782b9057610121c7c12d071e0baa030c06108613ca60498f28a497042c06b841ea47f02740fd4c858a2631f263ccc850a3a31e2913c1ad017d481e2db84c2a3c3079c96d51db824e051a8e9cfff09ed474609b87d2a39f084491f500983d240223e9c6e90aae05e43e94f8f8f96068a750c5711c31260e482835513052fe628f8b96973f0edc8ca4b978a322fe2402c3491775108602080be801320145cb8b9f22be1d8454491cf08420024121933d17b61d845f982110b1216345f485710ace122c5da8c1318164c6c9418859106900262108b97239e2a244028b9f22be00243b0841f282a3a845f986430bed3a861b88bc102aa083c1ee87610c6615fc06893490b123a845f48b0b0ace07f48e88c0a88432e5c402915f059228245fa84209c8b39141378f8ea3a310fc0bc8796a39f2e5c5448b97007d47362ee85f6a3470074218516584020edc1f64ea5843e0874145488d8b5216bc32446ed8afe3a94376888ca20f2f4c5e8843f17b11f4e0d287d3240d435e0f4850c964b103c205851112b12bf657e8b2515f12bf61db83ab15f9430e35382f4a03707d4089500983ea0442450c8a1139d039e1d880e69c7f12d42864c0783ce0ff25cbc805172e301ca2d48bd8ef21a1430f88bd0da9301e4028c07172e457c99e9432972f301c402876122be2e5c1088e3f269251442c4858d27be15c42b384a120122e7474e83bd24ca459271fc805172e147c75f4b9da20e2f4a5cbd15f180e20143b0933d172e430c9a4851f1c7d2e5e10783fd07524cf428f8e3f21ae16242c685710ace128480d8b9724ca2e741658b56972f2d441658b96a2cb2e741678bd8a2bf002480351258c0e18a2883c2cf172d438610f82230679435e5a782cb172943168c5914ca1872b9c1658af6a0372d741658ba2911b21c4446500997be0b3c5d150078bba17ca793c2cf15ed3afe5cc82cf17a93a765d482cf1719391e303862a9c7f2e641658b52980f20149f682c917ea2014a068c07100a1d849f683ff280e478c1d48345042651948c18e3f0b1207f409b854f0ae2159ca059493034a05e45ce82d1140d38a63218e28980f201416493ed17ea301a71fcaf705a2277a603c805180e5194290940c980f2e641688a02900b20140048c071512257c4b092010c8e1914792876b200d301e4028e9c954f2c2c1dd8c12900b3c9c32380090ec22a9c5fa8805269238fc10885890ae2159c603864717ea4d243b082110b1215c42b3876b0c8a190474c8e470a322c1c5eb8c0907763afa723d007200616ea71fcaa7100a3c9c5fa86410c8a191c004876b1c8e401ca188519201120165538f270012430c4028e3f1efb2a0c2898a849c7f104432086450c8e1dac7fc901b200a38fc5408a7f0976496c53b844d150e020c52b843f027a3dba402c4110c821914323876b0a3e14647be8bef17c62fe48028e3f0976496c2268bfb0106201421f8f6ea1873c9c5538bf528623c9c5538bf50a3e507a858c017004a02fa71fc7610422162474c80d70c82191432387670ed6400c90090050cf212ec3368579269a0a2413f810b27ee071c0da83a31b9138361de8afe97eb084c9994aa78c8e00243b08e0d1d32084455385891d36460c2b8856717ea148c603ca7d14ae2a341dd90c297eb190431586450c8e1d845fa89651f222fac85893f1230630545ee8b0d077649942af8c0d0ace12e486b818d079d2a9e70682110c82191432380090ec21dac8f183a90b122a9c74d91830ae2159c86185190a46301c71f8f90a1872a0453f901d14ad42c69ac91b0a04350dc70c4e0d9c1a50c47069466a03b2a349328a86a0373fe48038a82a033092c1b981d4a0132f5c16c8a049c8f391c16c8947129216ea803c4b5200b143428481630861400e207840b0a1133ce9d98cf29fff088c20786790b753fee1b792e7115b092c4564ff991ee23e42dd4f9192c625942dd4f7d92a625542dd4f2b801e0064794c1b5017d3c9e00486450bed3c9628c8c049d9300e403f4ec38a322f5a5aac51916a93afe5f88be5160e30249328c029d4312345f44e9d807e2a2274dce9b151614745414e9b8a3e148c5ff4e998442087c9fb4e87900a29dc541813d14ad3a0e33686aa9c9b1cdc3544e4791be23742dd4e3f896a142238cc50f0e32142271dc099054135c66568689189d215675288552505317e11c8f24953b1a0c3428a9c97431f4c0d24b3b8d162eda553d3af085a10c40078061225251bc0854a01a6da0d9c1ad8a76916f10c4030810a914329d41668a7c90a305941a1480ba3a24a2a404c80b10122c8a405c13702723152404c13b1675201e1828eac900b20147618af8900b04dc09c8bae8fc73a6c7ef8f1d060e3eca0c9c1931c751f7e09b8a648fbb079c2a440098b8a00223e1c57109f5) (ReplayFast.packedGroup 6 0x338c2d285a30af615f4a04805d00764b1c68d80dd0052045c2588861109211046e0847d0b3244da06ec05d2812037404b84850ec248cc47754c1812e00a2963c65b0af615f4a6087e110ba458e26584a8800f17146e785cb1aae338c2d285a30b7a1674a38843b19f201740038d3d0076049c0148085298a346c01a94c1258e1fa43f28dc10f5a224c05080ab1afe127c8b154c180765304a0954c58122166608188ee800f172c6ab88a50b8a373c26c857b0fd2001c43f94c31b95001e2e58d57006e0c6c2e28dcf09b210ec67c859f0fc21fa43f2883b0f5a224c2208dc11af6346c2cc93670a461b4c35d8dab000e0a2405580e5010116662e28dcf0b7a1664311864b1b29530e3848560888315fc2bd86010881530612f807ea97f022422154bd9ba6353421d8d06a977066c2b144ab8af615f408d84aaa973110ca5bc83b10f152d60938028a967173c20a46678cce0b9aa58c78307f152be34b869d1c5152b61f186c50ee152ae358876b065208dc162539f81424e7aa54d10b04b93c6e78d831b060a3d0a3e6c06d01e7080c09b80a703521f343e787c50f6a05cc0f080f2a94f148c53b54a593ee029c57c530f8d96143a1cac395261d3c6e78d83071f5917e62d3859f0bf1528e95582eca6cf170c9b354a1a94226ec4e586891301528659d89b90d0a25f259dc6831675527689d949d08a12c862af8553164119c633a86710ee1527e64f8c4d0d0a3272a4ec0db0585526e26e9270a9330a140a554978bc6096aa4ac1fd03fe2752a48c66b0cd21dc2a46c27f245d17562ea86aca9171bd41d342b581a20ad29abc6c10d7e16ea3dcc49f0efa20e43dc9356a68b081c9a254298d9e50a2a44c5710b094dce9b99147101d0b4e103806b05a64d169a280f8a9070b644c154818f0e5052a3ec77f0e7551d639c81caa8e314140328432a8db1b0c28754698b4e16bca34546b8b3a1684802871928d3130c00d8430a5cb10b497294678bd21dc2a32d1fb0be55146a2885fa9457178c1454a1f9456287aa30c0af058a191c972545f8f0a1622628d3610052490402d82c49437314424f84931435516e10383eea8af1de432a46218c421c4aa10d42117695146145944d8bc617caa24ca0317aa0b645fe51a38b5a468aa22c513137151062d48060a6ab4d548295277892e49da45fcba7117e2ee203ec05d00f950fe0248412884b0ee43bb8425263550f6309844ca8771824314543585aa18dc2498654a85b15dc3a1542982ca47fc8a691f72869509e3c2858c8f4703ac3d18072a84b17842fb48298b8a169c3048828a83f09bca094533887e18dc3ba861f0aa61ba432688a71056216429981dd83ba11aa9f7c11b0232422a0cfc19b033e3cc28adc5bf22b51e7e168879e8bcf18442f3501983864fba4f1c20313c538fe3638e3e89eb1bcc27a46b58d8a40621aac3550d69504e2e092b083ab1b3c0ea51f78bda47da280c57b0a011e5e2bf87968477046c11d40e38b8a038a8f5c49f23d54a8624e92a098e300e40828c70a1cb11d48954c71a4de02fa5bdd0e52826118c22a8ef6958f2deca0f8ac718e1507e1b28369156142de22a90b6958f0d8c563541d8026006c03f541b8bba17242fb53b397a24ecc58054139dfe115c8755411802a007403f540d80ba44aaa05c5cf26e11f1e3e383eaa7d307bc2a453559e66136c82b4c2b858e0b5461551bd842212848de4f7d81ae042a327c64f13052fe69aa89828bcf179c9f44b9797f23df25b3cb97150529b65368b6d069e2d9a5adcb4d14ce0d9c5ad52438bca11d4324464fa486193a9dcd26126ab490c9aa418b83164ee2a02c5cf1c8d470e02991c296bf2d7c5b782cf17051e8e3d1822696f729b45bd836716d938f61388e3ca803170c83a53f9a182134c85d46938cba1a4a9f8d05709b23cca9f7c04109c24932155c01305554f8e827843b1cb54f7e2ee93bd8b8a17da894d01b23c2044c48880609ca7013c7294b7789262dda4cdc42d2256266c9de853922514f4623d80c0a78b440426590f8a77b44ac4cd801b0985307e33c8c1ea6ef134c9bb47a98f52089a931c5c10459109e3be842724c54ece1d68bc8a6db228c3ec44bfa65e12fa9acc015004602fa4cdc76b0bca4014972435186a2266a4c1c77d07e10d461a8836713054d563be86528c9f1df43275339a48649825d0c13109ed1c5e5d08716a66f103c00b8409004e47960a384f29337266c48c4eed9cfe03ac77650e98c1e11c42264389a3ca076c1c44c498ada1cea469cc4921d2234c23290eaa66b15ac91652159dd603ac73d46578d4e13da2fec55d0cad039e09b815506aa0b8c0bb80e70d6a1d4c2fe8818a0ef187c9af4f8183d21622643c5710e7d2cc61d883b316611f4e1de87d2835704dc0d54c83862a3e02617c5710e81278e10281fd13c530b67a8907706063ef2612d3d122f5307e09884c294a315a439d421580a60852477c03900f5238e47782cf11c5287e50f8a0e9457307c16c82d11835287e50f82cf1431284e5288a2b1425294652882d1059a320a528cc2505b230b2515ca25059e291a50aca2b142a321c1668c2e942b285490a4a2b94a228545155331802a008c05c435193060d4447f499b93360d3c4c4532d8b9a189a98fc76f016304a405853118422036425081109f731df41f64f4d8ef60fb278fcf1f060e)) (q (ReplayFast.packedGroup 6 0x77c3c487810afa12044138669194631bc65388e70ace23a464b48e7800e19f43a981d90e9a15f424591a915862ccc1b383bb055a166c7a646698bfa077c3c0875d000e122c473856725d2161c22581e7265a1524271866891cf077c3c0878511cd209e24085fd03be1e043c289ab0ec2001c2be848b19b23374652849d0c3e292410891e90b0e14d42b393ab11d6333a240c5fd03be1e043c289ab0ebe001c24589e709021a923abc20f07ed192e2e385f28bfb32840ef87810bfa1b444d5875f000e122c24086a50c9638dc21585f28c97138c27488270a190ab6003867d0eae07643a6864b055917f60ef857b0f0a17f466f4a138422161a4d5c1df0f0a04762d0811c9347402428649a1a5220fba475cdcf1be244842668d488a970dc468244bba9ba16ec225854a83bf4a0425d81df0ace32820efc4bb03be15f424588eb246628fa475c57d03be12eca718c96897712ec94081df0936127c64d80e5000e15ec24584df0ace435ca748523291112ee94080070af6122c25d84df0ace435c9198a4f0a46276225dc1df000e15ec245858d246607a40f581ed1482171c25d48e98a422b0a473c6a9000d1bfe0c6927d09821bfc1d141ab86b206aa0efc1df098e001c2cc94eb1c6d20362f08d6e83bf077c0f59486855b0fc415686d48cd3372c22f8dce8c87171c35245fd893232aa258c57b0afa37046e38d1b023e12c4406921e83bf077c51845998ba6104229fc40d0b9a4e3223dd4910cda14fa0efc1df0916120423d80068a7f19a40fb850c88f7121424384c70822338c23d8dc70a0614fc3b8447b99c6524426384c91b9614ec3b886c30d55077e2408007091611ec336876b200618fc32181df0b7512062e3800688f71dac66b850d08f638920efc76b098e122c00a81df08321614919926d0b1a15a499881e9224a143c23d8b7a83bf122c4d59233093e239a003c48b297a001c64785fd0b0a16342b381eb1426077c6468411090a1daca76859883bf284c24585fd0b1a07b40f581e9191e16142b3923303be001c25d849b1346268424044bb91d623a4240c481146a1dac71484bb0a1928d6a6e8771090a1b1c22585ba9427323c24585fd0b0a159c919857f142628d424d8c8a9427122c2fe858d03d2323c2c285670ad248cc0ef8007297a15fc509946d281210442cc4a139426324c24e8cc70d063312509ca3d0d0628ea2fec5fd142628de71b94090b31284e2458c8f03be1d7ca7289e78ace03a4413c1e90b0d17f62458007191e077c3af900309021e142f944818b5216b4215848083bf323c00394bd0afe15f424589e703be1d843c287811976337466c8ca5093a187c524821123d2161c29a8d670ace209c6f841df891615fc2be9233146e323c24585850ace48cc2be81df29aa325a0efc48b0b1a07ac64785850ace15a49369233237e001ca5e857d195e1044a779133090a18fc3138a1303be537c6e041df83be07642be8c6f16662b0c1dd929d258a17f2657c48b191e16142b492330afa292c24d8ca693cf323c00394bd0afe15f424594d713ce1a0c65785850b1a15a40f58cbd191a1212657d4bd13ce1a0ca6b8c8f000e15fc2be8781197a329c66d91e9191b5324a7749e78916323c2bf857d13ce32bc2b38587042228de65c8a37093a32324f3cc8f000e15f42458ccd0ace32a42c291a90b0e4ba41088d6713ce28bc24f8ca293cf126c2be8a4b148e279c30f855f1be933362be8c9709323332a6bc6d1191e52f42be848b0ec2161491985690ace5384a6a8cdb8da21a0ca6b849d19b55326263841900921354a64853509b2132c6a254f189aa5322a77c4d50996372c29a8dc68ff700443fd44819c521204243844b03ea4c3c2dd54ed8ec2473480382890dc953ae2f08d6f0b3138960f781f51c4a153266bc50b0a1207d43b58486994315f42bd8cd70932328286bd4270d86435aa74cac509362762a44ccab0936293a669c52319a532a63c09488991f53a451887610f0a001c2bf857b091617cc2f08487191e126465f4a31891615ec9198ca9149a12645184ca98936127c65454e9a9d215fc2bd8499093e323c06c8a30a9d315fc2bd8cbf1952036424d8a4ca9cf07c42a654e5800e104293ec18d24f9538e24e8ccca9c332946538683192d537e22a8dcea9bb1bdc37d85baa9b7036424354d980921062a6bca4b0d062922a6ac49b147d534e3f59412a9a3027c22948238022208a64ac5df0d8e16ea649cc950d06324aa67c4dd0821533626a8dcaa9971e142c254c989b2351a9c6c60b0b7518169c68186811f15fc2bd808f0c0a1122a63c5a70c55001e2e48006a96f1e042c24441888252dc6bd447d88fa0182a62c56b2351001e00394bca3b347646d854c387821a2c8b454bf832202f290fc57f0af652fa8cec4e1243d458e27082449af715eca6141878af615f432d84a8800f16942d1859f0b3a17146718dcf000e118c22f84551a36372c6e080971af646748c68dc722c6217445594c5087610dc67c8dbd007211f402e8d6f017200a43188103030d53160e181c71a7a456c6d851638cb615ec2be9162800f001c71bc4371b7903762bd857d0cb6133c06e8e37095103762bd8709099e1582003c5cb1aae001c6e380dd1a7a134c25592c790ce1fac45240dd800e371c24580dd0b3310ec67c40dd8cb617146e785cb1aae) (ReplayFast.packedGroup 6 0xf54475c4392109086610c8cbd087223aa65ed3851a9a3842475c21908c6117423288eb197a1f8c85293791e9132f67a29379212923ae84e93791e8d1f8e1ea846f109a003c008939b0861086610c801122451aee21c8d4d1ce519962e9884c843347d4231845d08ca19942d387e30432137484e90a519861aea10cc6650b4e117465e8219213623ac8498cc3998e4452475c4390fc508663f186650b3e169c8fa845d08ca0864426800f087223ac218846f213a13a485048eba12a13a484b42198fc605b408d866523ea131c019845d0cb6330c66686251f623ebc30b8f930432021c4754ccd8b3e169c312884d1f62331e0078cc588de10c265ec7e323ea131c2318465214a428c274811b214e05b466186251f6523ae203805109fe003443384ac8fc747d423286650b3e1f8c26e84e926e239b4005884c8fc74dc47374665a3ea11942e4866526e21f8c73784dd1cd91f8e33291f50fc61374232845d08c632f484d845108de10e484947e388ca11742318665197a4274228846f0d7519962e4846308ba1194332909d214a11449b8846f1cde1aee21c90948ccb47d4274811b0b92131c09a84630c4a213400586651f661f8c0b686ba8ccb47d427486250b922134005843908ba331433290a111d6425a662cfb111d63eba661c31b0d7533060098412997b429484c926b214532ee29a84c29973171c2e49090995f0c1418b831b1e8132ae6558303062a420a655cf6b05fa3d3a298c24b0589129e25387510a61329692f80f4886b155c21a4ca1893e4af2593c2a925112c6658c8b2b16622c9a649c5c50c4d323e95582f2991b1dd48e04c7789f649ac27b4bf782ca1b3c8ac834304960dfa5b0c65b02362d825c7c3d107f9075e08d92c1062a164c9f340fb807652d207ac0f503ae03ea5b1c23519de09a46a842e58eee05e42ab82e4968b032493b4b3b840e0b64064920d1c3d2cdea2991fe96670c1c7d346458eea41da1d9c0d727ee0b0c0fd864528ed0e261d983888a971e1c2a54a4f853a292604c923e84c7098c1328e56948338f47f24a3d8a6e12f251dd3f91ea528e63458ae4946f28dc7804909a93e2cec6b849079212241c014445f88c2117c77f4667823e199a51bd10108c643d2474c60b08a523562f785f10b750b7616e81fa82ff16b42d285f281fb46a407e81c3041a53142c6875f0ec623a451b88d481fb53148d48573041a16343af88e911aa400c3b18761237e509c93780fd201228e42d985b7231a1c648f4940881fb18b496c90030a1a143c02e817f03f6244406980fd01ae113c5bd8bd117d22e545f182cf0d524fc251cc0fd016606d402b91aa82ff04bc903817e946f06c4804850d146e16dc8ce4a37a00614340fd8127269528d61128f1b21220c0c7bc4a31a65630424fdc5b30b4a189a4f3c5b10b46189a4d5cbd127fa2faa4d1c5a70b3e17ca474c0b526220834a6291a90ae616343af80b511aa23a400993af0b52130c4d148e9a012143a46ac20d284e46a42b98ace8f1f47fc8fb81d48b231b1419f45778f1e091a1c1c46f28110b1e07580aa854b2fdc3f4408d8706364c0468da9054a0f8c1678bc1069e2a22152c23507c20f8c1f283df17262eec46a831f053e0a746d085af277502360468dcd1b260f8415292091a1a36fc68c845d070615dc1638b4f07c2364c0468dcd054a48246868d191b7e11741c18577058e0b3416783e5053e16bc1f1829d00420bcc6d085ff03f207b4a4c82891aaa042c8ba89fb05c627e22bbc3831b260a94686823503f207b41f183e507be2eec11c8b4d0aee4fb4144810a8aef0f7c0468dcd054a343468c823507060f8c5dd8239169a0f845e383e5053e16bc14e802105e6368417192091b7e11742ff9175050a35521c1c08d1b9a0a946868d1907c248246df845d07ca2e52152c08d1b260f841f183e51afa23545c88b8f054a2e3497d82e31b410a961528daf07c60f945c783e1172234ec1c18da105c62e321c1c76907c21d8c1f183e507be35a49cc8dc51ba20f2c1e484d30e7615dc5cc42a587ca0f845c883df17261da43b183a9075e0e0c5d18da127321cf2046cd9307c20f941ef808d16c623545c98b9107562e32046cd93046a26ac67b8269009e36bc5b188d51afa0a946e889e71aaa00c447485910119279e1f081ed03e60f7c12083cb079235e4a3a49ab9b262d8c46a823507c60f941ef8e8b1aaa09845a28b93171e0a246d4834f14e923ae237845091d30f841f183e5171a4bec9d348d5846a0aa46be48b5a26e00ec0a6419f9eee133487c419d833e3aac0ce8ece8dd7172c9544595842e470a257c11b09a6196c2574591810e0a462ca85910b1e447c148459584561acc3f085950fee0a42359c6b304550e261a582e30d6e1bac3b98685071222d436a4389902e20841c441cd830608342b581cc8a63154429848278aa2465493a88d48bfb1b0c284459b8d421a642dd41df8bc210b2003c007091617f40ef859b0ea7239c2e985870b0a079c3c288270cda138c352459b8bfa001c0ef85670b31077e2fe800703be0ab6274859883bf15fc0ef857b091646fc63b80070cfa1d4c0ec874d0b0e46a42c28211159a2cdc3c287811472330465f8cc305b20d9c1dd83f1055a166a473c7810ad21612413c5490eba1612334c039298117f60ef8a3689034b8c38a41df8bfa))) (q (q (ReplayFast.packedGroup 6 0x168c2d885ab081a103c109878917ea478c5c78ff91f220ea493e893f23a225724a6c8df12a2029c4a64951926e254416b896092a3387c4a880c912d207fc4b084970c6e32344a64e259cde064446f8e1f004a005c05c8569081210344a8895d1c4a2532737c9491e3639ba736c5a30b62102420681c11cd93e4e30f894c9e9316d42d18409081e1a9c2784f1b878e3c6a7a3c409081a103c9aa906520e641bc29489b69e37168c01285b10812005c20680bb1cdb18bc7364e6f804a005c05c8e6e9dff1edc07c4ef7881a103c9e74e6f8b4616c43158e6e980f1e0c1e28c07242139be204840d1cdb234c4a64e3d881243f271bc56b1b99389621f80a71ded387e323840b081a03842444e118d86400a6e8c1e70b1137360c192f28e8b03843a2497792ee491a6e2c675097936fe9f08fd8987f0eec58c4b2b96322cac61f4daf810217ec25694089b533f6c860830f1ef136867b48fcb0636436a17fc2ff062e32aa17fc2ff1e420c0478a42ff85fe0c647dd4d938e5a1c843b84d7d841e46426bcc671098535c64208b7a9adf2e545a782cb17d135567e880351ded34ee2f486c31add189e38d862684333c6c10c4d198422509a682c6070c121dc267bc66d0d5933be053843499d348042dd860d0585298e4048a63027a2a8233dc75d0cf5338e362934e988f070c8d44ab98f0a49b2556caad15720d3c1a48c4699bf12dc66dc15f0cd5336634b869d0b75333e1088110999b50ac5444ab995420d1c55c4cc797ba503c6084cc3a5e244ea634c3bd18d132f63b0925c98f712dc27b4c5d8d861b3c1bd4c198f06306261bd0bb09964302556cc37155a0d6462e4c2b9ef213547ba4c238e6e1752593c2a1053a18541d14a358d8a0d0a4f4cc2b18460b2c63d485189da50da3d3c60d0f4d02ae04480aa9083036406984508ffb475405f47f98cda14fa11dc4cd04751e9e3d3829f01320b123d1c73326591e5606b82c48cd71b0c2864533891e14ca256c7850485101e24e930484cf099c4f48071139d099e037806d14cd09663678850848b40b41818f3c843328d47ed40538a6a307a002c21908ba421c231908900a63fc4256908508ca423400282670bc63d0c8148407048a0064050825900120b0a122c21900a63fc422e908708c642242569085048a016c66142918c2614ec2294245843200147a180531fe211748438463211212b48429029080e119484682670bc600cc04680a504b2096c19c85350a7a0a44845866b227e0912335d029043e3d0c206808d20f219ac08481fb223600f47d685c104da0c3c674466b8b06042a203c03304be0a0413d827f1cd63eb483c8051080d12b62379452880f0c3c0b587a286734e7c901844e8523086422e908708ca42342319089000a014c7f882670a7614f4251847108de42142f1808d0b02160c3b881fb067210e4a3b82811cd5099e10f8f43081a02940f881f500be026c23984a927d614d4842908b026600a413385670ad6142c27f84cd1672029c51f426780be178c06b810104b209ec0264053843200147a1803308c64224232908d08ba421c10b8267013611cc2548451227614d42d3901327de422c0308087080e421402987950ffa19aa133c219046e0a44133901308ba421c30b80a122620a82133c08708c60864844845d210e0a442388469095a421402985db0806085c0028f4300660234232908d20522c9c15487fd0ff221043ca91270852045c9f7819509fa14d412f8267098a17ec83c86e30ce10a462318219211212b484284a308ba421c89d9013010e014c2018217000a3d0c019808d08ca423405290291c162c9c15482910ffa1fe42fd8795224e4fbc0ca853504ce43a4a1e91c520f112b610c846321120234232908d08ba421c23793eb00320194227853d048b160c0fd40058432118c844845d210e00142568245210a11bc9f58019089d12a604d8473089d091610c8ff108ca086484684632112023422e90870952160425690e9048a422c27f939f202632f422685a70b3e3334661c4391cd532f602985db043211a42148cc3108519ae5939028895b0864232908d095215ac04142458ce20912002c2190952118c844808d08ca423422e9087000a422c29a824521d2160433840058432333c256866b000a13f405784ff210932e629d943c8cd7178c3358cb90bed19ae3358cb9899632e2335c45d0432421c814800904fe178c10f840d0be632f43b286130b7619ac9a64cbd811a45142659090895b08642f1821f08ba421c206808d0cb2196c65c90910b76183c30991450be5001610c8e6b005a32f412f827b04fe3eb48149079283e03ac3f087e910ba1e942568005276d32f62f185f7043232f473544a988c608648448465211a117484384c709da1384848908b0b7e196c6638e6b0706421427f90290952333c7f84cd780761e2a254c5db080e117410c9087095211a489d8f972025333e01d805b050201fa254c45d0432421c2ed80530852210c41f87ff0f262c9c25490130a4e4e7a666c21908ba421c23190890706421489d9013205217dc148c08704be0a041438ff11f5a014c15480350521331e10c8465211a138484584ed2122196c2638463211211748438439210a491423785e120264faca29842d00323fc427e844f0a4e12a44338cc3a0521ffc5934cbd8432118c844845d210e) (ReplayFast.packedGroup 6 0x109406691e709060ef447044838b6a009c00b89cb06e2246c4c0814705de120a38ac3550e291e66204840f099a433238ac4090816103c86684ff218d14061eb8501106a4a72212c3bb12d10d461aa840b081a103c28890030a163844358875f0eca1dac0a981ef03d207d42a6848906a2195c193881d102e20b438a8919138a26c43cc893103fa05e49538979036e231c21289ca8f33384448c85730a3e26e238ac3552006102c207850b03d210340f787650a9a009c00b84250e2a1e642bc814d03911e662b9852311e51c56801875f0816103c28581e90d621444708835102a6195c1938817105a20740f7840d0eca15340fa876b0e2a102c2068489004e007c0128017120e26a44cf81fd02f21e64953896e884b15c42124715a0061d7c205840f0a1607a42c6848b0d621444708835102a6195c1938817105a207442c882b03ea1dac0f787650a9e102c2068489081e15343cc87151032231c8f180cc903326cc94189c68f3306dc46389688e2b25ec4b88975087e46e232bc40b081e384428888ff0a4626221a8c34506a11096708842509f3147c28e8918884b38444dc852312190d562a784090816103420783a90f32232c21285112006142c708876503de13e42a686570e6e13dc4c289b9121a26dc1aa881d0fa2496c49681792611195e2da85a30812103c35384f7130a26e448689b7137652841aa86e90ee61c5444d8818884b1e6421289b50a322432212c027002e195c21241a5840205e40d24425884a16d42d1922b0e6e1b84353491f8dd21ddc38a4905826e317a241c933138604dc47c4425919616d42d185b10b561094487891f090624144938409081642d41878f6c920b102420784ff120a3f54204840f061e3dca48fc409081e247c49584ff21f524ae204840b21c5247e204840b123e249c18890b4924f10242058fce923f102420784ff120a0c447ea49058812103c85d48fd8816103c7da84ff1f5d10962da85a309f248ac33e87370d4e146421248f98816103c7a584ff1e891096465854f0b6a009c206840f11f20bbc1788ce324fa270c4de86e9084a0ffc06648f9919610247d6907921220c3c2418f429197232c27cc1c509f12396362934c919723943cc88ca91cb16d42d187370d4e38444bf88e18a3223f23ccc4c7004e102400b840f0f324eb48ae4799898e16d42d18798919748ac4be4657838a051a241c4ed09051916362833c8b7306041cf454b838e45e21a8c3fb06a114a661f8b2a89f3009c00b81468907009c00b93ac880b1e1c1fc43f784f6096a1c9c7650eba1b9207bc7650e7903361c9899d120a0e4c4ce80cd004a005c92d80b8819b23941c9899d01ee03342ba83f6819b06dc4708409081a033207bc393133a16e44ca81b711c2103420780f71da614a476b40cd819a263a07bc0f7036e238476c40f7872626742dc8995036e23844cc896d11ca031c2a785750ae2263c4958993093a07fc0bc80f70f661f2c27c43f7931e029c4954393872624ac1fb85730cad0fde4c787031332279c30f8393125638dc4ca85531c790e4e4c781b712da102c206840f07260ed44c6927d080a26444cc879f07ee2392202c995131e157c0db896d08d210fc8dc887310ae45949414393931e26640db896d081610343cf88e5072626441fbc4a109050e4e0db896d0c3e18e43ba855f081a103c932848f132a49f44c686452616232a0dbc1b70a96247c4a4820f11f23fec202925d1286035c1f2893707ee0e4c493493791f2035c20289370589249e013820f003e46643af894d03f523e606b8405058a005c3c58926880b007c00b90b103a601fc107876107fa23e4202876b004e007c7fd894da006059a47cd0b101ae0afc3b094150b56074c44c8b251afa23e428d89649287083c01285b107a20a8c65e83fc923f06dc2a58027004a16c42048017081e247c8ef83c5054649744a18ef70ada1cdc0a7800923f225524a1d1df078a009406b928b0f06505410783e5004e16ac0c781fb1f1a24de13e8927a162074a48fc54b120b1e0410885890ae2195e4c9851f120916e62b48ef689f34b2448241b78a96252410480d70b6a009c2d180250b62102420783c7036e373499d865705de16e4493933305461a9c92e876122be491c73684f88caf06dc6e683c70b6a168c01285b10812103c7fd8d7d0d4e195c1e182a324ba39b48af84f989f252847a3465781ae009499d8209003e16c42d583fd07ee1d8460e925d124e0a8a0dbc6571ff6082406b801f004a16c42d5933b036e497415183c3124e30741fb41b784121dac3b08767282a491c19881b722fd195e06b85b5004e00942d885ab05de4cec49382a324ba1d84a0a92471132071c0e9454b929239bc4a6854b123e195a493c3c312ed247e2da85a30ae615d435689e70812103c4b4896112aa3e4c9e248df995e32aa32bc8df0b6a0c7401382ef0cae0ffc48f85a3002e44b449380270b5623cc90e814700d6465c0c946578b6a009c2d18409002e103c1ff8375126223cc0a38521125a15c432b454b929a2524737854b11f124a6199825a8a97152c4a1851b1649152e2a58ffb12522624492c20b2665152e49f88df243a152c03589368a9724dc1ae85a3002e44742da8027124a250c4b283710a9638ac0e283c31c260bc41818e68929b252471288df03fe25344b481910b6a)) (q (ReplayFast.packedGroup 6 0x1c6c04819800e35723fac0071a411e7e0038dea8f3b001c6ee4799800e379a376c0071bd916ce00682a70cae49021dfc5e51335039e1d880e6870f16a4642432185a24a820d5c205035509d61d58b3084d708045cf40b785c23e147cd826b1c4d008e19080b712be1e641c383bf04ea169401185b3002a49bc250862b129611444268e31208d0e1e13a8575016d0c8605b8275078e0c821c2c657070a0b341688996870b238c32b4321877e1e7c40c865707ba088c10f822111ba257c4a380c70c720b44103877d24c2402c7f38d91105a0e141c3879d064222240a986ed12811e6605b82750cae0b3c1e389468ef7423c0028ee28d4b0b341f843bf816e09d41e38223044209d491289450f32251a05bc0b7124105de2d285ad0bed02de05b88dd26b24c444a7894b0446088413a9225128a195c2d285b30c56257c382848f12b6055e2aa8854816f478c0ab8819016e25040aa88f6816f251c0bb81570cae0b3435281ff018e03941ee82230046087c00a80b71282252c0538ee11d8e345c18f83be82af251c35281ff0446087c12c87f502ae1dec2be895682af255c0ab88f6903309d41118221244a25123fac27504460884912817712891dee32b82cd018e0f74111821f0f3a20b4a2d83eb0ef60d1432289628e0b1e0495146a5a3c61a941d689468d4b088c1108275244a478c352898a8c9f20d41f543bf877e0faa2dbc557261109d68f18223044220644b385b704ea0eec1cf8181124116de40c89670c9e1c142db85a5127a1a9c40e87f48e0b24f41dc881d0dc21fd2327c81912ce1ddc32b83dd0446087c47b8205111619144a0895f069e18e4167898310ae193c7f28d8d204a20b438283231111222e49e85b7044608742d290c290af195c10f82211fee40ba3fac657043e08843fa481d8f3e195c111821d043e088488983051f2a0aa47c54819a3c6251a3fad0491ffa0aa480f479f8cae088c10f82212022409c1548fee875f001c6da4275875e251a11cc23911b21fd413a4321870e0c84191888a8f330eac49e4715a9160f22376c6b106850ebe1d7894486ab081c3be83548d4b24841d6894485a70d8c16946579276194674c9361043e4bc411082bf03d61d8499f45b58c3619422d8c7cb105e0faa2d5d0d91f920c1484045a38de61cfa2cac20300d605ca2c6c2112525153685d84cd1ea514be10685730395144e2f18281243113fe31b83a289f3025c93c448387722cd2222d113209110962ed8594881f0c149b3440d881a3a3421b8e90881b10e421d90de8817132c87b440989aa132487d419d833a3ce20ebc3b5189506660cc81d6880339241f543a38efa11121aace2d29050b861318a40856b20e494388d084371d9c39f41dd8d8a0d020dbd10121da1174780414f9c6243420a4c0a71df1047e1ae8369176d033e06b8530819b0b5c8f5402790b220ac247843f03ba499a00bc23705690036205840f002e142c0f4800d20061d7c2c4401f9eea133487b4017801a16d42d185b10b56007c487801724b64d1c7a489c10a4226d200bc00d004e102400b840f23ca007c49785b10b56168c2da890f001a009c2048017081e26d40a481391eea032e2648f72803f003400f93370849007e006801f24b63d24066401fa68e0036006801f0195033628b9444801b00340c88354819713fc006d0b1001a168c00b911c804b1df41678654801b003400fc51701961e1421285730ae2159c4f3801f0a32245c479891b1226187c0a7843f1216387c12188fb0f3e236a00fc027003e009400b8519120d032e28c8918801b25640068027003e009400b89071c22148c4d6400d92b238442da85a30812103c00680cb13ce03344798917123615cc30f890d0d4a4f12066ce11019a148c27c40cd93ce16d42d18409081e131c29086a51396120c4e440cba4b615c4479851f125900364ac8e11019a0b8410d851f023e256406682e10436147c801875f0816103c28581e90b1a054c32b8e110a9e032c06781fd09160f6c2008409081a10fc6aa800d10e6215c9578523139625e44e49265077606da10dc1910816400c3b5840d081e142c0fa848903de1d942a6865707b61ac4708854f004e102400b89191226242c48b87790c6e1bb448083a30752499448d85710e6e24340a4915c823f15c429189b8819f102c207850b03de103480187650a9a384429189c48197102c801876b081a103c28581f50912384429189b0801b05e410d88b30a5e1d4408f93650f2e219c06580cf00190d56708835509f2148c4798573121913e64dc857312610d5670884f886a30eec98492c5263503361a880cd06aa24bc27fc573136a16d42d185b10b56147c48744838c3e4f121aac0cd06aa109628c85131219053e205840d081e053a1aac5730a3223ca0a7d10509fe440a066c0cd0da2464a066c35106aa10944e08785019a26d42b88567134e270c4de814f090626bc93289be8907387c121897311da1e7c4df414f877a25fa066c1910b6a009c00f85a30b6216ac00b84c7029e120c0db80cd12e6479c1ba8371121e052449c825b12fe261c1778904829f131c0138409002e1e640a78f6089070edc4bf442586aa1c542128483019a0edc49f48179df6132c7804483832216d4013801723ce23840a7848305de0dc4a22448391f20c5447e44258e2a06441a883550ae2) (q (ReplayFast.packedGroup 6 0x1b1e01786c6884b11445bd44038806109271bc6150ee138c69f593f512fd38b67168eee853b0a7459a8a4e9c5b11748644e299e620c6c8244e258d86059a70fc5c1280138460b781711c1d30fe21c8e96983b30fc60e4e0983ea44fc1624dfb871a0bb42d78dc89bdb0a2c8ee80429bd7140c3b84de99a0a4b0a6f3d1fb232d3776a0b91e09b9b07046284c458b8e1c7ca3243a7874e1be46224dc38b8e52443534db589ee4574541472f8bc652a2343c60d26a61a1c493872f0dc93696682862a9b2317149e5865f0e5e1c8ca324955808225526c6c2b9051536063ca8d5d8ed61d843724d558df21bf446a4d438bc24c3a3b6c76d03ee143a690cd050c5124ae059892a9a2f17349d44d13812202fa59ac019166933de09b87d299d319c49074cd983da07e40854cbd853a0a7c008859f22392b4e4048a6315a532be885825499573254048818e8e631c943984c95820e03fc0fd4c8d8d921dc2642c76507220cfa496c0191259317e7e18fa9060e3c5a628c2ab22f5312e90b825a8b6f45f42db492d801e24b250cd2b30d9616ea50bca1913a20d3c50b4c498b5e0a8a622c6fd0b7530fe8b8816f1bf530d6997920e8e631cc43b84c1da2e237fa5cfd0bd09b643025c7c4d909ae43fa218c93908611b2636686c90b75184e309877096c714bc1e946df8db21b7c3b847a78f4e0b0259dc60d0b752cd6010816696671c8c39787709663172c0214b2b822607e48944b258c624612317cd051b2618ba56cd3dd2781290693d911c925344ec5bd45eb8bd624a251ec27b029528d611b823503f61c44a5449f58efe1cf24f3c71103f524b600d892c93cb06fc0da81fa93c3025493c809522c206e4031890e939b059c0fd49cba1660c6c7a849c9824a269a4d4c9a921a9271e39394908223083c08849c586263f324e1c5c5298e17ca4e0c60d258523fe09280288e1f1c243879048890305e43748480848b091447f49bf8ba6138c67b49bd937a26fc4e8813d139926fe09c813b13c126f64eb8a1d026e27924ddc8cd0e75109e31b842693733a745da49b7861e0c4c7d349b5861e3e8a3dec7bd26b926ce300938a848b0c6c12242958b8600dc14a489790fe225a4d8cc45153e0d3c61a40ab806a02aa4d7c6c3200926b62cd898493530c6c7b349a7a5560bba2a1c54311f5267e379818e933b0c5418b8f3c9337138c2cc49999d3e4c824cbc63905a2515a086c91302192576104931891bf237c4ae8f188897112c37d94e70911062614b818925360b0a4cac5cf0019264e2e2942493230e348c5498f8f024a1229cc5030a6e14e44c6c77100ca43923f7c1310cf21fba4c5cf751ee6133c7bc4989a3ee4e241b991588b1708041ac858a91931714464943a8b6316c40b8816d1e2d16c6715816f1c1109ae10083b70b6209aa4c3c67125f1261649386e4930306b489e497f80ca10c202dc05b050249ca4bec5a90b4217da4bdc5a90d5525e62e6868682d3016c13f816892ef03ac4fa497580420a8a4b9c00f25d925c618f82f70ccd0fde2f183f692d300ec0a349678bc617da49ec03526cd1a4e2e183050d2524562d785a10c55240e2e7862a91f3003c9e948f588261044007916c91bb3c7c18d8ad880f3004403c41ab8eee157c05381aa8467172c11946c7862605ac5b045b78d8e057c285401d803a24f22d6c46520a9169618d8f3e880f1dd430f8406870b1b0c372421d82f216da00ec8dd003a05fa03dcebb1d960c1476e401d8b5a0e142d2801d002a01ec32b821d043e259c47c806d122a23d448186390516081c1a2849f074523e603588f892cf088c10e896691f3097c32b8915120618e4103896906ae0ddc1d188f9091607a4a1345ad8b5a05da4b7d03f1f360c1481245a58b4a05da2d6c01d002a0dd403d8ea48b4b16942d685f3003a087410f801500f61b84145496d8c3e2fe24b4c21d043e0b841ab8f9a92cf389c9818e5492cb3cf479683051e25258e2e386ac80cb019488b41a1814e06824b0c90b039502860508617054125767e683071f55256e990810a92b31cdc33682932421255e9a7869f238a245c68942a581d600c4152941e84670a1411946c78a1247fc36382ee92ab024c91349518ace16240f480e8929b080c036921b28ad2526024812709ca05324a2c66d09c6483a4a1c5e3043e171c49fc6dd228a524430a85ba9277178c14085f692731794a33400d801a33a249bc00d19b124ce00692f481f7003407d48d5801a23522cdc00d0b3519a600686688977003425d4931801a5372497c00d192924b60068c50925700348d54927801a4d5a48dc00d295d24660068e28922f00348a84913801a4d2a487c00d230d243600692009217003496e4907801a45aa464c00d1191241600691c8919b00348d24711801a446a318c00d0c6100a600680288b7700342dd40278aa618dc30f87750dd2009c4668710920319d429b84c491ff2ccc7cc48fd806e103e32e840e82a305441e648fb83e61dc247cc223043e28d21c3c5a1070d0c863ba83208d4b081c352435585b20d52205c4d50815009631c80248a9700e42a5452987ce14a217fc3a905fd23ce24b8b3a85cb0eec172426384c2098a476c6f31891238e33a8a3c91c339445b148db806a221246cc2072905234604a8394800f001c6a148cb800e370a445c0071bd1215e0038da4903b) (ReplayFast.packedGroup 6 0x31b45368261168d326e49d80810a260d7463bc0090f2924ee0408111283a50442fd810106ba36bc6be91ff12fa3ebc350893a98db13dc8be8218927724ec5d8cfb7083d2d36769859a82bb2d340ae8a8a969b145c2918a8491fb3acc7bb845d1edd189e2e68d050c4d0d767c3835c8c8b184c226420b92d21d5c0e2820a86bb0d7401d941d029a17ec9a489688adb06c470c435d9a9a0d721b2cbb10a3229da1aec35d0bf602042b6948116990d7604085fb1f820d942b686c521c21e1491e8b5f0b8e47342fb8c8d0e3a0d722b6c5fb0dc20d92166c2ef05d6269c1c7888d071a0b321c1d26b0b5e32ea1b2c56d070617ec04093f10c8a52041b290308c8b4fc42b68fc1070617ec040811106ee0f7c3c38a83094248f432285f90522494c8e24645a7e21b4428c8c971d16502447e917d0bf915b62fd86c5269a4fc404085fb1afa3f041c1811109160d145af84a108a217e464d8c8b158215b46364543840a0e8a262c5431df512d65d48a7706c62d1a1c1c5fb282213145af83830d3e166c1aec5c7239a24ec2fd80810dc2520436e8b5f06ba17e42d68291011a45121aed41d28220d74646864522a647bc1c88edb17da2eac5e883b9205d0e0e27b8b5f1d161314a0e84c71f6a17ec368808118ee17e447e90031ad6507408881090202039425a82f105de47fc0b28edb03f6017487283830736471231dc4f709f631dc29a863aa0070e1c7d744c5a83a50442fd85c516be4f7c2fb8927201216a426284fb1a8607dc6c9865e9cdf29943378129825a04a473782ec936f26dc7cd8f2f063640fa7f7d18b09e135c63098452860f3cbc81f8307204916b676885ad20a52d36555903086bb0d34818435786ba0d5c53e45f9969a4132088cd4d0221047e30589028223400c08f8daf1fde3e4c8088d71290217e40885011823e3fbc7c991bf26f53fbe8c48fee92c31cd4a58420b87be25a410589612409047e8df8fa90102404468c811ea023400c818500b9f363cbc1819024a0131a7c9965003a37e400a7f8c3df00123fc2309c60f0c2525860d78960a0070dfc68c808096f3002492e841e96ef2ddc5bc49b7936e3c4c1888f3c9ffb0c647d34ff9a8f6299a496c009125a107a4dac9b51e6d3fbe0408ccf237e035c20f80811a3246fc1bf8ff908ae35347f74ff9810248cc3c0862c9fef144c1bb8d809fe7241459980229c5338a47ce4ff19666477a5d0c12517413fbe56390308b2b1f142ca4edb97562d3c1ae8a7e9da7185430886de92cb0f8c3628d04848b09144b244579fde3b4c22b8eda9da7118c22a8ed29fdf3b54830845d20d5115e22b90629fcf44347744ec58d863f42536ca6d2476103c76280051fe52dfe24c848d16fd3f965af8c929fa33ebc907915d13d13f3e3a892948e7f1dfc39f4fcd83d61222646c3e3191935c6004841f24ba4c5449441119ae204425a6cb4d20a93f2e92982910ee12d3622e8ed095572aac5a64f1f8bf652040404b5f8b4e167c2fb43839d9a40f4a04838308d24dcc81a4aab9e3e2eec1a98a7c93d327a45af4a6d806a00dc759456d840a13fa16bc9ff169e0b5c5f4436586ca2aac62d83531505131627b84fb098a15b4649434d869a29b27e4d05709aa414a7e0c5c51f6217da7dbc90d05893ed676880331e653ece2e687271b493ec62ce94c69f5f13ec27b856709893ea6a018be8874b131c1d249e183d207224cad38713c11b1e328899489a7134c363400d8ca200324cbc49f132d2c968d18b2492b3137c4ac4933a6c224ca7a5c77d28690e1e2d78386920f19444834e9d8cee3d2a225c63f0895062606d8188985714d426e859f08a600842d084c296c30e342d0859f25ce0a8a2bbc2371d3914062ab8500842f085c2bb43b389a62d82166c3e507650ad616682b494c7131c5314199806e0662413c3b1104d20a6303882896b70c5418b8f5e823f047c5ad4b8f971e30aa67bcf331f3e0c0c8144c59a0ae3e7c18d8f3291fb415c8148f9f11fa3cca170c66f05c10d3662c834c86d307f467b405980b20da27cbc31706023eda7cac4d121f53e4e768904f08c641527c8ce7b04de3f0263ec36118f92b561ad835915a93e2e21c90b488c342f42308ee8955319c4286436586ca29ba1a6cab1069a2aa2555c363069a2aaa201c65d08053e2622d8e8e98d34b140d44c3b8ee61a1436a41d783ae30ea13ac27518d13e16318850c9eeb43fc91b898a9df74cbc6bc4a0194024f9259bcb3703a9286650c87709db32ee477d8ba8917f2f3c45f4245826a0912706ced91c1a2f7a7b9d31f05d53d461c48a7a9c83098c7cd8e2b04d23e22170c66d0265098e170826304de09b47204f4b87220bb2728ce51209d3d2604f844e9e8f02cc05a80289e8b0e447274ee19dc229f24aec3d312ba0f2a79cc16312553c7e1b1834d14f13c6ea48937c9df70eec57c4ef78ece1d02770ca8d0776295a76cc3b9076e2c3a76bc4631ddd1c5638a83d29d8f45745d74b4d969a299c1a78b489d3b08d490b4b69a30a47dc9a1842c957729fc5f2851b17d527360f780a30e210e96260915c830b0e940c289a707410da61f18711005207ec096834286cb2dbc1a78b6886bf015c4e6411f823e0d941ab835f15750d965db836906ca2a6274ccf9f1d1b415c18290289cdf0f840fd4e6d9fd2396a728c437209538f689b932f09ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dce1f082ea80bb0174872427d84fa015a7b7c05d11dd3d063c0923c9e7f00c40394f1f95224e224e8caa113a20b445474f1d9cb610e48254f1384fe259a5b4c25916d12a469018a90885f518406f80e1085d2a4654894530b3a5062780ce95060a39aa132cfa71fda09947334efd8f02263c37981ed23f52ce659c8a5e98db06e46364e3584d2098471a4eef8e361c9ca324edb99864e7215ed3a329460af47b945b38b660afa764c4bd22b9260e33889829bd7480c92e82c3094607aca134c65a0a2415c267905298534bc43ca84a2984b480c9cf8744824745ec612812102463252597c0af229a4e2258ccc4318ca0ec45974a91a406514c4839441057d132626490508a5318e431b8c2884eb0cb41978a9111f607ea0ebc1d7163214a413a41d78a52075c58c44f38fe645f42794dd1885647fa324c6490ee1371648c84a284371d8410d4c8f8562170c1178c170d2508fe91e84a28317062c11f4315862a0c5c7bc4c33802230ca324c5770c91309e2ef8d929307467429b8deb1305028e051863095d73f1483f830521a519de97d86af0cee4c5a548c1fb073612d250cc6f31b890e861d0839f0eba37424c1c6712425102e205855d0ab62df2205caf50ab22baa204c409081519d6947898285271d7c50c41e583ca307c149440b881643fa149c3a1073e19d41494a198eca1dac50c45ab952216aa60dc75d0b112cf625e888d16a92ce659c8b3c905320a46494a919f2e3f8417e90a88f17182ca68412982520bba350c6a10f163f7c18c8f1c86c3306c61383611521267e12b85770dea08dc11a825704aa32bc2bb80190036267a1a5c34b06920d845e149758c2a0e644ba8c8e9d8b11548644e6395d2029c4f54e5181d64dca71bce3706260bec7a04e379c6e3daa720c01b26d138de17c90829c47233439e414989360522708c52117d5377654b81d502b936ee53f852317d536be52b834f15f535f64e78dbb13f9343682490470e1241121a5ca7915160d2c53b4cbb85160d5a1ddc9eb13ba0eec4f94b9f973e3d4a64dcd0d1c6e37224e6c1f51399026e04d81fa99071bd41e44c779dde434423290ce98e70c0418c8f3e98db050c0d68065005102e604880b8955342fc85e84651dd124be6a185bb125e2aa25aac6710979190ea488642925b41e47df83052181179e7c58e7684e709b41398e348a0742fc85b90b886af3f041ab418f8036063a23fc4b30a0619121abc35723e217242fd85f70bbe178c9a680b70b9217dc2f085fb0f0a299c156858903d24c3c5aa435787fe0d5c2fd878518da48f423f84a1042224b45af83ff2062082c20f8fa9276a4974a4e85e704a6003c794910a98db0ffc9bd82671cb511fe2fd83ff1a3211fa627d3ff16b12f9673d816d1eb1209e4ff8be516022f9c5f18bab179207fc413400b9bfa002c73149a98ba626a470c4aa39c222a8a2f3d4970bce1b14620c94326992ec67d7888d130d2ce628d8b388bd3514c2f44b2d81620bba58ec5e1091124fe110893e925b35742e391cc9217443c485892d2091098e7d18e6104e240da05bc0b71c82098c71140f181e2485481b4a6da3f616ea52ec5c9245d1b2636483408bd3075421691850bd20d024f4c3932959063e00c818f22151a56308861522891a1e110868685e702c4179468f8d2a164c347436d903e0db24f0c2051305272e36e86d7120a52444b149a989d210424c5c5c9284924ee17d8f98926b272c7de492d86223e7225ac0b105e10d5e25a83571ff1242e887902e91bf0bbc8be8cda91af50e45da446188c242e223fd37b27c5032e30984510a8211fc0fd401f803e135c065478b862e320a350c9a91f8d117e46b845f21fa118c77e456d9dc60c14780428f851e440226dd0ff060a423209dc13d02762972081c10318822c741dd8c4e8907120c18b82fd2121120e7ed83011f590d767ed84cb1fa90bfe17f88de8207040c63983bd1659040e1db848280b307bc4f0405780ae353404640579a9a020402c810502063b2402b835d0bf61e1c6ee83fc86bb0164764805d010224b40828e50841731dc20f41b187c602c497f41698b3a4922088cffd1e25042632b89350596257a03fd43315110166088816900fe0f7c02c9329010250447c3941d12e604242b6890a80b301fc1ef81690076044404094111f0e50743c581010212082c4858969029a06c40d7818107fa1d7c3c3837b00b21ae47f742cda26e053203fc35d02d200ec496807e82d335341ae81110102042435084a1283a17ec4be878502d20f7c78f91e31c3235f437082cd1276457426d84c292771b847458daf150624ec10c851918a524ee70c86db07be25f42fe871909b714dc00491c482d305a42898111010225f4a08810106ba136c2e38bb089b705a41bb808112fa17eca0e835d269a3fdc7624169810204442fd941d0d420424080816906b90b6e7ba898b09b63e520b4c6c507c61e144be923d02d24d342e389630bee1c748fd416987c625f46d791ff186a3a2c3708fd122ba0b6c0b48218874b1e143c086a885b7310c5b282d518a905a60b4832d074a0bc416d93f6874b0cac1d2879513d11a86088808102020d742fd94111276144c4be8a6d0dc21a84a408bb094db24ec0408111283a25f417785fb02124a4c7f285131d1612847c38785247a159c22786d106ba326c6b781b71b7e) (ReplayFast.packedGroup 6 0x73610c901b23c201340e6802318a226640598e3b1d3508660e68023009a010407f8107024626040fd80b30e22478c1bc41cd9b9a013204ec97b026e1072026c09d0be21b6c3718da5013a1b8c36d83730be217bc026802304fe0a1471181cd021e122c96f93dd15b24cf410891bd1efa042c4bf8ebf28da040c1b28009043225d417f41cda49e008c2f7933d04221b3468c858901fe0a8405a80b3039a4d240da89e512fe18c425f915d1db23c72150cd1901fe0844366924f004617c42f78e23267a383499093eb054214f417f89b91e390a863ca8009208102764e18285009a0274087848b25be4f7456c827f042246f48f181fb1efa268c0698841054208640818743091b15c474d41039c1a040c767904708ba410a10ccfe1137210744bd8afd026e3684758845d1ec9027602691e30aea268c927804d04fe0a1410886cd0432219406b8795013a3f1210cc6cd023a493c9fb901704324f8c7f089b9091a1a8210cd3f706f208441a2848b01fe08642c08275096915d6927854389f63a6a25ac2ff0b7226e47474219820e03fc245880b096a0bfc4dc8542809b013410c820f267a4a4c74d4219809a08642e28d910e46391c8e24219809a086413f93dd042246f43c08f7d0216034c06a857507921bd439d85710ad247d422787c31ee915d62ba81ca809b08641428a13041e4cf4085817f193a0134489815d18f63a6a64ed2df1939284e10c80e325be4f7413f895d07a607ac06980d501ae03640e593eb0ad615cc22791f51e3a1f0e7f08f270839086613f828514264cf41b783f5134638c41e28dc927ee04741e282ed078e0aac107924f0d9a405c3e1898f1af2457410c8bae9c6348cc10786cd1c624cf46c8811d249e03fc09482191e91284e13f8a129f8b002478e4a13a49e08443668e311f8a284c9698781131e03fc78e80091db23bec8ae4a13879651fc1e9818114264d1c05a80b3192a05fc38883789f8b1f0ca3f84fa9eeb1b349f58f1c993b17242f98d4302b91d2e64e852315811b3610880d90942044a246c75b091a2fca2f2cf751f8910b63a585e527a102761bc809d1fd21b34216409d86f23fa404e918506850276196809c9fd309640b2809d813a07ea2a1cb8d17522ed453b86390a853f96585855b17f93a9e5808be30aa22f9a468c76711a249725efcba317be0b3c6094aa7954e2f6a57ec9b91c1a25ec90583b1076e2f1a4bdc97b15fd1c3e57e8ea7032d1c36386870f20e93f8e838870b20e53f8600487951fbb2f44a278be89e4f380c0b688fc9db300245ea8bfd0f2a0b3c5cc4ebf8c262102722c5fb16be05dc2e293df1fca249c6c94c5598aa315c30f8c4c9c6b1d843b3873c993738d47224c3f8dea30963c0873c927324e42194b2da8f230fc596497b9e4e2c2a47dcebf17f90e7647d839d1935237646e90ab1fc60c0c7c147078e0e452a39fc59d12f50e5e01188cd0e7d027604e8397189212d229ec0b10a7910be2178c249c1b383476c4fada6d210327c2d3691e393d2646b8324965b3c04a3c453d965a22344d344278a7a3d22081c10317a22fa4580842717c13a9e5e383b115fd323e1828c8e9c5b38b48684bb1976213da313c7650eba189a0a8d35102a138e67388e39060a3a9a76bd1091fba0c1484f4545a6a2482415186fb0a893a4e1ef93dd03a632ba747cbb515f22ea45c6863904020e8a201c119080539b645787bf1161390e76b90d08a8315042274e2f9cda3fa471782611c85380e7498e8f08ba380a25bc021096e3e122dbd1ff0b6d14c6004853108d93e4612592f09c93383c7d68e6695d73924505448389062baa7b9c00908da0f943b84e49a5ee304252dcec11e160c6c75a49a79ee6269a42acbad17562e345d98855174d13467248a5a84e7134485d426384c609cc7c84fdf8dc217d2051c0a328d93f6e92d80829fab01040a64fd183d64a4a7e3c1ef24213dae2bb825c94b329645db49cd9f7a3dac17a83e1255507764e681dc9f870bdc8564999933223e24c0c1f313013ef69898934990f1e046434fb78ca23eda7a2c75d1e893ed62768e4c98330f1460c42bb8c220aea47fc22311fd2cee1108b3a9c6317847184cab820e32aa622c72b188912062ab8480946b087c51a498183ce26024a6c49f1299140610085009e8b1d9c7a24f9997be4c8c6094f8f926a1f6c17a4f6b926a1abc17a4f3d974628341688c12814707bc0fa80a29c7705140a180289c3b2bdc1688b0a9987501c5da408b97a2022c5f44b35814e280a3d3c0090f4e11b24bac9750ee123a600482c108d91e2e0b781711c39026e04d8b3511d104b617782ed025a482a2d1c7810ad2168a050ccc301410aee15d8e3a81371e2c04d88e89c6f0c047cc4b5b84960752547c90d058527165478bb6926b24d471b8b5b138a3c625adc30d06163c8249ac93516b63f0c18c8f168b2b3cf42ca4e37861e0c241888f6a867b38dc96b433b867a0cec3af8f80930713844c147b39f1e1eca79ecfb51e7a0c2c8244fb5861a0c4c7984a8f86c20d9c5474a5996360d9c52c4595a05e40fc18c8f2e85a71054208857303a107863be83f105a620c40f08594830b18241f09139030a0f8c1978d049f5b0c6c7134a998a2a2a627cbc28900ad3e5612c8ace8c3b004c30e4f8b8ace114a077c03501dd3e1e19783910ee13dd67b0831b21a5)) (q (ReplayFast.packedGroup 6 0x2c1a013cb0b0a462c343618785004e030c4ef84ad160603141ef933d0ee22b9c0af807101f1057e99e82112902035c8f18371058a015c4688e9281f32b9c57b80d1059603e457d8353047103e61b8878e818b148c58680c313be2c0458584ad0eb62c0c1088aff040a031457b897b01f20d1459b8dae81f31df41f8829b106a2c3c42c898f03b903162568785247a1b0c01383e50ee20314a29946d0a12057c33885370986137c89f934c818b009c3ca40c39616148c58686c30f0a009c072849f00da030ca1391bf0b0a435c0f581ed15fe153c252877105b20a74373853716062c24242843d0a5a21cc43b87b5106e20e44f08af7068a36bc5ad8722818701b4585849f01f22bfc16c877d01862bdc31c80c7056a4d1411b834503aa36ba061cb0b01f22bfc3be82d90a462c34101806d1602127c0728923054e0784587862d0c3e08cc12f86b515f636bc0aa934507e22fe406180c5106220d43aa86350f8a206c3db832702e60ca407a81190066085a119c0811cc907860138523161a1e1436183e50ee22c2c07c8aff05b20394101938f017a2c0424f89210de208cc8ff8dd10d6a11bc4828ae701020d8c0f092c30b9204d47934233804e148c58687850d861dc43788b0b0efa0b64036820312422bec6d7815507e2147c4188b050f8a4a4c2b8869f02e607a409a892f0b9213ea07cc523161a01b49c78b0101ca084c07c933301c20204391837104662be45808b0b161e18b430f897d0dc2052c0948e3881f301b4585849f04062bdc70e80c701f21edc4538407161e08ce7508232853b23cc1aa841b23fe36ba14dc637091e25b20eed2831611009e0138b0d0a46295a013c02716161264580402794ae08cc5858761004e0844121923d252607745814027804e35741a28a571616002431989df229201b410183a315fe084c8df8375268202f4a0d93df08e2380c58040278bba295c58580090ec218cc490867d0b361a7c320863f15f22c3c57b8b030eea009c32a923d1c3222a44ef8aff106e0d6435240278ace2c240138b008467147c58241dd8ace2c0458785331611073602b835682ef015c08941438386048a086c0ff1302325207ec1dd01fa13ac70c40fd80ae0774080820f02ee17ec3c383fd0466073402b8101041e050c07e81c1021907362fd820f07be44f40a380d919be077c0e642338bf61b6c02b83df132620a47f88f1c81fb015c080820f07be03f40a1837b12261e1c08584b507f9077670c943723c505fe92d867e820300ec02080470092003c10783df25be4f74488817f02020dc437093eb28da25f41b286af165907361079293189e0c92080c10102fe0dec70c808309c245340ae417f82020f7c01d933d039a020c0a2c4ed1c3104068f183f5290903f60a18145041e0f7c489810b130202cc4f340c185d60bb40108c48814745143214025859e4ce4012407780ae0a0414483ff01fa04146a6807713464b0c0bf8fe10146377455440a393464b0c2508a0104a619a42264077814603f402b85f127920a2425094090bde030489d82210f0a3534080810504220a0403a807703ba16bc30a86111f6e52b41198d75053a0a6c0148e3d172d08ce046869483bb08843c285f10bde0a1c144892711aa26b49a6866f03ba0f941f0829e83bb24fc45a80090bf233dc5d540c1844226bc361946d269a07dc33686950b75028e3c280570be217bc07e84a128123534080810509160a241ff828100ea01dc9fb823f018207740ea80a30cae253c4a088f7128e257c31e834f040a0b3c1d141dd87fe122c25093f703ba140c20e82331d85140e10885f90c5a4a4c5cb423387fe107428c8c05059e2e6a060c427110603043c294ad042202348a287710d862e5c16e823283bb3f745e88a7f17d22e545f0894b040a18f401283a3114e0d3c42c8bbd255e10f40ee41b18a3231ba054c0350f5202a207ecd1901fa333c6a6805705120ffc14089a310824b0c0d88b7b135503f668c80fd00ae353404b828105120ffc4d192c3140206c681885031fc103f602b807701fa02fa0bfc17f0bf60a246a683ff135640c20bfc1051a9a17e42fd817f134606c408284a1089a36ec2d686698ace3a6a0d8c84100ea333c334821105120a040d883ff152e40c23cdc7611ded1c8e04083568d431784662467b8dc617ea318c567096625442c487650fb915d63b8832f29450ade15b89948667285429188a084af0ccc12b453d8f3602f20d1c1ff014e068a06ac0d512b50aee02287fc8467159c71e8bb0820747dc5b4404d839a01342f886db0dc63692026c1cd1a3201340e685f1082a1b8c36d85ef04fe08cc1b9933d0a7a008c711857527ba4b7c0818209272e3a7c7be80d312d651b41b28631149e2c9c15d92ad0d5d18c633b8b2c8207122c3fd8e0d237a48f47e581031c5a3f822bac12303864d1a29ec1cd009a14f40e293468a7b01340e685f1082a4cf44b983d307921bd48e2800921ca3c7225ac1c102450a863af867a839b270c02681cd25be4f74150820f06de24440fd80d3096a0f1c9c291e3134607141e1845111a62ef45d58beb17da0e245e444b5839a4f7496f82a1041e07ec06a80d312220134041938513464fac2288dbb11a61384285815c8543073496f93dd06f212d474f82a0896b0de402681cd12e60a868de93eb23fe057210cc5710e85) (ReplayFast.packedGroup 6 0xa2a281c5cd1ddd12d62db84c0808b0114a23439f830219dc1cf44a5809a0dfa1fdc78307f5121673f83051cd10ece0b683b287f7083c1fd407da55601f21edc1fd040229f21ebc3db07ae2eea23dc0351a5a504a23ace432195095e3b2875f0aee095a215c091012a0cb433b441b8966159c9a844078cb6230a149c2930a110f8621b843b1cb90f66004893286f7178c05b42a184fe0ad2130c1651e3d091e18e836a80cf0dec73982a1205a019c7fa83d91f76098412390ab080e1f84a0983e0880f106c850840707b23eec0338ff504c21fb40ca90970fc6424220dc41b07c30f847734423820a3dba20dc24721560f647dd80671fea098401a94130fc21fa441d87ad2721101e1ec8fbb048e42ac2e080671fea09841f08ee7000a504c3f487e50f5a224c20390a1136602aa203c0671fea0aa480a9245212e1aec8484247a122216c7739091281639cc07594b300ce3fd4a058e73009e0f647dd82611e9e05b47298f3f0b1e1e843f691230846091c0089015054e47b2033c3f11ce60f84773902d07b23eec01a826f00ce1fa411390910b9210547a7830f1e2641f2033c3f11ce6019c21c909680cf1eb41f88e7300ce0a8621d90a680cf019c2f190910866514c81683e11dce0fc473980eb07b23eec6d387e328aa11dc85082a5015642ac22d93cb119242a4361898929361dc415086c687e30a0402b43e1a49e42421ecc62521210efe29a939e86f73534848428385060132088ce29133a04421b3d10b292d0d966b880211af10d8e16c8ca511b10d8663992db1ebd0d6e4e2836106b60d64549435595060d5456a8c7c86ab2edc1b38c4286a7008c3bf85ef0be2388a07bc75f01ed0c96394871d292229b2191c7191d910c5618a85e485ab2e545f482d113fd0ad62e48966853f169c2cf92d11375085e10b873a853b008c79c911084371dac3b7821b1f661e6a14dc03525324ac213ac035006237f212cc9f700da29da11cd25125724f6a0fbcb3517c506760ce802681872edc53b8bb5171a030c4fb412991f223ba03ec275025100f603b803d050e01f20f0d0c504b1067e64d919e82e705e49114149a95a389202ecb971d361b0c3c281730292017405e928d26420844919923d020a03fc0b193eb0a121db40ee877082c700248958f1c80bb05240b98e9b0f0a2e5c0cf823f0946160c0b191f503c251b402e83bf1efa22320f0c6c3033e1e1411f85830ede1d9c0f7898d0a1200240f0946b0c8a391c2fc41e18b06263c29a862d0bf105ee1928e030872437422e8ef482c72e5c74d81730292067c3c2823f0b061b0c0bd81f503ee1dc40ee81630a11077629b8efa82c7058c9f5417b972e3a6c0b98149033e1e1411f858328da23d4046946d11ea468c335853902f5067e3c286c3284e532c86b81e903da51b447a819f0ee232e429b8b7b1b2615e20cfc009281a4f8a0bdc6c328d61414a34808d125d05260b980271d3612b405e817b0ab6147c4e78149151a029c24d81ff151218b430f823d1e1a3c246508a7d0b064ccc53341499d3612b40bd851f139e05cc05e8027033e47d40a4419f82e63a6c5cb84ad017a1e140cf800908ea078403491f51e39067e74d8b970d861e142568173017a009c0bd851f139e029c0ee801d033e099c119c771042f1bbc37888d483bb0f7c3b48f731a21067e36181dd0ee2339496c808c82f705cc74d8b97095a02f401387850d862a0c50181fd0936029c036817b033e07840ee877107be512468841dd803a1b0c37986ef0de21c64215846f126e07720f0c01d123618fc23881dd870a4b0c8fa91491c05067e25691bf28923b520bdc027095a280c05e8c010abe029c24d8bfd0c5a187c11e8ca11e123c345ea8b530b064cca0b9ce9b0f0a2e5c361925b041a2ae499a81730a3e30040cf81e1095a07745fe862d1406187c101806d02f6280c4a991f51aaa2d4c0408ca1014a380a0bdd25b18022ff430f862d095a1da43b38785179605ec33892ab292245341c28bbf229239c41718bae82f71e1499a8bfb179605ec1ec925b180208345fe84ad14061da43b3857b15721b0c38c870108ee185477d866b02a6480c5cc80c726da101a0f0c7690ece1e1499a820d24b61b0c0f091ef200a19c477d80610e3107863618785266a51ac4a986f90dfa1c642f085ba833f147c600848b033e2fbc5fd853317f9067e60087850d8612b45fe862d1406187c3ba820300da067c3b886330012191c3298b99114e031c77f419f87be51246cd41739d361e1499a8ab924b62e5c3618a8d150e1ba40cf81e1095a2a2431689cf0c3e1dd40b982170ee20f7c7b98d9a842f2a1c2bd848b0012191c23a865314ea1c6428491ff113a0f7440085a10cf229e444484110646423a0f0ca87150251ac21f8411011a1dc432280092099067e74d8785266a2a1c92d8a8d268e2e5c36187670ed2067c540946b197210fc208862f264e43aa0cfce9b15722e5c0cf81f508ee51b20cfce9b0f0a083499a925b151a2a2430f862d0ed21d9c5418efb033e47d49e2419f972e08343b387691d361e1499a8efb229a2a0c9a3925b0b3211ec0cf85d510a21fcc7ec90d114ee0bf484741dd8ed21d9c254846f1df614220b9c6330c721dc41f28a7482bf128c2c34027804e295a07cc6c525c1031616a836307e1030e063863905a22532013c0270a32))) (q (q (ReplayFast.packedGroup 6 0x24fe0258982925f012c497492b80962d52491c04b1e35248602589e48197012c065447f809611fa334c04b0cd1244e0258ce8831f012c0c746438096190a34ac04b0d2924460258d70921f012c71e40b1809602c2329c04b0ca5189e02586269213012c7694905809630d2309c04b0c2523e60258ff28c8b012c32248f780963bea47ac04b16650d7e025835e8e63012c39848f380963112477c04b195523860258dc29193012c689472f80961cba461c04b192910c60258430916b012c62546df80961b7a459c04b195d229e02589c69143012c885489d8096261a449c04b12fd01960258064911b012c4a148898096255a441c04b1a0921de0258d7890e7012c6c942dd80960b7225fc04b097d214e0258e4e90a3012ca32409180960242338c04b0ce120e602594909053012c9724801809652a2071c04b01c51ff602592aa8fcb012c99747dd809648d23e3c04b23891f1602589048f1f012c8a24783809644f23b8c04b226d1db6025877083f7012c0fd40e981d212cc9f442b980960ae44a14769861e3d0a3abc311086519760369463151104b609692248c6b12b432e42d5921a49720e9c04b0c6904ee0258de70e3e3f7a07cc37505aa29fa045c1d301f229fc045813b06ea0b565f585211d422f8a09dc78f01f1022e5d5808b17d62fb43ab8bbd01f20e241bc8bc90276009c3c48aae82771d5c07c808b06f22fb43b6813a811703e400481d305aa0dd4045827f0f291d5e07c81d305aa0dbc1258fe1011503e600481d305aa36ec07c8a7f177a05546dd800903a60b543c1876917d21d5c01380d7267a1e5492e81fd17a20d3c7dc8831103652ac3e1c04b18811ed603b8d8c8f5304f421947a184022ac20c2c69f03091d5e1d491e30eae1e3e0e9808b04fe3f823abc3a90ed21e0c3ab802717a20edc5d547839b764d2453f876f8a3e2f8a3b4c3ff01151d8e2f889ac878f127c2498a2c83a7074c16bc6d10bf5074e16b804b17d60b5403b8fa90f0e520410781d30db60ff446880090ee10b5616a8fdd0ec6009c6b783c7124a2fb45f58bab23c60f0c5e48389177a0dbc1ff47639ade3f7499e87630ed22fb43b6ca7f17d62eac1b4945917cd1da610792928ec73f7453f8d6f17c64cf4708413b8322020c09c89090ec504e60c88139158204ec54d4139826e04e462647638d5210ca32ec373166d179602591fa8a73012c2e286dd0dae17bc68289371a4114ce02585c70f461ccc892865f0c1245149e544d1a18e10e474042339ec2493c7b08eb10466353470a423389a23c641198f690a66507c79845338a6610ec7b345339ec21fa43d687e1107608cc7b484d11e3200d421c8f630fc64e447b244d18c4a3d82200c27b245d0f9603b810e846708cc70a940b1ec10f8e2b490e88467012c7988f610012173c426800f004610e47b18fc125864da4316823313450f7e0c88359026e31a42004397806a170411c437d8e7252c211ac1f7004d07e63709306811b09ec8d7404b87be0f94046846d009507b62f289e309a1023603b808d03f207b42e484468097012c6c5839706fa1b4411a437d8a7234cc6a8804b1b160df46ce93991b120c0c3708bb686fb354429c8d330636170c0258d8b07c60f7c26c8533052a1fa43f3823b0f7e223c6cc8d6b1b1204649b7914f0da233d4144837c8a7335440258d8b2786362429c8d11011a08d436886e11b3a0c1432e893d098e50fa11ac04b2702362a025d3b100960d146ba404b87c60f7c555804b27620d140468235046e07b4145876325b1012e9d8808d0b9207b402584190ec713a4a2f462f9a9a0a2a1cbc28526d506163bf85f10db60d4c2f78397030a0234723862e830b0dd43bf85f11a9a1b6c1a982a10bde493c1cb92c31c8e18bc9e481851b1e33643d3475b89c63a0a394c37508d91c3614292be8e0f046c383470182da39621b2c53521d20d92163c02d058d1b9e5bf8b768d8f16ec4668d050e811aee2df823b11490e0e61584dd0832004400983828d6b170443387eb045d1a96263805c8cff0c3c1389374898b336c8f944afa58e12ba11dc7e7111e1fa401b831b0cb608ec20341f383e6131233bd3c313911546024912e828714e40a140c5840a03120b9c55102e512de00984b68c6f14e448745418f0218da04fc09f0a8116763b48f4484b7096c2d4821f0b3a2a3c12a40cb8ed6032a334c5c71395061630381848c1f183c8c74655808231b2262c1e70989194e104892a85a7450c16942bda74a0af2091c5390245190e2e3893e84671dfc36182328c830dcc671463f8d3e51f231ec2110ace517a31bc6f314a111ae0648179087e068c3e4885310de11ac3a888b28c230124272924c8bcb07f40ff820113a5162e02683768977025463844b9840a0edc3e3858a886710cc7bc4469897212ea219c5c9109a003c3088e211a9611a47c186370bc210cc9e586c30f0a37a2234c5c9109a004400786251e42493c75c84111a9618f47bd85e108664fac2fb85f308d2097c3618785282618c43f08d711076179231ec6110872388231bc4391ef518d68e283568c2335347bc40398072511a2f2c80f1efd173617b806683a3171492c85f3184e197a0cec1d10339167e8038b1d0be5163e686870d1fc5161e95d879b120915e673a8439215d14e63b181ed0b12070c628453384be015c470452d80ee) (ReplayFast.packedGroup 6 0x32dc30f8cb285af15ac2b384a10469027e2bf857d192e322c23785fd0e9500ce3008dc1024e110c07786ed0afa00cc6e5870908ca35ec43e889521e235fc043d39f0a82327c2598ca6806718046e083bf1afe021c22186030a6a43a425480530dda16fc2c085830ce222748ce8d3d0066027c2378dbd0b6e28f46d184031ae5027e04f86450a0e07ea029c6011b82049c22186ed1aae09042328dcb05ae371c1df85351afe014c3f087f718420e042708da3183e35a417491ff08de160423f44e18dda355c22181270c02370412082d71b8e11946e580530fce223c29a857f0af61a4c30f8cd1197e16048c184a11686029c5264053914a45a469e830509c2014c6d142d788ca372c01a857b030e12bc433885f0d6a34f43f58869060a0c5ca098da31b62097c09281c505ae15f4292807112d233e2300c1270dda110c22e82410afe203c4258793030e20ec448884f0fd61ebc22e86010b7e1d640ec81e30e9a184442280ab2826033431148458c4a357c383c4dd23e9184622e857f101e212c43e8d7b0f26061c6f786110c4a3582308c57f101e213c3f587af08ba00d44528d6d1a8e17fe0c88610824f1bb426385ff024e53c4a1f8dca824f131c22186ed0e0e21149bc812710d637048b185af186649aa435c4c70afe180422e880f107622444358d572442475c6d8486b901e213c3f585bf2985211626384d923ea34f2383d37f130508562bf857d042918a622e8dc08bff13543764089811215fc2bd845b297221aa221c0ef1b9e17fc0778dcf0c52110c21c8dd88c5303bc37684d909aa35249bc8df4888703bc6e787e31bc6110c2ffcd010b9203bc9b88dce888702240778dcf0dda15fc2bd85c90c52110c425879310fa061c6f884e50bfe3522314c0ef0b9200b4376857b08b6189420884151bea358c6a484dd02da0c6c3838df08bff21aca678df489cb1394a6c45b188ca35ea2b0ce511b2911266ad8d610706357a157cd7f011e3702120c08b1b2903be48185b101de0abc37684490b8a15ec68d8d3d1b96116c26a921f109e212c3f5887d0ac21c0c1208d570b8618a45af825f2561112637682af01de46242248dbd1a3610e467c8e8b22de27044228d56889326242e28e47120616c407782af0dda15fc2bd8d3d127e346c6e380890996061c4308849089217fc31549898e5a18b2481c0ef231237022d8c0ef23120abc2d886ec90d715ec22d94ba8b6315f426c85b11a3e171496193c91c8e18244d18d0f0f8e1b440478d15109605bc43585248b6313646e080890b8a15fc2bd862d2586391c38185ff0c12268c22486d10f8e212c6d5888f06261a3a077c6ed055e462407781350b9e15f4a0293710c4a240c961862d134618243e3877f070a16c46a98313153d240e18d8903052a097c7e049038fce223c93884c7120618b4381868f0da2268a077c0ef29663422077c5cf0afe15ec31284151a8234ac9618fc10112170c2ff825f089203bc4274987811634d24c1c4cb1b8d22162e1823a908b00d4422485b8fd62202422cd7f1b8236c442288848a7b1e141c242af8a7a18b442d925b0b1a0abc7438d3c9303496c05e46ed930e37e43768d2910b6374a376cdd31302379437687e31bb6260c21c8d069303261c6fc857b1ba652cc2e792710c4a10cc2638d651302116c6fb949b1be612ac0cc88611b7221249ec808f1b0d2116422808e930f261c6b286251ba5261e6e98987249e34a24c3c987131210e46ed4989930e1bb43f18de5054a367a4c3cd07130735346e949818116367a4bfc70909aa1a4a4bece7d1cf6118c6ff495f80ee3df439744bf9aba181c49b9124829f22fc0a74479897e24ac23c84a291a706dc22e84cb21cd22b60bd808b1e3912060ff8480895b01949f542bf8a9e3d0209dc35916c9031609d82bf16a62ff43be8a83018a20cc4518f4b17de12b474d42bf82762e6446982bf07ce3b64004925d1506148c15c8bfe857f01dc456895f1cae0afc12785c70be60ae4548896d887240ca15fc2bf0faa40c24afc6e104fe4c1c3ca48ad80ee257c4568f7c92bf0d14467824b0ade0afa456c345115a233a469c13b17320f9c4af88cf068a234a4afc95f12da25ee02e808a92db47d4818495f80ee0132469c24b1b020d52467cbbf069e2a0a3dac8d301150afe06b87950f6a0afa09dcb9917aa2a0c09d8e9a91431dd4467413b8276083c06b933d00ae042c3c383fd11a2464416fc3fd05be51bc405c8a1116904ee10780d7267a015c085878707fa46bc4689191290225b400788b50f2a0afc4058009138237ec1e28975027609144af49759c1e3cec7918c4e92db0b3401d80410215257e62a816d1cc9256e03b804d0bf5255e0ce895380120b0c23649518e86320c39d45a598be1694219894f8606019a2d2c3050b49134e4a6839486cb39848368f371f46419c2e184d28097012c1b2458b8096162a363c04b0d8d0bce02582f2859b012c166442b809610aa252c04b0949161e02585868a07012c28141d1809607424a6c04b1491077602581dc8507012c141432580960c92086c04b02190a4e025829286cf012c1b340a38096028a14ec04b05390136025804c8aeb012c2ba4939809624e203ec04b00f9252e0258e44928f012c59e494380962d324a0c04b1f0d026e025809a8173012c05c465580961952324c04b0c91)) (q (ReplayFast.packedGroup 6 0x43d587ad10fa1fa42b1941f098e1f546ad4051800e44840288d35055a014c6a34051800e15fc1568051098e138c0448def09562184424880f011e37d44bc8d8480eb001c01a85d3224200cc15686250822266c263807500f2022422d898680f315ec6a08db31ab606646ef40758af635846a38db7033237ba01ac0070b8e00d46e588cb006601d4120846500f2373a03ac033006a36546e58dc100a7116c045403d8eba03a201ac007006a14cc6e74035806615fc01a80a319f2014c6e080ab101e355c423879100ee00f2029c8cb1972128c2c0805700ea014c2188dbc8157370431480aa8147232c0518dc1084e32e42c18581087217944498dbc807b09e46b98215007a36f2051c57f005a1582029c43900ee33e201ac8cb0066001c2bf8035098e13b426f8d3d1b8e12ac42f88610f2221244078dc108de36f421c821500a500d60198007021a15a40518dc10c5202ac6ab80350cb219b433784b11b4500d60038035184636c2055c57f101e20ec448884f0fd61ebc3ac81d903c61d342e09413015603348b340a38ad2232c2c0800708e214ec05140358afe3704407884f0fd618a400385d51aae00d42e0822f01de0ef41e0410d8af6017464c851f1589041e2b58183041a072a077d21f228e35b206ec4650115021e8908dbc80f3182c6b387a30e361cd439380230bca1fe429f818b08e2229a029cd7307e233e2019c007006634248908d1a8067346c02984c7000e15fc2be84e909c6174c6928d230956217c4308869109200cc68f86631a4e4dc4673816d0a4a1b442818d168067001c2e987f50fc64dc401940539a3601462cc8006807318243c7403399ce10e468e4007807247d4003805101de349c01c80330dda131c0298d2309ba34940838d1f0fc6347421c8d4d19cd014e003805100a63424376857b00f212bc68540798c4a00e2029d3850071014692780398dda014ca66807900a6001c07786ed0af6346c6e78dcb0e1200e443c80508073001c68d86ed01de373c0298dcb0e1201e42bd803900a352fc2b240398dda03bc6e780531b96041c6e080071a3600e403c888110fe1fac45780510dd613e40e080dc80a31bb43c6803301de373c0298dcb020e370438480390afe15ec69e80511b7a11bc27d8cb10a8232da028c57f0afa014421485d90b2e4504346831b06261b446ab870d1b5500e603c8053000e03bc3768d1b1b9e372c67c8087020e00e46e0410788b21102043c053010d01e603c80530066001c07786ed0afa346c6e78dcb1a7a041c07f870900821dc40a6878322ee0434a16829d181103768ec8d56810f53343764079826a014c019857f171e13ec03c82110942517c2918cb480f315fc2508aca80a700cc376805300f234f426c8087020a33e40b6857f0af6128456685671595021e04380bd00a5027e04b8095055d01e603c901900a501e602980791a7a050c01940798dda260c6e3818710ba22ac43387c101de373c2df80530066046c8ad8db1013e101c8a786d319f236ac144810500f2152a04fc0530dda0c6c1898d571b564d8c14191ae810f1bb40778dcf00a6071c6d8870b038634f426c857324b63002032c46f0d42109c2c1806480a7001c68d40339196001c92787f4800f00cc37680ef0f3e001c445805310321894465405380a61e6426a85b1110221f443f87eb112a22bc46d90f112fe0ebc40e899110ad001e01986ed01de1e7c46580530f320e0c26e879d000e1f5440c40078afe203c42787eb0f5e11740298799006a22946b685ff000d014e46580531116021c27580070d76189440c40879196014c44584cb030e219c3f587d51032229446d8007286e0eba029c46501b900ce0298033024e110c37686250e0e25240438d2b1a8e1c242d8888110fa21fc3f58895115e236c8788693046634c44c88d36810f1bb422181270c0200cc31280530e0e252404f80870fc6375c6a6843919fd021e093844301de1bb42be870908ca16c4440887d0fd6225445290f1010e353a04fcd5b1bc235042d8885b1149014e0198601024e110c37680531bbe061c43388610fd621ec2d88de126f218946a088a51ab5014e0198601024e110c3768053013e47d43f183bf264a1d7c31843bf81de150409384430dda15fc2be8bf10c4a15f425082d7077e28bc525861f148d0efe3ac81d903c61d342be83bf194e325c65187090ace03346f78d610c0a504a1dfc0a71682187c59f42d78ad6083460d9118813f15ec2be8c03273e1f8c2bf857b013e2b342bd87e305ae189405284a1077e4de428581ef15a22b144ec852f014e29821dfc7590af607640f1874d1bde35840c38add13b2219c06694d285af1194562409f85ae360c04f90f1112e16c216bc6250cb6061c43387eb0a1614240f4875f0d9616249bc82d71a5634fc01a88632826085469c825f1f1a34ba16bc18710ce1fac4528d5908723534678409f8a2237bc6ea9379042a35142848d7702da05bc3658cfd113236b2029c625108620fc3f5879310fa061c2d884491bde22949bc8d4480671bb422181270066371c0c3886110f616c46e586011b8203bc0298541013d014e09380330c0237042bf857b0afa014c6658cb108de2b442fe8cd280a7110c09386ed0066371c0c386011b8212a4029886110f616c46e5858309ee15cc48791fc813f15fc2b3809f05ae) (q (ReplayFast.packedGroup 6 0x82c75742a39a9a3d4a12bc6251ea503767a980dd0b9e095c70982a3109a003c21c8f5526d207444c4838485473d4c15680dc823f0e6415140dd9e5e0af47578f5b01ba3d747a9808b08b6047c7ab40dd9e5e0af475780dd1eb501e603c869b110d0af69278f5284af502c7a9420b854a10e47ab8f550fc6022c2318f5882ab020c219407f841617ec03f805706ae0dc45a48b4704ae2d2c1718a6702aa0d143c380090426478c2c483a90a9e0af45ab92fd104a208440d88c5064e1d24358873116ba313c9af42bd8ad6263c1e84257841617ec03f805706ae2d1c533878704ae0024557802703fa04dc10991e30b120ea41e28b5d0eea0af45ab91810ace1b645a980830d1610ca15ecb5d0a9e05e43748c4f0e2d095e12b8b5884b7029c0454257841601fc2fd420ba6f6015c1ab841f16f20024704820b0dc61b6c12b839d1186468212bd37b00ae0844925420ba6f6015c1ab820b0bc6465c252418f884a022a0a5c18f04be015c0a58e2f2246097c02b91e304ae052c37083f300fe1e1c2c4916f04b6262c9c2924f23ea066e26e819b0872002a12dc18f04be015c0a58e2e84ab4f7c47a418f84be1e1c8f1825707e60af412a807f0b1245bc0c788d704b5063e2c4925b180e1c944c7818f1169096e150905484af097c0e6425584be015c1ab825f2472478c03f878707e6095c1e182bd059207c412a825a8593097c8f183f306cd0af674e838f1015095e8f183f304be48e403f8787057a095c12dc6e10489095e12f91e307e61e1c03f8257035e0d9a12bc2bd2472087c1e8899f04ae09144b9949684af1b6404f86970d3a243212ac9730ff622d41ca825a828f0c5c71b403d8dae184c01e407f84261e1c1fe9199028e01fc12f80570012074c16492031c12134a0a3c07f04be015c366410996f6022a03fc3ff29321e1c8df91e306e2097c084800900ae09543e386db0dc23a74251879500fe147c038851904ae064c08082df05962ff40a38c0485bf2e645cd8147a30612dc0a34257a85e2ed212ad1bf04be128c3c391e307e60dc400480571d2603fc12b876d11a2095445981b301a9095e3b282570bd6003c16f42d7840e080c53e42af868e29e214fc5b506a50a761c081910e060ed41e68e588507415441e904c84f33a2c1ab427193824972134c4cf10290906136830f26b908be026828a8447084411180c5121e3eba111c4c7120a45720dac2110ec201dc2c481b525d6506c11182ad009906d63b082110b12002425085dd00ee3c7445b80091e3a058c44981b501a9088ea2f82ad1ab9085e2fc860f1f2508562fe866d0e31078e26b8f3283b31d9436189388397072c70384371c09072e21d84391e05066e7d0905f20ba066c79a40c9819214020cdc6bb20b506664758e6a8317385c21c8f6c830f0c3c3ab4183983e25620acc26f04d23c42093c137076e08ca091c781185d03be19783370515007e39b87350e5603bc39b871f0e6a048c31f81270e5652b4337869d0446243400f8131231612d421684c2803f1cdc38f8735024618fc92d81270106453400f41278e6e1c7c39a81230c7e45f433793d70cd61a74177801308321fcc00fc01f16cd048e091866f0e6e1cac39a81270d5613cc077d23d01dd049e3518e9a824705743679307013d04364b68e5681df19bc077810d05e103be077810d80261992077c66f0ba6088c0868919094603ba086c66f05de18942e9872b013e250419b9371197503be33782ef24b62604312838d004e174c890810d0cde241c07783c50e6e1cac38f83a9044611b409194ad191a32a414f41239232494c22b8bd113fe2fa45f08497168a41a40cd8f36821b0f144c0872b0e3e0ea43378223046e15dc19b85bb013e184c3198009121a246422b8bd113fe2eac5ca8be917c23a8c24b89b481df174c8aa40e986e60a2a066c2a70cae2432055c6c30f89000600087d6814700043ec409f8e561c7c3b640978f1e248a049c0ad14ed023e3bf8216810f220c9614053848a0cac4db405186e6269a01ec5c7107216ea01acc15000f148c546400180a20004003803526b636f201ac001007a232c01a842319f100d601e8d95007a014c6ab8007006a05b404386e11b5609c418786d10afa4d743f4886d0a4a1a940454087811e001a01ac001000e00d49ad8d3c806b00d400081b9010e001a01ac001014a001c2bd81d9006a025c04980950ff6070c05980a30a8e448404f8dc11afe213c3ff8be724b6281c6078c0b0642230201ac007006a021e89088cb0246000201ac0870002001c0e081c30046195401a408780a2021c00340a3800e19b4273921300a200040488505010d023e2e380898bc217ca03cc0890e6a01e40118916811327ec32f803880f3140c38d878e8073245c2e393cb007216ea03ac5c71c8e3ec4313878f2795014601e88cb00a201dc8ab93cd0001014e000856f000d014601e843919f100f600385d32286000201ac3a5245a020a019c6310ebe00f2000c007006a00042e9841122464dc400a80330dc21b7436b86990c2623541ab4033806a448c00880070ba61044274899b000244842f989a30bc6114c22893511db61d4c4d484a105ae3bf423983cf12ad000600380350ba600cc03a80511b2e00046f1873502b24494304878f1345000600391211a820ab46f0819b0af611946a68cfb01d6) (ReplayFast.packedGroup 6 0x178c12e80b1013a043610482aa8163006c28985e304ba035c26380dd272e3a1a04ec0d70fca493c51d40638a36314a016c09d00c644fc0fa81e903360a0408985f126660484223802d26d25084086402d8242066c89f81af02260a0412f8227005a037404e81671cae2a8c05884390a0a40ca0b3c1f503d20a042f8844726665082090c19b03d2044c999913f035e3574016809d00c607d40f7903102421cbc161825903ea07a40b3812b121e3b1a111d34d0d861afc111411383360a0489f806303ea07a42f182290226042c11fd24f12d6179a114d13f013a178c2f985c920620ffca10422784f609e20d7c5c7227e07d40f481af0dba46641f88227047e111c133810c844f44fc0f481af0dba46642e3809d03ea178c10f90310012099c321883905aa26e20d7c5c72899048612589b8805b44fc0168cd706ad00b60169385050244fc2f3913f047e4302016d3850502018c89f802d02ca02a69b485e6805b018c090816709fa44fc13d9385043e00b40148041013a097c774867d0bc602a4a388c372176196c0d786d10be604742de867d186e3efc11487e110ba1abc9b29078835f24f47df40a9a27e0a042f3402da70a0a04031913f03ea07a401686370bce0984057402da70a0a0489f8e77227e027412f827b270a3ba40d7808503ea07a42f180eb005a3efc0548227087206443f090b5104621740579471098e13f40b2826921762cbc9b28f1f0da241e414b811d05e509a62e182290fce223c348936f0cb2196c83d83350d5d06be140827b04be027489f85e31cae3e6c01890310b924484a1f84e50be640fc27590390da2170c81d822d182e09a2058cf9b20724ddc81f409d813a44fc0f483350bc607d405882ef0ce61684737934d0be502760cd81e9035e171c2f181f5227e09ec140809d047e17cc999810b04ce402c09085510bcd099e004888d12a508fe2e380630bc617cc9b49471229a0b220d7d13f033609ec140809d12de08fc2d281e903ea042c03181ef001206bc12582c304ce0b7211fc23f1dda03ac76f83051d79099e4e785231416096636187c2847f121471541af92de0ffc236409d833609ec89f809d0b4a04840d7409d833609ec89f81f503d207bc2f185c7013a004c0108121146a402c00482c303a70ae42f941bb937a2ad416c8ad2813b171c0cd827b00c644fc0fa81e903de178c10f85f3266606ec80580090cd2067404e880083773f542a8917722f618dc34f85b9179e42b204ec0dd201614c47a3809c835f16948bb82f48337015c0cd419d8b8e0ae434c80cd0585066e89f8356832706bc0dd81fa82a3060445f40338ace00ca055c809010608ca005c00b07fe002c2e493710c4a02ac4b380b702a102ae05587850b921044005884d002a4dc492785ef135a16bc0cd8193033a084491e93dd12be0ab44f4419d8b92213400a800b01561e1420885ef135a16bc0cd8193001e128c0ce83930dca0b2ca5681d924521d1412e419d894617244268015001602ac3c284110bde26b42d7819b082a493c156869f0c861e3c9018d55079611b40ce419b8b92213400a81b51b89064e00586250c5d054600585c926e2104405587852692213400a80112836262c5af8967124e4d349a782ad1336517c11f939503ce07a40f586c909122aac22981510af1038e3bf88ec818728ac2fd40ab80160b7a03ccb1b16222c8c10380248017002c92780790c4a17242f985dd291a30a442680e3015616a42ef86a712b6004c2089371082a066c061808b19863cf446e81930c3e197450440c3a49e172420a8411109a004c055800b0be616a42ee85df291a30a4353895b01c6066c31282450185066e15e8e1b07ea2d8a071c00b0b9201e405585f30b521774a468c290d4e256c312841505a6478c706846d208e044446b405980fe0672005c6e101561724208862526e21054789800b009a0dd4251934925e20f4c70680e302223cc43808a7680171724789800b0dc202ac03c884d0056004c208862526e21054927941b00fe074c4ba80590336067202cc07f0dc21b44263859d04ce0914a11400b8b924dc43708259109a003c87287c727d6178437180ab0022493c02c83952406038c0054259809a262a005c41100161bf412c42679c4e399c2078e5484b3460c1e8400b909a00549b885bb0ce21be4005826706ea0f2a02cc5c9109a003c87287c727d64da42f086e30db61b840558015082218949b88415249e09642dd892f0ffa1be40f48e0925be016417f8bb9174e0ff407189f7004e29dc036829c84b3185490180e3033a044426e850d00164b7c12c40e380fe013439440ab8b92213400a800f01c617848729369015617ca071c5c9109a0054071899b0dc217cc2d3829302b9038e17185c908222134008807901c617cc4ad85410b4e114c2518fd10b3d038e3bf87c701c623b4378845285c701e42e491b10821038e2c692931f9a128a03cc079010f021c07140798b92213448a841100f2004c31682df0726338c3bf925b0bca2cec1778ea1190e4a4c0f38714810f270c3bf86db010d0b7e31285c926e25142165c4a3269a1e1490186c51ed50b269c482b91e3d0af63b6839110a50a8e18885cc8537022c9d99044849302bc14541158fda04549ea824884af2a8430f8aa48417170414d40dd81ba3d7412b8f171e5e3d4c1518e13249e))))) (q (q (q (ReplayFast.packedGroup 6 0x47a067d4311511031605f800900fe033c03b925b0f2a093c92e86510336031402640cf817e01fc06b821124b6002492e8795019e09c454b81970a824e7c8f4945302fa3df402682bb0bcd05f605f800924ba01fc13881970a824e7c06780d7152e022c3ca827d097605f20cbc00900fe1e54127864a818b242449b40bf81ae02fc03f8009019e0de403b80bf018a002403f80cf19e61e54127824d0422468411f8f7c82fb353412940c580ee031406bc03707fd031605f80c5014a05f454586b700124974146807f0f2a093411b80d7019e194454b81970ca651720cbca7d151a009c77083db118e20c441a882d10361f4441086bd06520e2c54281db14f6069c2ae85571506106c54340c581ae382a05fc07f267a03144bd8785269218f412180271dc202fa062c07f00121e54127925d0ca203149a4819700ee066e1088795049e093492e80d7054e3df431b82bb0c86088a0cbc07712860132062c2a70a3e03120bec00900fe033c0be8bc3267a2eec0cb80ad14f1065e0048795032e066c92d858d0185066e004807f019e2e94004807f019e2f143ca80d724ba05f45e18197267a2eec1dc819b0cfa4cf4016923112ba1e144e6419ba67a00b4446895d2165065e13f807e82fb002403f80cf0a4629e20bbcbbb05b22f0207ec7771342247a01bd499006d0366245817701b21b9a06ac61f0eea1a1407e88bd0c9a1d3c06a40fd8d0a1d543a886211875035644f8712806f00dc0be837102964cf45a380fd14ce065c01381370dc210ca01bc20f02fa1e1c1fe837102964cf45a380fd16b2299c03f80570cfa091474e944316a2124c01b8197004e035409b84310016062a0cbd3491a0505f68f1878912b623cc0fc88e082cf478c5ed4133846630b418782f91f5504c6337801f0d5900be827802f1a9a3982017c17d02623cdc0999037006e41b482785d300d23a94017866f02ce0a2c2f185bb032e419c27185d30eb626fc8c58695003e07920cbc06902fa04cc0b3828b0bc640dc0988fa31d4a3cdc0b7803720da133408d867f0b8241ac29c93ca82fb413c6a683570267413c6a68e61006e41b437085d3087204ca01bc037209d05ae27e8524806f35340b58fa30b8604c479b831b0cfa39840b68037206e098c67586d314d21f9c1b2802f103e091c8be403782623cdc0b58fa31cc217240b685c30636136401b819f08720a549ba9059047604642f09067205617cc8be8fff01d22d7a01bc27f006e1b4452e403782623cdc0b6816b1f46170c18d803709b20ecc83387ef20560464736936e82d7189474593e282cf1894827413f8c4a4f8a099c08920b104c69c2904e822b172c044402fa09e0d1409885c9022a3fac2f18fa31cc205ac81582f90232097c017831d02664dd426c906d087241641649450826740ac08a8feb043e398409883450bc600bc18e8fa30b82170c835906d0a7218b44b08a96805f3e8c0b5802f05f2046412f866120da04cc11692630b2641ac1738533102641a43df84d7116104ce2e4825f0fce207c1b586d10be504c608a827b1fd5045681582f9068a046412f8237063e04c4730828b005e05ac08a87bb027e131c3ea93e2826340ac18f82f90232097c1438fa3006e1984836904f25b2138c833866723962692051c0a310060aca097c78b17c9048605380268227026c089837d152e043439c8023122a245c43986c302421744966911d2792003c096862524621e9c7c241218136044c1be8a970e661ce40118915122e043492d8aad03da1cb44e69421142e127c2e2829f279222a409688371752065c93041138b8a1cb4315896503a104363968733021a0e142b88b96821b026c92d873907f61cb439992c30c0e220c2b885a3048649c454b808306aa09c4367894722b903c60418ab501b9026e396872101361714428409b8ae249c439c91e724b61ccc2d1853d013602f448a84bd186e08d4a248ecc81371ccc39087390046245448b857124e21dfc43986c30b4652b4108809b23d220a403b85e681873a1c04180dc817f2a2453f901d150102c6186830b0865027606193ca8073027401c85c70036178c28980210026087c2f986d70592474c054409d805a00e42e3801b292e178c12e8013043e17cc20c86dd0dae1a6415c84e30b3606744418613121a07c430c81331aaa4e0a01cc0132246006c1fb8fbf0036144ca4b825f0072037408b90c106361ef40b68e768073006c1fb80390bc600b412e809d0162131c06e928d27f204c409785a5017e07ec0708a1b094642e205fcb9f098e03740df91b5137a2b4c24f90b8816300e400d949707ee037405885f10b924fe409885a50173529c5db40b18bc6006c12e8039013a131c28983f701ba004c016841927f22e7c098812f0b4a02c44fb858301e102c60fd80e100c2179a01cc4c701ba00b401c82e102fa3a1a01cc4c70026104c10f85c70bc6006c12e890d0162131c016854d2062171c2f1821f0be60b2401c86dd007a1e3ca3688e30f6902c600d85c7098e178c12e8013005a087c058890d252e17cc164854d0dba1e3ca368931125502c604e802d00260b840f3817d0171027600d85e304ba0084009802d01ae02740588113021a248405f41138b8e178c00d825d0a2600b410f93dd05c2074c16a410d81ba043413990bc821b035c08687e48163131c660409d8036) (ReplayFast.packedGroup 6 0x28241ac823f07d6122c036883504121edc97740378f02009c09b81fd001a2ff404180cb17820d2406180e5015600dc5ed837907920fac13586c30dea20d460588e70eda21642b4818d09ea122c23886331e8210f45f99257141100de01b80da81cb0ea411f816681972ff43c080270d9e032c1d4823f07622f6c5e691e70dea0dc43b68c1104361a242b4815503064532065c083004e04dc06580d701b7003450480bd029e3aaa065c0ab02ca1b3c0418bfd0f02009c09b800d17b60f241ac86f504d61db46058569031a13d49a880cb14122fa405e814f1fca3ada065c2110fba032a006c00900fe00340728bb502e60dbc5448bdb030a301436781ad047e06e43c0876d01b61bd423683c90b1a02aa0c2ca8901ca146c608417387fe05cc236822701ca51ca0b9c0e51822003403f8b5b1999039e2ac8be881cb01fc0068a8906e61b145fa800925c211b431a8f24801b01fc07281b924b600348f18bdb01ce2a245da823f030a02aa073c00d23c60de4072400d8372496c01380e5178201fc0068bdb17ea0f145448c11176a2f340738037141100361d481b924b6009c3c080e5068a00241f38201176a0f2437a876d001a153c2b8856917fa302c09e81a50f921f2c437882f07da3d343a38c1102e61b0c602400d83720f9c072837900121e043b686df0d821afca3e945f247a17140f5800d08d906e66098bb5017e2a22072ca89035a0ffc5ed8bc1069e030c28c8c050a46304429e869f176a039460941ad9512496c60980bf1769053e0908be8828b52945d5413b8b4a076c18881e4816302c419e410594622faa071cbfd1802187c5f140bba1963b1486840818102153c9a385fa8103041404080bb15ea154c0718af081770414040855f0aaa02ec5c541058102102c576855f170902ee05d80e394aa149c28c8104817702042af8a730a4e146405d4081857e153c70c80810ab6038c4f680a709362dbc5c18a6f00da04ec1b140e38102153c2ad8555028a32a400e84a30bf61bcc071929310ea09540f386c10b8a11a20a2cb8113e2126c05389f1171205147508b72828b29c403683630bf60d141a78ce316d502060408a550a3e2bb2040c5fb0a9e517c0f48ea115d216344ee94cb09161a7c52a891d00da020428c8aef0a7a1b0ca368e3f068a350c0058889119a0f545798f8906c50416577803315e102ee5c58033170d02560b485df0bba027a048c09103863862048d24f24b618b402081050176070c9a3837924b601040829447038206e404a8091043e0e840b2814f157504161218c470382008c0d681b9008202cc461810501fe013438882cd0dc205141bc424383864d1c70c837e805300a41268932847f0edc013423b8e86163c2d68bec828f051c88940cf844e033a00ac60d002908761de821c84171174105418389be060a107c491041d07763ae81dc816302c41b041f383e207ca071c69f01c508de00f8cec845b07f43d042298b961002113c0c50839088e2638322843f06e4215414982921db2065c7610195083e2aa846a84130d6425c41dd8ece07720fcc5c7064905660ac8f2283cb0bec1898f1483b710cc03382f90b4907660908a0a83a73f3c9dc419d833a009a09cc027010604e20cec083033906de005802e827304e406e40c98116002c6a69123270a47d400794cb195246fc98e8d19284e13742748567004e07ac86b8d5d26d2121c0bb812f15622b244ea8ac51586032455f417da4e232a431641438796496c1e4411f8c3e228203cc4c920a5011e9308025106a20b45cc882106ba011c1518a0e808f068403c8b1516264bf458b403b92de0a8c49d8fa680570b1419881fa802b185c08440118076012400a800f00fe002400880470286033ca10802b0be217bc05f8f990d3e0404466877f023e1f1c1c28349015100ae008802b0287011c00880c51372031420e80bf0b1a2f7a080c6c50be21f12023c047002251240808cc70a42033a080c0470022020c92d80cf2842050c7cc4047808e01fc01d804d0106496c37086a8808f01fc01d804705160044024800f036e11b4125817d02023eb420682c90a7905f603f803b008e00440078015051606dc23685e30012004c0e980e1240604042f8878504ce05f429e898503b2244c225842e83a7004425181b7818a107428f88fa82030044015ccc70a46033a008c3ff00fe0dbc1ba81010012011c01d8049008200ac00881d304261e248f18677075238648b794371f6a071494984c70ace009c0458339036e36fc3bd840f060a323c3b98a77176627dc46b81fd19dd074e03f83750202330c10991e31c322bac0248041002245bca1b8fb52526159c79e808b0d0a06dc4d18452837f3ddc26c9100835f17bc33441a792a20f4a0cec1390465066e0458e56832f117c045417d8c861b920bbc3c71922125451941559d0e055205fc1430e063a6c29180bf07fe478c3c491bf1c320d1401b83a92306122c2a78a0b004e1f3404540bf9822331c5ee80bf2895050e072934912f503960138137077a01fc3818bf50f0a0f4c11987fb010603940bb92330c7a48f4121862d0286113c04584eb1c5905de1de89fd06b2231c41a87d1043a281c3188519140903963fd89730e060f4c01380e500da49e4980825b1c01047e0bb89f881b7031403f800906f214c41258bf70d9e036c160876d0c2a)) (q (ReplayFast.packedGroup 6 0xfe70588410bf1008603b804d011a084406b84a1007e00840da87c706ee50a48ff8103073612b2010c211007e517c04680d700ee016c0da80230f8e1b6c29b890105d2006c09592730686162a00cccb9084e113c87484a903f60064010814880b700fc02d863d09422d7c00581df089a00fc9a48087068a023401280d7094201dc245817b14fe009c11680b30a32328a059c52901160e8c0d8405b842200fca2f8087004a128403b805b17c606d400587c703be32e40bd405b8422009403b805b01a6042a02dc087004a12840118b5f0016114402d881711a64f12046c025042201dc7be403f81ae0dfa012c02500fe009401f867b0422162400584a100ee3c742568f2b27d5010630f81d2807f009403b8356804b128403b924f036a00fc01280c51852514c78e403f82ea084431689c30226517a012c07702ea37b40da807702ea3a9406b84a1091602342f18025001e010405a825d007e1e142f88101295a355449881d701ca0f3c19a813317562ee45908854807f178c01280b5008202340ba80d70942122c325803f126a00dc0138a01175a2ea40bb83db09fd00fe4d188650bc6192c012800f04ba02d40ba924f01ae12841e987810a8202cc0728c85007e1922059c1ef066a1c52012c21101ae00942f880b31192280401640b3804a171c2f885e3249e03fc10880b3146a25547948542804b178c04681b500ee05d475280ff0422035c250848b28a21e1401280b3146a3ca4a2f40258bc602941559321119205244668d551262075c01b802707b6055c0128ba31722047c5ca417580ee0136011804c82130f0c1cf407380e6000c16340fb8b925132050d38500610266018825f23e235340cf825f0569013e2ef85dd11ea197a021c177284100c6017807f006209fc1ff8043006200bc03f82811d2209fc08490b8808700bc021803100fe0a04748827f217205c4017800903d60b0c062803100fe0a04748827f217209ec7e989cf01d63be415b8f71061e29da021c031005e01fc12582811d2209fc85c8171005e01fc0679333015d00c6017807f04be002480080431fa606b415392f105820b140f581f501be0264050808700460a248db8e91009e00c435985db27d6437a050d2f1054e028400e8fd32002097c01790b90516502486f81950fe21fb440887e104823dc4008817501f642244b890ee835b00bc03f8043014246fc23640a180ee08bc011828a80870a1c2e5804301424f2487940439d22172c800802f0012408c16082a9008600bc77c83e512ed028613d861b005e2cc4050410988da05c411340a1814204220ccc0c517bd063e0ea8f84831b0c1c18982fb1e59055e5c98bd117b22f4c0ab8bc68317022c9f8409b9dd2061401b84992172062c04d862c831723c403285e6830b11847f3801503160614251418b9fce2aa43058841002a382a0c2c46f0bcd05de06289b882eb049447f894d0b6505ce30f862d278905a687a84d91ee10596048917a8247002c8df40ef84ae29fa05dc237296233b2057c3ff152d02a62f786dd0046088434a8762812b068432740238dc2171c2f985dd291a268c04a80230152021c0b4873f03f202bc05d92f11c323d04091800b02aa059205dc6e10b8e17cc39f8ca902d102be37089a3012a008c2e385f30bba05a40fc87811e82128c2c240958dc2171c04a85f281531b842e385f324b605a2034c0bb235a11d202dc51f14fd00fe2fd825100b628f407786cf015e3e14054947900d20a8c01f808306b62964570835503160b3c719405d80ba2f8a0b3c08315a603720b2c46d2081055638786f51c1902262e480888253084c8cc40f583c6414a034d4791e3a179c0cc82f7143d011e4068248802b01dc0948f97002a00242ee83ff008e353403b806907e2085c0b386470946059200ac0471a9a01dc1ff83f122ae4f1c07a84a302e60b0400a815482e7128c034846d1f26059a07ac07707fe0fc4978846d22ae011c6a6806902ce16b42fc81731f26160c2c08473091603d20b9c9a31f163a6a07ac07722ae35342d685f905221db42f2854f206218741ff801d00d252b4361803d00ba0d7c6be93490c7605d409082d701ea009c09a87b282ab30a416092f102aa00ba0b3c03717a22e543dc89fe808f3f04144862d0f02011c0898584808f3f0403b801d0512059c4e1862d0b8a3ec447c8d3b00ea14f414093c9058204043c0925b07fe23a448a91890c560a1c6a6848b094612240f881eb09ea517c94984790a9e45bc04d92a512160bb40f68bb50e1e209c0238ba882cf17142ee84bf200d05960bb802e82ab24a40bb4015802a063a0a7c5e11e39050639186f70df62352073c5670d9a113a072c2ab11dd036e0c98972819717849e540ab8bbe4f2a01fc75f239d00de5448f25151202ac01b8789230600fa055c03701564d24a3940ab97b600dc92d8c1317fa4fcc01b925b18261ddc102800d07de20bc44d80ab0a4230443c2933518164e8448f40ab806e496c0738c12806f009c0fe8037182602ac5ed8aa7007e032c006929d106a20ac1728557028249a422e8be8815700dc6098027176a0ffc055837118221a141b48c0b28b21aa40aa40ab87fe036c0558c1081b72ed401b8c13004e14841b48bfd019700cc60540ab86ea02aa01bc037176902ae0a58b58806f009c0fe800d006e3a842c68bdb1952) (q (ReplayFast.packedGroup 6 0x1a203bc02307fd01a607a851f08390006000871d01ce067c3c740018e3a1e3c00087330e6e1a5c34e869f24b605ec2b4819d082201a2000c08d0a3e29dc34b869d000203340bd86330ed6023492d809303da02c41db813d076215a406585150276028c0978077025603fc09883dd02f210fc06881830a1a054c087848f0f2d028e046813d076e1a7434b800102f61dac39b80a302b6060c0968c74827700043b587370d2e496c9d9813b18dd056e046813d076e1a7434b800102f61dac39b820f0146320409dc183025b14342628fc681972acc0808a7f041e2ada058d25b004d024e39b91e280031cdc38e86df00021dfc1fc40018d3e1c743bf876d0d8652b400086df011a496c06189b101262a62000d25b047e0002051c3b118ce083c63140018d3a1c743bf876d035a1b0ca568737011a1a5c34f925b0e1e04b4146861705321bfc0da802717260f5c09d81ed17762f5c5ec80c702b605e400080a310e2129a02fc05f1631023634f805c80bf0eac1db8b2880b7077c03f404f9872403a023c037093e05ca009ca63093e06e2006c04f00b6013c03a8013010e4d3429e86c1277a0054023800d011a2cb2006c08700ea14f4027934d0d824ef40238015051617140d6860b0d7e2cec36287851aba0e4c0d98deb13723dac02f8489001a039c017404f810e0ffc03a8087009e28f405885c5269a14f435f86c11676241c4dc86251d164b2c0078f84809f17149e5804f23c64f2411480b11d16171408e80cb120e26e43128f1c8163171403a8013010e1bac058804f07fe4f2c0a1916f0d0e517c0f381ca81570a8c49640138156004c2e88a41002617442d7862a802702ac00982ef0ce616a45328087269a4f2a009c1bd015604940438013226a06cc8be807500722e848ae80b4837b076c0438cba8367021c1ff40ab810e02ac3628075269902ae04393cb0156268c2f1834103d2324c0e892b482bf07645f5405b802a016a0a0c01123b5006e17582ed00364efa048d25b017900ae048807f028202440da8141038e02f40af87610ebe02440d981bd06f200ac125814303ea45cc0fd41c78f0a057e05e81c724590506a4780bc8123005405e8091249e071c0119355037a021c27d91a902be2f8c141846f1e3900360068a1a803b007400681408053007401441af803a06ba104c00d0665076600681d883fb00347cc4045801a01120a2c00d028906ee00681ba83f7003447441f9801a254a047c01d011d07de006823483e300341ef41ed801a07b20f7c01d0d8d079600e858682bf00340af41e3801a07da0efc00d0a61076e006861c83af00344e841d3801a398a0e5c01d074d070e00683ba837300344de41b5801a11b20d8c01d11a906b600e8926833f007448d4199801a331a0cac00d292905f6006944882f7007448c4177801a4d8a05ec00d017905d600689d682e7003450e416d801a27ba0b5c00d13b9057600689ea82b300345014157801a28320a8c00d13ed052600689ce827700344fe4133801a282a098c00d144104be0068a1082570034511411f801a276a08dc00d13d904660068a44822f00345214113801a28fa087c00d145104360068a06821700344f94103801a294a080c00d13a503fe0068a2481cf003425140d9801a27fa04cc00d13e101de0068a26803b003400e404d9c1a05543a0400d809a00340118d1912b50136026809901b217b403b8211001a2caa06cc00d24661d7c03b901b0a1e0034108942702b902660738211013214b406c40e780ee02da072c0e500163a02072ce811d0a039404e8e8881cb3a149278e0108c6022c72c40d784ca392418d815881a715c44a840c5810e2582026c00d00ee043c2eb804c816b233c5418c5b0692310a04cc00d018901360268077001a4f8a02acef901423ad402a816d1a9a381a02acef900aa1b446a68089039501560698f0901423ad402a8f0b013202d476082950fd21efc52d84d91162046477287e7111e21b44428f051df21a3c3848f0709ba05ac26040d381423ad402a8f0b013202d47608295110a3c143f487bf14b6136445881191dca19e408b87e7103e021c77586d306d60c7417740b58c4a3be202acef90c4a3be40508eb51d82008c775830f00aa4dfc06b40559df2174c04c811b023202d40698f051dca12cc09880551c0e3bc40b680231dd600bc1f4824115061f9c28e836c80ab015477c40d781321ef40b780231dd5034e08d81191e0a3b942718c1e818b013401740b5822e046c4a28f0481470f7405140b3a33226aa04ec48b02f902369c2808700ea04ea030c2ef11be3902026c0c5001a01fc004803701ae107403b804d00c2536c5ce8493014204ba030c077001a17841088b2a80b7021c04e403f8b5a2f8a01ed3f117c500960a88e0c8043026c04540198d860852006c00d1346002c01080250422128403b8e0b27ba210425680b4801b002c010802500ee00347e0807f16be40c401f80b2801b002c01284a100ee17bc006808b1c16018478e400d804200642f7800b004a128403b8e0b1d4a0184006817a8033016c316400d80ee002c25080251c16018478e800d01a60844a2f8785036a023406b801901ce00f429a898f11f605cc0cc40b5915a016c64940b38042035c56380c90f0a12841a685e9004a084403b81b5295a17eca2f894b197222b202dc10d1e81) (ReplayFast.packedGroup 6 0x1e0433e83a900b600f4245925b025207b407881bb02ce0fac3be8831106622e4451807d28ae1d5436a407d8fbe2eda00bc781002e04a40008a96802f1e047c0801680b31e0492d83ff12a1005e0e6807d067e007c02d8541183e023c044805b24b602f400b80588113016c8fa407d8d8a1b3c02d8ace80f33f6c02dc07900b6000475081990a46033a03cc05b000215c492d85fb017a01e41ff80c5008e03e203cc0bd140201f46dd40558e76286416d404986aa00dc0f6807918f22ce424e82d9012900f601e8ca923e900f6654925b002a0034024803d017a020c02a8a37037e05a426c84631d6500f60248ca924b6020c01e4049809252da02ac0370932020c02a81b923ea3dc202ac037093201540538a5f00da47d47484079822e05d428d811280cf496c3c080b3027100be1ff89aa8043496c011805b0105005e1258017176e148c0eb401784fe005c12583ff0369005e08e827f002e0d2c017401784f6178c325828101f6005c9c48b2c802f0a0407d827f002e0082017c2ef0d5e00e200bc24b04fe02ba009d25b0026019c03c802f0112040c6708c8900da127c00b83630a3e029466a8cad0ae601f200bcce1020601b41a2834f0bf6318400b8cc91f221ee4618401799c2040c24f806d040614648cd8cdd0f622d6c0ea91a7002e30c2044c523005d01f601a85ad010e40c2017c01324b62b8c08f849f005e039c92d8067157a01e47eb801324b62b8c08f849f14fe00d40338abd040e01e457283a30cea18e428e85170c362a5456b8adb240615cc019939f050501e69a4925b00fa01e456b806d023101e692d807880fb022400a807d008a147c9a4806724b631fc1ac8c5680fb004c00a807d04be4d2404380931cb6004c0c880350faa4a347138dfd0b8209d410582391cbe392c9cf943f020d022600a801314fe00d472d407d839a4d24009925b010e024c07180798a3e2a32033c01324b60ffc043809300c24c3400983ff010e024c8f1925b0d52038c46b81050d1240840014047806a16b2009d25b00260ffc3c48a8d00fe0dd460a91830a423002009d25b03f9003e01793e307c2022403393e3005e0f844c582850b92008ca1394cb157207a492a83732246003c9b4866b09ba45f41228047002610ec7074067a7c600d42e4813f01925142029c5c710a10126000848c806b006c00a800b005e118c927843b1bf900960128027077a00d40888007800e020a01ad1e303fa05546124029831200a2012c03500a60ee492d91e3041a4a7c0da8025117e07240e78189002215cc9fd833925aa0b3476b80e1220d00d692d803523c607f201ac111000e01247d3803500cd012618b814725aa01247cf40538222024c03c870b00ce001c01ac125029a012482b400780b6001c03f808b00a6478c1ff837507520d1403d8037006a126406a407b8f1200dc0828c15151604cc3ba82031c32460c2b3802702be10d46064053800e016c021401d815a0aba003c05b001a024c03d93fb006e001c0829349017a0f4c0298027003a29fc30f812102ad001e02d80070a4629fa003c00d012600dc30f800680f7016c8f1821307fe1e24015809d17da055c091800d0bf216b42b9856702423e4c25490e900fa526403d409d80b6003404983ff00c204143c480370c3e1a140018135230638640138567032a1f4c5f3406186e20dd40a58c4e80b7496c3c08571001a38644a840539dba3b3c18c8301062e3aac76584171d75013e001804f00b60914029818c80b7316402780530b2a016c2e5800d27e24f8c5518f1d0bc204542fb83931aba01841c38a8280c306c4030861908de17a2029c5cb050a053c2fb404f9d163e5c4db401b801a024a001d0570c4a35344db80870126002c0178003249e3b72001c9b7010e3e9c70f8111048a399c21980ed08c6000c12f80d700a6006c1c0838d009d000ea09847b08ce1fa400181370f4a3cfa021c1fd019e02fc0214067844a051c22282fd00cd024e00a8e6520aa10ec0db403d811600f2046c15d00e2040201fcb8f007d01e67d28f9d0e163e9a03bc43b01c901a618d80dc808b011473d800b1ced01160cd8e77013a39f4245845512fa011473c405b871a030465e8b6104623fec0a1405998ca00fa00ec35907ce064400e8059018500763c28359032208fc10083e7001a01a41e98079024e016c33e84ef003a1b5c03b405b83220f9c006806907a6049c1ac878500f2016c3728d5d0dd61b144e6401da8be079c27385490046007203bc1910ff6108463b89110f6a2f9c5f6807701f901e609b8191047e153c2b3807902f206941a887cb02ae20bc46c803680f3303c08681ab17cd016e0c88785010e016403483d3024e517c0f5805b29961fec21083d3010e002c11d40778aae15545f6405b83221fec1e9807f001206d40a081f900b60b1433b803703fa151413b85ab05b2155c08640698f0a000406940598f0a06440438083024e0f4c000854112a2153c02c808b0d4a05f202cc191047e0d140f881e30d4a09ac5f34019803200040068352803300040068219000200344fa86f50726478ca4c925b00fe020c92d91f527e2044458f8c43187a0eb482040018efe1a7c34e808d000201d4034879b0e8207940d786f30bc201fc00c8a1900f250fc946805880d301dc34b869d0dae027c0668001011a1a7c92d84110106)))) (q (q (ReplayFast.packedGroup 6 0x16bc08e92430dc60142020c015044a03a41b782088043006400f8007004600ca00fc007044a00640108019003e001c112925b240a01140da890b0cde22ec35c89630362060405492a4804301fc02f890a803f00640038225003e10140108049121600447c740218b8e02ea00fc007003206d481883092081001e00f80210fe64bec1c68041000e0714084806106f1010600f802125f60e348be87f3000e071408484f1081205f405a9030800f007c01087f3000d008611280410656008400a8e2f001d001e003801880830734010c01f002a0894010925b00823fec7c8824b05160cb40c9852b01be058c1604041802a007c01081c10562071492d819104be006400682250082008c1b791bb04561f9c447805b036a14ac7e4804720a6415c026900d072e3b42020c02107fe007c0e29347036a28048184021803e01041b7802107a50106020801f0fb6004481883ff1401010600f80830c820ffc1e9401f8082008c00f405f802a0894007837b0097171c2fb4045802a011420e8f33061e40c200fc3ff0082007c1e9866f1176258c36e918280830104015804b003101168e3804502de385a029c01500a5010611280410032017c62c807f00c60dbc8be84f722ba36d4036815880c7006462c807f04fe07ec1c6814280bf005470b831b1d29014e137826d0089012e112818700d236a2020c0150082022c02f809a808308940254005800a022a01fc31b129d00d605f801a8067089418a402f8612014a007c02f14ce00d410285fb00fe003c019934900c600fc020876e807f00d401f8063802600ce007807f14ce00d41028001006e018c930883500ce2bd40198b7c80cf00d4533820500fe003c0318b4f008300dc040849d0081018e0009394806700dc040849d0341003e53385fb001e4d2428f811a801f299c01a80010216070c0b58037040a01fc93088350fa2006410e851f0132046c019851902d9002e005800f000246fc021400f9a9a003a030ce19010e1e149a381a6801f002c007405f830e006202ec06f00e2052202dc1b5012501660ab8a8d00d62d7201ac03500b201bc046403580b601fc01a8bd080b7015c03f8e5a80b3016453585190a3e2dc40198b6e80b32dcc02c8b6f0a3e29aa02cc15d006e2db453582030bf600049a48b7515d2074c3ba861f272610d202ac80514f9014e1878232809b1a14340868c809726dc00c4049926a006200dca7f006e012400d8a7d002e2a2a00dc04d02920b6400d40498002013402580490292009c11e8a8c809b187c0008a8c809729f470c804b00021de40a480490242159c8f18027151a2a1c1d481ff0869012e0008a8d1506000431686d10292012409080bd0ab21a0c7868f0f1c9a478a024c0010c5a2a3430f809300022a340a482d1019e01fc8f1892514ea3fec1e18a8b00323d4453c403f8772006201ec1910032000400b803d0d52020c01f806d15062a743d4403f832200f4041801700021aa400c807d086601b451c8a82807b386401f803d005d00fe2b3854f002e00fc02485fa807f00641a2803f006e1dcc34280a7077a1204a4981a9026e2a1a024c019007a0ef400b800100f500f600b8001007a01b4572403d8ace000401e806d15bd00f600c803d007f01b453f403d83fe029c01f813700022b8c24580e7007a2a5416880c724fe265a01fc1790a9e00040d187cf1146039c0368ae3132e2a5401ec27f25e100be00b85fa803300645d48017017100661f3800d0032000470683d311ae051405e8ef28033529c5db8151006e0b64000800d269200640a8803705b2000400680930a3e03ba00ccc550125005e109878923320dd4043807f000201840494001807a005c2c1817f002e1e0400c80010e3a014a00cc04d007e012406e8019002e00f4005800d00b61e048ae86e50096024447e802e809b012400c803f002e00f4005800d0ad2160c02d878124b61d943b5809722ba24ac47b88770a7a12a415588fd00cd012600c803f007a005c005800d0ad2160c02d878100464574024876b01ee1b6c49588f70056317436784a911fa03e41bc4049802e15a402d803d00160064011915d007e00342c18781009201540c5404980161cf471a86ef03ba07cc11184770959006601f803d002e002c006805b0f02496c5f1804d0032012402a91e28093008c60c84330eca1dac07b8575005652640fb8baf100e3aa200cc03d002e003401f805b17c6013400c800b0a9e496c1bc805907520154367804880b3013401e8017001a00fc02d8be300320dfc13f83790046496c61f823303c22a0c635805f00c5006600580190db60156015873107c623f2026c03f00b603740268355016a0004472404d802e005402d925b23ce2a0c0bb81f7183900fe02d925b1d0d005e00680170032016c3c0925b0e861c143a092bb256e1cfc37781ef0ba6478c026803f1d4e0a6a01fc0bd18ed005e0068059002e496c02d808300560154011807f007d015600b82a100a9016600b827f00ab1e0492d8055000238640d34055802e38641bc805b0f02496c4a8801f1f29005e01e800b00f2016c3c08017000214f402a805c802f01e4044805b0f02023c00b80551c320d5200bc7810112005c0ea8058811f022400b801f0f0204a419d8a968113016c01e925b027202f4005818480b304a454b401780b2000403c801701ba) (ReplayFast.packedGroup 4 0x2412f8019000a089400a828b0016004403a8dcd0016009417b80150562001c00f8e6b211e3b8c3bd941300421fa2012c5c70016001c00a802d289a179c2c882c880431eb43d290791dc605c40758072803f001c81482f720610026002800b00320024003876920f1004600f8018800b00640038225000a002c0118482800b00ac043800b004600640028007051d001600c800b0046001c00a8f010032021c005800500460084008808b000e00943bd82a508c60c1421c80a121da019487140118046002c00c8011000e136c23280248023002c12f8019010e00140118021032e1ed4008822523760054158822b0fd21eb40038025058e10e474b85e10d4211bc23e80db010a2c92012c0070ad900860038e8c800b00ac00c8021010e001c1128023007e23742198305000a3ab2010c007044a008c122401f800e0894055400985ee0c0c06e4007801600240118007003e01fc0128018803f002400c801f000e09fc0108125004a00441ec402180660062004c01506ae08940038019003e0054145824b00121fcc532802f00710026024890b1f7a049400880090051007e010807f0032007c0038023004b410418b90568043007c0108023024a00640438007044a00c40b280248063001c010801500ee1344820801f04fe049401880410d5e)) (q (ReplayFast.packedGroup 3 0x2e00b8004800f187c06c40038d0a000c8d98023000d000e38186850bea000a004c07f29320042002c019000a00248d9807f259e47c40274009800a01fc0044005800a00040214005803a002ca4c8004803b002c81880190016280400e86c502c2007c745827b031d007e0058004803b007402a40098012015c0084015807a46fa002c0051f3d00460028e26800f3e9c002c005001e006400f8005000e00541128053016e004401d401f800a003c00c801f000e0054137802300163c0200fc007044a0064011800b1d3100462f1804a80130174007400580320014005800900220bf47e14011800e41fc18490788013) (q (ReplayFast.packedGroup 2 0x3c004806b00b2000c54540058032001401a8010800b005c0028001003e007400c8013151a009c70c91bf002a2fb42a7848b01e5004600b800d006e002c008800501260dbc00c861f1c322fac5de801b071214845e48be30786159c013836917cd007e1a28016803b0ea4008401787fe0012008d1e30009) (ReplayFast.packedGroup 1 0x200640018157029202fc000800d006e000c0ab80070125000e000800b002e0064002807f00ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31433 : (runProg 6 (evenMask 217) (s31433,get4 s31433 0) p31433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h44 h76 h86 h88 h90 h100 h102 h108 h112 h116 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31433 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R Z7355 u34 34),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R (R Z4791 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1659,(R (R Z5402 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2706 49),Z6720,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3749,Z7584,(R (R Z192 u76 76) u100 100)⟩,⟨(R u116 Z1006 116),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z2024 u111 111),Z5738,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2972,(R Z6829 u34 34),Z2972,Z2972⟩⟩,⟨⟨Z386,(R Z4076 u76 76),(R Z7768 u34 34),Z386⟩,⟨Z1295,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1295,Z1295⟩,⟨(R u44 Z2193 44),Z6023,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3175,(R Z7000 u34 34),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),(R Z4420 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1447,Z5293,Z1447,Z1447⟩,⟨(R u112 Z2494 112),Z6323,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7157,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7444 u34 34),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4838,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1772 36),(R Z5430 u90 90),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2775 u22 22),Z6747,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3828,Z7611,(R u65 Z239 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z4976 u76 76) u90 90) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u112 Z2065 112),(R Z5802 u102 102),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3005,Z6867,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4126 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R Z5110 u90 90),Z1355,Z1355⟩,⟨(R u44 Z2258 44),Z6075,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3211,Z7052,Z3211,Z3211⟩⟩,⟨⟨Z692,(R Z4594 u102 102),Z692,Z692⟩,⟨Z1495,(R (R Z5325 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2527 113),(R Z6410 u34 34),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R Z7206 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R (R Z7512 u34 34) u88 88),(R u65 Z66 65)⟩,⟨Z937,Z4884,Z937,Z937⟩,⟨Z1892,(R (R Z5533 u90 90) u102 102),Z1892,Z1892⟩,⟨(R u127 Z2847 127),Z6767,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3866,(R Z7651 u34 34),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R (R Z5022 u76 76) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2133,Z5830,Z2133,Z2133⟩,⟨(R u127 Z3049 127),Z6910,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z484,(R (R Z4262 u22 22) u86 86),Z484,Z484⟩,⟨Z1392,Z5182,Z1392,Z1392⟩,⟨Z2339,Z6139,Z2339,Z2339⟩,⟨Z3227,Z7096,Z3227,Z3227⟩⟩,⟨⟨Z714,Z4688,Z714,Z714⟩,⟨(R Z1525 u22 22),(R (R (R Z5349 u22 22) u86 86) u120 120),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2548 49),(R Z6539 u34 34),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,Z7231,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,(R Z7539 u88 88),(R u65 Z127 65)⟩,⟨Z971,(R Z4916 u76 76),Z971,Z971⟩,⟨Z1939,Z5652,Z1939,Z1939⟩,⟨(R u49 Z2927 49),(R Z6799 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3992,(R Z7739 u34 34),(R u79 Z346 79)⟩,⟨Z1235,(R (R Z5054 u76 76) u120 120),Z1235,Z1235⟩,⟨Z2169,(R Z5872 u120 120),Z2169,Z2169⟩,⟨(R u116 Z3112 116),Z6960,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1410,(R Z5222 u90 90),Z1410,Z1410⟩,⟨(R Z2369 u48 48),Z6219,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3250 127),(R Z7118 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4754 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6615,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3488,Z7289,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,Z7382,(R u1 Z14 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4796 u22 22) u86 86) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5407 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6731,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3769,(R Z7590 u34 34),(R u1 Z201 1)⟩,⟨(R u116 Z1016 116),(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R Z2029 u111 111),Z5752,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2981,Z6837,Z2981,Z2981⟩⟩,⟨⟨Z397,(R (R Z4088 u76 76) u102 102),Z7817,Z397⟩,⟨Z1299,(R (R Z5083 u22 22) u86 86),Z1299,Z1299⟩,⟨(R (R Z2236 u108 108) u111 111),Z6031,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3194,Z7020,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z4464,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1470,(R Z5304 u120 120),Z1470,Z1470⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z6350 u88 88),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7176,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,(R (R Z7491 u34 34) u88 88),(R u65 Z34 65)⟩,⟨(R Z886 u22 22),(R Z4856 u120 120),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1791,(R Z5473 u102 102),Z1791,Z1791⟩,⟨(R (R Z2801 u86 86) u120 120),Z6751,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R Z268 u22 22),Z3832,Z7629,(R Z268 u22 22)⟩,⟨Z1130,(R (R Z4982 u76 76) u102 102),Z1130,Z1130⟩,⟨Z2104,(R (R Z5808 u102 102) u120 120),Z2104,Z2104⟩,⟨(R Z3014 u90 90),Z6884,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,Z5131,Z1366,Z1366⟩,⟨Z2300,Z6099,Z2300,Z2300⟩,⟨Z3215,Z7060,Z3215,Z3215⟩⟩,⟨⟨Z696,(R Z4604 u102 102),Z696,Z696⟩,⟨Z1500,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R Z6454 u34 34),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,Z7215,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R Z7521 u88 88),(R u65 Z70 65)⟩,⟨Z941,Z4892,Z941,Z941⟩,⟨Z1897,(R Z5540 u90 90),Z1897,Z1897⟩,⟨(R Z2855 u120 120),Z6778,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u15 Z309 15),Z3875,(R Z7689 u34 34),(R u15 Z309 15)⟩,⟨Z1188,(R (R Z5028 u76 76) u102 102),Z1188,Z1188⟩,⟨(R u44 Z2137 44),Z5837,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3057 127),Z6925,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4272 u22 22) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1397,(R (R Z5195 u22 22) u86 86),Z1397,Z1397⟩,⟨(R Z2344 u111 111),Z6163,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3233 63),Z7100,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z718,(R Z4724 u120 120),Z718,Z718⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5354 u22 22) u86 86) u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6554 u34 34),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3451,Z7244,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3726,(R Z7548 u88 88),Z141⟩,⟨Z976,(R (R Z4923 u76 76) u90 90),Z976,Z976⟩,⟨Z1977,Z5662,Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z6806,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z359,Z4022,(R Z7744 u34 34),Z359⟩,⟨Z1260,Z5062,Z1260,Z1260⟩,⟨Z2179,Z5957,Z2179,Z2179⟩,⟨(R u63 Z3127 63),(R Z6972 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4312 u22 22) u86 86),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1414,Z5240,Z1414,Z1414⟩,⟨(R u112 Z2377 112),(R Z6238 u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3256 127),Z7126,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4768 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1617,(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),Z1617,Z1617⟩,⟨(R u113 Z2634 113),Z6639,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R (R Z7310 u34 34) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,Z7412,(R u65 Z20 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4802,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5415 u22 22) u86 86) u120 120),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2739 113),Z6735,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R Z7596 u34 34),(R u65 Z221 65)⟩,⟨(R Z1046 u22 22),(R Z4955 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2034,(R (R Z5793 u102 102) u120 120),Z2034,Z2034⟩,⟨Z2989,(R Z6841 u34 34),Z2989,Z2989⟩⟩,⟨⟨(R Z403 u88 88),(R Z4100 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1303,(R Z5088 u90 90),Z1303,Z1303⟩,⟨(R Z2241 u111 111),(R Z6046 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3198,Z7037,Z3198,Z3198⟩⟩,⟨⟨Z671,Z4524,Z671,Z671⟩,⟨Z1480,(R (R Z5315 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u49 Z2510 49),(R Z6359 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,Z7187,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R (R Z7502 u34 34) u88 88),(R u1 Z38 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4871 u102 102),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R Z1814 u100 100),Z5508,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6755,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z273 u22 22),Z3849,Z7641,(R Z273 u22 22)⟩,⟨Z1142,(R (R Z5003 u76 76) u102 102),Z1142,Z1142⟩,⟨Z2109,Z5818,Z2109,Z2109⟩,⟨Z3018,Z6890,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),Z4184,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,Z5147,Z1375,Z1375⟩,⟨Z2318,Z6111,Z2318,Z2318⟩,⟨Z3219,(R Z7084 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z704,Z4644,Z704,Z704⟩,⟨Z1506,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1506,Z1506⟩,⟨(R u113 Z2535 113),(R Z6495 u34 34),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,Z7219,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,(R (R Z7525 u34 34) u88 88),(R u1 Z92 1)⟩,⟨Z951,(R Z4901 u120 120),Z951,Z951⟩,⟨(R Z1920 u102 102),(R (R Z5563 u90 90) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2882 u52 52),Z6791,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R Z7695 u34 34),(R u15 Z320 15)⟩,⟨Z1192,(R Z5037 u76 76),Z1192,Z1192⟩,⟨Z2143,(R Z5844 u120 120),Z2143,Z2143⟩,⟨Z3071,(R (R Z6949 u34 34) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4284 u22 22) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1401,(R (R Z5200 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2355,(R Z6178 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3238 63),Z7107,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z722,(R (R Z4737 u76 76) u90 90),Z722,Z722⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R Z5364 u22 22) u86 86) u102 102),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2574 113),(R Z6566 u34 34),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3456,(R Z7249 u34 34),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3735,(R Z7562 u88 88),(R u36 Z161 36)⟩,⟨Z984,(R Z4932 u76 76),Z984,Z984⟩,⟨Z2006,(R Z5723 u102 102),Z2006,Z2006⟩,⟨(R u113 Z2952 113),Z6816,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z372,(R Z4040 u120 120),(R Z7750 u34 34),Z372⟩,⟨(R Z1286 u90 90),Z5068,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2183 u108 108),Z5963,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3152 127),Z6985,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4340,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1427,Z5262,Z1427,Z1427⟩,⟨(R u112 Z2386 112),(R Z6254 u34 34),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7130 u34 34),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4779,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1631,(R (R Z5391 u22 22) u86 86),Z1631,Z1631⟩,⟨(R u116 Z2688 116),Z6667,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3503,(R Z7322 u34 34),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R Z7424 u34 34),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4815 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1763 u102 102),(R Z5419 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2750,Z6739,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3817,Z7605,(R u65 Z232 65)⟩,⟨Z1064,(R (R Z4968 u76 76) u90 90),Z1064,Z1064⟩,⟨(R u36 Z2042 36),(R Z5797 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2994,Z6854,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z414 1),(R Z4116 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R Z5103 u90 90),Z1307,Z1307⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6062 u34 34),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3203,Z7042,Z3203,Z3203⟩⟩,⟨⟨Z688,(R Z4544 u120 120),Z688,Z688⟩,⟨Z1491,(R (R Z5320 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u49 Z2518 49),(R Z6378 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z7202 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R Z7506 u88 88),(R u65 Z62 65)⟩,⟨Z922,Z4878,Z922,Z922⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5519 u90 90),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u63 Z2815 63),Z6762,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3860,(R Z7645 u34 34),(R Z295 u102 102)⟩,⟨Z1168,(R (R Z5009 u76 76) u120 120),Z1168,Z1168⟩,⟨Z2115,(R Z5825 u120 120),Z2115,Z2115⟩,⟨(R u63 Z3035 63),Z6900,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z472,Z4232,Z472,Z472⟩,⟨Z1387,Z5172,Z1387,Z1387⟩,⟨Z2328,Z6123,Z2328,Z2328⟩,⟨Z3223,(R Z7091 u88 88),Z3223,Z3223⟩⟩,⟨⟨Z708,Z4668,Z708,Z708⟩,⟨Z1513,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1513,Z1513⟩,⟨(R u113 Z2539 113),Z6531,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3399,Z7225,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,(R Z7532 u88 88),(R u65 Z116 65)⟩,⟨Z966,(R (R Z4907 u76 76) u90 90),Z966,Z966⟩,⟨Z1932,(R Z5599 u102 102),Z1932,Z1932⟩,⟨Z2912,(R Z6795 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z3885,Z7729,(R u79 Z335 79)⟩,⟨Z1202,(R Z5045 u76 76),Z1202,Z1202⟩,⟨(R u44 Z2152 44),(R Z5860 u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3101,(R Z6955 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4292 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1406,(R (R (R Z5205 u22 22) u86 86) u120 120),Z1406,Z1406⟩,⟨Z2365,Z6199,Z2365,Z2365⟩,⟨(R u63 Z3244 63),Z7111,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4746 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5368 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6595,Z2594,Z2594⟩,⟨Z3463,(R Z7255 u34 34),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3742,(R Z7568 u34 34),(R Z188 u76 76)⟩,⟨Z999,(R (R (R Z4939 u22 22) u76 76) u86 86),Z999,Z999⟩,⟨Z2013,Z5732,Z2013,Z2013⟩,⟨(R u113 Z2958 113),Z6821,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z378,(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7757 u34 34),Z378⟩,⟨Z1291,(R (R (R Z5074 u22 22) u86 86) u90 90),Z1291,Z1291⟩,⟨Z2187,(R Z5991 u34 34),Z2187,Z2187⟩,⟨(R u127 Z3163 127),(R Z6994 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4364,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5282 u102 102) u120 120),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2399 u102 102),Z6286,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3269 63),(R Z7136 u34 34),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4786 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1654 u88 88),(R (R Z5397 u22 22) u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6711,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3519,Z7336,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R Z7360 u34 34),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R (R Z4792 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5403 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6721 u34 34),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3756,Z7587,(R (R Z193 u76 76) u100 100)⟩,⟨Z1010,(R (R (R Z4945 u22 22) u76 76) u86 86),Z1010,Z1010⟩,⟨(R Z2025 u111 111),(R Z5740 u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2977,Z6831,Z2977,Z2977⟩⟩,⟨⟨Z390,(R Z4078 u76 76),Z7774,Z390⟩,⟨Z1296,(R (R Z5080 u22 22) u86 86),Z1296,Z1296⟩,⟨Z2229,Z6025,Z2229,Z2229⟩,⟨Z3177,Z7002,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),Z4428,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1452,(R Z5295 u120 120),Z1452,Z1452⟩,⟨(R u112 Z2495 112),Z6327,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u127 Z3294 127),Z7172,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7446 u34 34),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4851,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1773 36),Z5457,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2776 u22 22),Z6748,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z244,Z3829,Z7612,Z244⟩,⟨(R Z1074 u86 86),(R (R Z4977 u76 76) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z5804 u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z3008,Z6868,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4127 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R (R Z5112 u90 90) u120 120),Z1356,Z1356⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6079,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3212,(R Z7054 u88 88),Z3212,Z3212⟩⟩,⟨⟨Z693,(R Z4596 u102 102),Z693,Z693⟩,⟨Z1496,(R (R Z5326 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2528 113),(R Z6411 u34 34),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R Z7208 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z7514 u88 88),(R u65 Z67 65)⟩,⟨Z938,Z4887,Z938,Z938⟩,⟨Z1893,(R Z5535 u90 90),Z1893,Z1893⟩,⟨(R u127 Z2849 127),(R Z6769 u34 34),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3868,Z7653,(R u15 Z302 15)⟩,⟨(R Z1179 u88 88),(R (R Z5023 u76 76) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2134,Z5831,Z2134,Z2134⟩,⟨(R u127 Z3050 127),Z6916,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z492,(R (R Z4264 u22 22) u86 86),Z492,Z492⟩,⟨Z1393,(R Z5184 u120 120),Z1393,Z1393⟩,⟨Z2340,Z6143,Z2340,Z2340⟩,⟨Z3228,(R Z7097 u34 34),Z3228,Z3228⟩⟩,⟨⟨Z715,Z4692,Z715,Z715⟩,⟨Z1529,(R (R Z5350 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u49 Z2550 49),(R Z6543 u34 34),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3433,Z7237,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,(R Z7544 u88 88),(R u65 Z128 65)⟩,⟨Z972,(R (R Z4918 u76 76) u120 120),Z972,Z972⟩,⟨Z1940,Z5655,Z1940,Z1940⟩,⟨(R u49 Z2929 49),(R Z6800 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z349,Z4006,(R Z7740 u34 34),Z349⟩,⟨Z1236,(R (R Z5055 u76 76) u120 120),Z1236,Z1236⟩,⟨Z2170,(R Z5915 u34 34),Z2170,Z2170⟩,⟨(R u116 Z3115 116),(R Z6961 u34 34),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4306 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1411,(R Z5224 u90 90),Z1411,Z1411⟩,⟨(R Z2370 u48 48),Z6227,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3252 127),Z7119,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4757,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6623,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3489,Z7292,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3553,(R Z7400 u88 88),(R u1 Z15 1)⟩,⟨(R u79 Z787 79),(R (R Z4797 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5409 u22 22) u86 86) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),Z6732,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3771,(R Z7591 u34 34),(R u1 Z206 1)⟩,⟨(R Z1017 u88 88),(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2030,(R Z5789 u102 102),Z2030,Z2030⟩,⟨Z2984,Z6838,Z2984,Z2984⟩⟩,⟨⟨(R Z400 u88 88),(R Z4092 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1300,(R (R (R Z5085 u22 22) u86 86) u120 120),Z1300,Z1300⟩,⟨(R (R Z2237 u108 108) u111 111),Z6035,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3195,Z7021,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),Z4470,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1471,Z5306,Z1471,Z1471⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6354 u88 88),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3317,Z7177,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7494 u88 88),Z35⟩,⟨(R Z887 u22 22),Z4857,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1808,(R Z5491 u120 120),Z1808,Z1808⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6752,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z270 u22 22),Z3842,Z7632,(R Z270 u22 22)⟩,⟨Z1135,(R Z4984 u76 76),Z1135,Z1135⟩,⟨Z2105,(R Z5809 u102 102),Z2105,Z2105⟩,⟨(R Z3015 u90 90),(R Z6887 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z5137,Z1369,Z1369⟩,⟨Z2312,Z6103,Z2312,Z2312⟩,⟨Z3216,Z7067,Z3216,Z3216⟩⟩,⟨⟨Z697,(R (R Z4610 u102 102) u120 120),Z697,Z697⟩,⟨Z1501,(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),Z1501,Z1501⟩,⟨(R u113 Z2532 113),(R Z6455 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3376,Z7216,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R (R Z7522 u34 34) u88 88),(R u65 Z71 65)⟩,⟨Z948,Z4893,Z948,Z948⟩,⟨Z1911,(R Z5541 u90 90),Z1911,Z1911⟩,⟨Z2875,(R Z6779 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z315 15),Z3877,(R Z7690 u34 34),(R u15 Z315 15)⟩,⟨Z1189,(R Z5029 u76 76),Z1189,Z1189⟩,⟨(R u44 Z2139 44),Z5838,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3061 127),(R Z6946 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z4278 u22 22) u86 86) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1398,(R (R Z5196 u22 22) u86 86),Z1398,Z1398⟩,⟨(R Z2345 u111 111),Z6166,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3234 63),Z7101,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z719,Z4732,Z719,Z719⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5356 u22 22) u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6555 u34 34),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3452,Z7246,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3729,(R Z7550 u88 88),Z158⟩,⟨Z978,(R Z4926 u76 76),Z978,Z978⟩,⟨Z2001,Z5691,Z2001,Z2001⟩,⟨(R u113 Z2943 113),(R Z6808 u34 34),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z365,Z4024,(R Z7746 u34 34),Z365⟩,⟨(R Z1282 u90 90),(R Z5064 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2180,Z5958,Z2180,Z2180⟩,⟨(R u63 Z3128 63),Z6975,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z579,Z4327,Z579,Z579⟩,⟨Z1418,Z5242,Z1418,Z1418⟩,⟨(R u112 Z2378 112),Z6242,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3257 127),Z7127,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4773,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1627,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1627,Z1627⟩,⟨(R u113 Z2635 113),Z6647,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R Z7313 u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R Z7413 u34 34),(R u65 Z21 65)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4807,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5416 u22 22) u86 86) u120 120),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),Z6736,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3813,Z7599,(R u65 Z225 65)⟩,⟨(R Z1048 u22 22),(R Z4964 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2036 36),(R Z5794 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2990,(R Z6846 u34 34),Z2990,Z2990⟩⟩,⟨⟨(R Z404 u88 88),(R Z4104 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1304,Z5089,Z1304,Z1304⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6050,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3199,(R Z7039 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z676,Z4528,Z676,Z676⟩,⟨Z1481,(R (R Z5316 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u49 Z2511 49),(R (R Z6362 u34 34) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,Z7189,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R Z7503 u88 88),(R u1 Z40 1)⟩,⟨(R Z914 u90 90),(R (R Z4873 u102 102) u120 120),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1815 u100 100),(R Z5510 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2806,Z6756,Z2806,Z2806⟩⟩,⟨⟨Z275,Z3854,Z7642,Z275⟩,⟨Z1153,(R Z5004 u76 76),Z1153,Z1153⟩,⟨Z2110,(R Z5820 u120 120),Z2110,Z2110⟩,⟨(R u63 Z3019 63),(R Z6891 u34 34),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z455,Z4188,Z455,Z455⟩,⟨Z1376,(R Z5159 u102 102),Z1376,Z1376⟩,⟨Z2319,(R Z6114 u88 88),Z2319,Z2319⟩,⟨Z3220,(R (R Z7085 u34 34) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z705,Z4648,Z705,Z705⟩,⟨Z1507,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1507,Z1507⟩,⟨(R u113 Z2536 113),Z6503,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3393,Z7220,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R (R Z7527 u34 34) u88 88),(R u1 Z104 1)⟩,⟨Z960,Z4903,Z960,Z960⟩,⟨(R Z1922 u102 102),(R Z5566 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2883,Z6792,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z328 79),Z3881,(R Z7696 u34 34),(R u79 Z328 79)⟩,⟨Z1199,(R (R Z5039 u76 76) u120 120),Z1199,Z1199⟩,⟨Z2146,Z5845,Z2146,Z2146⟩,⟨(R u44 Z3087 44),(R Z6951 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z512,(R (R Z4286 u22 22) u86 86),Z512,Z512⟩,⟨Z1402,(R (R Z5201 u22 22) u86 86),Z1402,Z1402⟩,⟨Z2356,Z6187,Z2356,Z2356⟩,⟨(R u63 Z3239 63),(R Z7108 u34 34),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z723,(R Z4740 u76 76),Z723,Z723⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5365 u22 22) u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2575 113),(R Z6567 u34 34),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R Z7250 u34 34),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z162,Z3738,(R Z7563 u88 88),Z162⟩,⟨Z987,(R Z4936 u76 76),Z987,Z987⟩,⟨Z2007,(R Z5724 u102 102),Z2007,Z2007⟩,⟨(R u113 Z2953 113),Z6817,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z375,(R Z4052 u76 76),(R Z7752 u34 34),Z375⟩,⟨Z1287,(R Z5070 u120 120),Z1287,Z1287⟩,⟨(R Z2184 u108 108),Z5966,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3153 127),Z6990,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,Z4348,Z586,Z586⟩,⟨Z1429,Z5263,Z1429,Z1429⟩,⟨(R u112 Z2387 112),(R Z6255 u34 34),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u63 Z3265 63),(R Z7131 u34 34),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4783,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1644,(R (R (R Z5394 u22 22) u86 86) u120 120),Z1644,Z1644⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z6671,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,⟨Z3506,Z7330,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7427,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4818 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,(R Z5420 u90 90),Z1765,Z1765⟩,⟨Z2753,Z6740,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),Z3823,Z7606,(R u65 Z233 65)⟩,⟨Z1069,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1069,Z1069⟩,⟨(R u36 Z2043 36),(R (R Z5799 u102 102) u120 120),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2997,Z6855,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z415 1),(R Z4120 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1308,(R Z5104 u90 90),Z1308,Z1308⟩,⟨(R u44 Z2252 44),(R Z6063 u34 34),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3208,(R Z7043 u34 34),Z3208,Z3208⟩⟩,⟨⟨Z689,Z4548,Z689,Z689⟩,⟨Z1492,(R (R Z5321 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z6394 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z7203 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R Z7508 u88 88),(R u65 Z63 65)⟩,⟨Z927,Z4881,Z927,Z927⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5521 u90 90),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u63 Z2824 63),Z6763,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3861,(R Z7646 u34 34),(R (R Z296 u86 86) u102 102)⟩,⟨Z1171,(R Z5010 u76 76),Z1171,Z1171⟩,⟨Z2121,Z5826,Z2121,Z2121⟩,⟨(R u63 Z3036 63),(R Z6903 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z475,(R (R Z4254 u22 22) u86 86),Z475,Z475⟩,⟨Z1388,(R Z5175 u120 120),Z1388,Z1388⟩,⟨Z2329,(R Z6130 u34 34),Z2329,Z2329⟩,⟨Z3224,(R Z7093 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z709,Z4672,Z709,Z709⟩,⟨Z1516,(R (R Z5341 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2540 113),(R Z6534 u34 34),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,Z7226,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,(R Z7533 u88 88),(R u65 Z117 65)⟩,⟨Z967,(R Z4910 u76 76),Z967,Z967⟩,⟨Z1933,Z5601,Z1933,Z1933⟩,⟨(R u49 Z2920 49),(R (R Z6796 u34 34) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3976 u76 76),Z7732,(R u79 Z340 79)⟩,⟨(R Z1203 u22 22),(R Z5046 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2155,(R Z5861 u120 120),Z2155,Z2155⟩,⟨(R u116 Z3106 116),(R Z6957 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4294 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1407,(R (R Z5206 u22 22) u86 86),Z1407,Z1407⟩,⟨Z2366,Z6203,Z2366,Z2366⟩,⟨(R u63 Z3247 63),Z7114,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4750 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5370 u22 22) u86 86) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6599,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,(R Z7256 u34 34),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3745,Z7572,(R (R Z189 u76 76) u100 100)⟩,⟨(R u116 Z1000 116),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2015,(R Z5735 u120 120),Z2015,Z2015⟩,⟨Z2961,Z6822,Z2961,Z2961⟩⟩,⟨⟨Z379,(R Z4064 u76 76),(R Z7758 u34 34),Z379⟩,⟨Z1292,(R (R Z5075 u22 22) u86 86),Z1292,Z1292⟩,⟨(R Z2188 u108 108),Z5999,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6995 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4368,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5283 u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6290,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z7144,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4787 u22 22) u86 86),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1655,(R (R Z5398 u22 22) u86 86),Z1655,Z1655⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z6713,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,⟨Z3521,Z7341,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,Z7375,(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R (R Z4793 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5405 u22 22) u86 86) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6722,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3763,(R Z7588 u34 34),Z194⟩,⟨(R u116 Z1011 116),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R Z2027 u111 111),Z5741,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2978,Z6832,Z2978,Z2978⟩⟩,⟨⟨Z392,(R Z4080 u76 76),Z7806,Z392⟩,⟨Z1297,(R (R Z5081 u22 22) u86 86),Z1297,Z1297⟩,⟨Z2230,Z6026,Z2230,Z2230⟩,⟨Z3186,Z7016,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z656 79),Z4444,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1464,Z5297,Z1464,Z1464⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z6335,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7174 u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R Z7489 u88 88),(R u65 Z30 65)⟩,⟨Z864,Z4853,Z864,Z864⟩,⟨Z1784,Z5458,Z1784,Z1784⟩,⟨(R Z2778 u22 22),Z6749,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z247,Z3830,Z7614,Z247⟩,⟨Z1075,(R (R Z4978 u76 76) u90 90),Z1075,Z1075⟩,⟨Z2083,(R Z5805 u102 102),Z2083,Z2083⟩,⟨Z3012,Z6880,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4128 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R Z5114 u90 90),Z1362,Z1362⟩,⟨(R (R u44 Z2265 44) u48 48),Z6087,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨Z3213,Z7055,Z3213,Z3213⟩⟩,⟨⟨Z694,(R Z4597 u102 102),Z694,Z694⟩,⟨Z1497,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1497,Z1497⟩,⟨(R u113 Z2529 113),Z6423,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R Z7213 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R Z7518 u88 88),(R u65 Z68 65)⟩,⟨Z939,Z4888,Z939,Z939⟩,⟨Z1894,(R Z5536 u90 90),Z1894,Z1894⟩,⟨(R u127 Z2850 127),Z6772,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3873,Z7658,(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),(R (R Z5024 u76 76) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2135,(R Z5835 u120 120),Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6919,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z503,(R (R Z4266 u22 22) u86 86),Z503,Z503⟩,⟨Z1394,(R (R Z5193 u22 22) u86 86),Z1394,Z1394⟩,⟨(R Z2342 u111 111),Z6147,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3229,Z7098,Z3229,Z3229⟩⟩,⟨⟨Z716,Z4704,Z716,Z716⟩,⟨Z1530,(R (R Z5351 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6546 u34 34),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3434,(R Z7238 u34 34),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,(R Z7545 u88 88),(R u65 Z129 65)⟩,⟨Z973,(R Z4919 u76 76),Z973,Z973⟩,⟨Z1944,Z5656,Z1944,Z1944⟩,⟨(R u49 Z2930 49),(R Z6804 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z353,Z4008,(R Z7741 u34 34),Z353⟩,⟨Z1256,(R Z5056 u76 76),Z1256,Z1256⟩,⟨Z2171,Z5954,Z2171,Z2171⟩,⟨(R Z3120 u108 108),Z6964,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4308 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1412,(R Z5228 u90 90),Z1412,Z1412⟩,⟨(R Z2371 u48 48),Z6231,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3253 127),Z7120,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4761,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z6627,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z7308 u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3555,(R (R Z7401 u34 34) u88 88),(R u1 Z18 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4798 u22 22) u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5410 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),Z6733,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3773,(R Z7593 u34 34),(R u1 Z211 1)⟩,⟨Z1023,(R (R (R Z4951 u22 22) u76 76) u86 86),Z1023,Z1023⟩,⟨(R u36 Z2031 36),(R Z5790 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2986,(R Z6839 u34 34),Z2986,Z2986⟩⟩,⟨⟨Z401,(R Z4096 u76 76),Z401,Z401⟩,⟨Z1301,(R (R Z5086 u22 22) u86 86),Z1301,Z1301⟩,⟨(R (R Z2238 u108 108) u111 111),Z6038,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3196,Z7032,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),Z4472,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1478,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1478,Z1478⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),(R Z6355 u88 88),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨Z3318,(R Z7178 u34 34),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7500 u88 88),(R u1 Z36 1)⟩,⟨Z888,(R Z4868 u102 102),Z888,Z888⟩,⟨(R Z1812 u100 100),(R Z5496 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6753,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z271 u22 22),Z3847,(R Z7633 u34 34),(R Z271 u22 22)⟩,⟨Z1136,(R (R Z4988 u76 76) u120 120),Z1136,Z1136⟩,⟨Z2107,(R Z5816 u102 102),Z2107,Z2107⟩,⟨(R Z3016 u90 90),Z6888,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4164,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,(R Z5139 u102 102),Z1370,Z1370⟩,⟨Z2316,Z6106,Z2316,Z2316⟩,⟨Z3217,(R Z7082 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z702,(R Z4616 u102 102),Z702,Z702⟩,⟨Z1503,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6471,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R Z7217 u34 34),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3668,(R (R Z7523 u34 34) u88 88),Z87⟩,⟨Z949,(R Z4895 u120 120),Z949,Z949⟩,⟨(R Z1918 u102 102),(R (R Z5552 u90 90) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2880 u52 52),(R Z6783 u34 34),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u15 Z317 15),Z3878,(R Z7691 u34 34),(R u15 Z317 15)⟩,⟨Z1190,(R Z5031 u76 76),Z1190,Z1190⟩,⟨(R u44 Z2140 44),(R Z5840 u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3062 127),(R Z6947 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4280 u22 22) u86 86) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1399,(R (R Z5197 u22 22) u86 86),Z1399,Z1399⟩,⟨(R Z2347 u111 111),Z6170,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3235 63),Z7105,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z720,(R Z4733 u76 76),Z720,Z720⟩,⟨(R Z1549 u90 90),(R (R (R Z5360 u22 22) u86 86) u120 120),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2572 113),(R Z6562 u34 34),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3454,Z7247,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3730,(R Z7551 u88 88),(R u36 Z159 36)⟩,⟨Z981,(R (R Z4928 u76 76) u102 102),Z981,Z981⟩,⟨Z2002,(R Z5718 u102 102),Z2002,Z2002⟩,⟨(R u113 Z2946 113),Z6812,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z366,Z4028,(R Z7747 u34 34),Z366⟩,⟨(R Z1283 u90 90),Z5066,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2181,Z5959,Z2181,Z2181⟩,⟨(R u63 Z3140 63),Z6981,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4328,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1420,(R Z5259 u102 102),Z1420,Z1420⟩,⟨Z2380,Z6246,Z2380,Z2380⟩,⟨(R u127 Z3259 127),(R Z7128 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4777,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z6651,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R Z7319 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,Z7422,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4811,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5417 u22 22) u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2744 113),Z6737,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3814,Z7601,(R u65 Z226 65)⟩,⟨Z1049,(R Z4965 u76 76),Z1049,Z1049⟩,⟨(R u36 Z2037 36),(R Z5795 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2991,(R Z6847 u34 34),Z2991,Z2991⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4110 u76 76) u120 120),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1305,Z5090,Z1305,Z1305⟩,⟨(R u44 Z2246 44),Z6055,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3200,Z7040,Z3200,Z3200⟩⟩,⟨⟨Z682,Z4536,Z682,Z682⟩,⟨Z1482,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1482,Z1482⟩,⟨(R u49 Z2514 49),(R (R Z6363 u34 34) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,Z7191,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R Z7504 u88 88),(R u1 Z41 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4876,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1817,(R Z5515 u90 90),Z1817,Z1817⟩,⟨(R u63 Z2811 63),Z6757,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z284,Z3858,(R Z7643 u34 34),Z284⟩,⟨Z1154,(R Z5005 u76 76),Z1154,Z1154⟩,⟨Z2112,Z5821,Z2112,Z2112⟩,⟨(R u63 Z3023 63),Z6894,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z459,(R (R Z4190 u22 22) u86 86),Z459,Z459⟩,⟨Z1381,(R Z5164 u102 102),Z1381,Z1381⟩,⟨Z2326,(R Z6115 u88 88),Z2326,Z2326⟩,⟨Z3221,(R Z7086 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z706,Z4652,Z706,Z706⟩,⟨Z1510,(R (R (R (R Z5337 u22 22) u86 86) u90 90) u120 120),Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z6507,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z7221,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z113,Z3682,(R (R Z7529 u34 34) u88 88),Z113⟩,⟨Z964,(R Z4904 u76 76),Z964,Z964⟩,⟨Z1927,(R (R Z5569 u90 90) u120 120),Z1927,Z1927⟩,⟨(R Z2884 u52 52),(R Z6793 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u79 Z331 79),Z3882,Z7717,(R u79 Z331 79)⟩,⟨Z1200,(R Z5040 u76 76),Z1200,Z1200⟩,⟨(R u44 Z2148 44),Z5852,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3093 u52 52),(R Z6952 u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4288 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R (R Z5202 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2357,(R Z6194 u34 34),Z2357,Z2357⟩,⟨(R u63 Z3241 63),Z7109,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4742 u76 76) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1553,(R (R Z5366 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2576 113),Z6579,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3460,(R Z7251 u34 34),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z173,Z3739,(R Z7566 u88 88),Z173⟩,⟨(R Z995 u52 52),(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2009,Z5726,Z2009,Z2009⟩,⟨(R u113 Z2955 113),Z6818,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z376,(R Z4054 u76 76),(R Z7753 u34 34),Z376⟩,⟨Z1289,Z5072,Z1289,Z1289⟩,⟨(R Z2185 u108 108),(R Z5974 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3154 127),(R Z6992 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,Z4352,Z618,Z618⟩,⟨Z1438,Z5267,Z1438,Z1438⟩,⟨(R u112 Z2390 112),Z6270,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3266 63),(R Z7133 u34 34),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4784 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1645,(R (R Z5395 u22 22) u86 86),Z1645,Z1645⟩,⟨(R (R u116 Z2695 116) u120 120),Z6695,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,⟨Z3508,Z7331,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,Z7432,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4819 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1770 36),(R Z5424 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2756,Z6741,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z237 65),Z3826,Z7608,(R u65 Z237 65)⟩,⟨(R Z1070 u86 86),(R (R Z4972 u76 76) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2046,(R Z5800 u102 102),Z2046,Z2046⟩,⟨Z3002,Z6861,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z424 1),Z4122,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,(R (R Z5106 u90 90) u102 102),Z1341,Z1341⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6067,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3209,Z7046,Z3209,Z3209⟩⟩,⟨⟨Z690,Z4552,Z690,Z690⟩,⟨Z1493,(R (R Z5322 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R Z6398 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3342,(R Z7204 u88 88),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R Z7510 u88 88),(R u65 Z64 65)⟩,⟨Z935,Z4882,Z935,Z935⟩,⟨Z1871,(R Z5525 u90 90),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z6765 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3862,(R Z7648 u34 34),(R (R Z297 u86 86) u102 102)⟩,⟨Z1174,(R Z5011 u76 76),Z1174,Z1174⟩,⟨Z2130,Z5827,Z2130,Z2130⟩,⟨(R u63 Z3037 63),Z6905,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z478,(R (R (R Z4258 u22 22) u86 86) u90 90),Z478,Z478⟩,⟨Z1389,Z5176,Z1389,Z1389⟩,⟨Z2330,(R Z6131 u34 34),Z2330,Z2330⟩,⟨Z3225,(R Z7094 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z711,Z4676,Z711,Z711⟩,⟨Z1519,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1519,Z1519⟩,⟨Z2541,(R Z6535 u34 34),Z2541,Z2541⟩,⟨Z3417,Z7227,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,(R Z7537 u88 88),(R u65 Z118 65)⟩,⟨Z969,(R (R Z4912 u76 76) u102 102),Z969,Z969⟩,⟨Z1934,(R Z5605 u120 120),Z1934,Z1934⟩,⟨(R u49 Z2921 49),(R Z6797 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z3986 u22 22) u86 86),(R Z7733 u34 34),(R u79 Z341 79)⟩,⟨(R Z1204 u22 22),(R (R Z5048 u76 76) u120 120),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2167,Z5862,Z2167,Z2167⟩,⟨(R u116 Z3108 116),(R Z6958 u88 88),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4296 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1408,(R (R Z5207 u22 22) u86 86),Z1408,Z1408⟩,⟨Z2367,Z6207,Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z7116,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4751,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5371 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6603,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3465,Z7270,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3746,Z7577,(R Z190 u100 100)⟩,⟨Z1004,(R (R (R Z4941 u22 22) u76 76) u86 86),Z1004,Z1004⟩,⟨Z2016,Z5736,Z2016,Z2016⟩,⟨Z2965,Z6827,Z2965,Z2965⟩⟩,⟨⟨Z380,(R (R Z4068 u76 76) u90 90),(R Z7764 u34 34),Z380⟩,⟨Z1293,(R (R Z5076 u22 22) u86 86),Z1293,Z1293⟩,⟨Z2189,Z6007,Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z6997 u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4396 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1445 u76 76),(R Z5284 u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6310 u34 34),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),Z7145,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4788 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1656 u88 88),(R (R (R Z5400 u22 22) u86 86) u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),(R Z6717 u88 88),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,⟨Z3524,Z7352,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3546,Z7381,(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R (R Z4794 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5406 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6724,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R Z7589 u34 34),(R u1 Z200 1)⟩,⟨(R u116 Z1012 116),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2028 u111 111),(R Z5750 u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2980,Z6835,Z2980,Z2980⟩⟩,⟨⟨Z394,(R (R Z4086 u76 76) u102 102),Z7813,Z394⟩,⟨Z1298,(R (R Z5082 u22 22) u86 86),Z1298,Z1298⟩,⟨Z2231,Z6027,Z2231,Z2231⟩,⟨Z3188,Z7018,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z657 79),Z4448,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1465,Z5302,Z1465,Z1465⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z6347,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨(R u127 Z3297 127),Z7175,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R Z7490 u88 88),(R u65 Z32 65)⟩,⟨(R Z885 u22 22),Z4854,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1785,Z5462,Z1785,Z1785⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6750 u88 88),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z262,Z3831,Z7617,Z262⟩,⟨Z1129,(R Z4980 u76 76),Z1129,Z1129⟩,⟨Z2084,(R Z5806 u102 102),Z2084,Z2084⟩,⟨(R Z3013 u90 90),Z6883,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4136 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,Z5127,Z1364,Z1364⟩,⟨Z2295,Z6095,Z2295,Z2295⟩,⟨Z3214,(R Z7058 u34 34),Z3214,Z3214⟩⟩,⟨⟨Z695,(R Z4600 u102 102),Z695,Z695⟩,⟨Z1499,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6446,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R Z7214 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R Z7520 u88 88),(R u65 Z69 65)⟩,⟨Z940,(R Z4891 u120 120),Z940,Z940⟩,⟨Z1896,(R (R Z5539 u90 90) u120 120),Z1896,Z1896⟩,⟨(R u127 Z2852 127),Z6777,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3874,(R Z7688 u34 34),(R u15 Z308 15)⟩,⟨Z1187,(R (R Z5027 u76 76) u102 102),Z1187,Z1187⟩,⟨Z2136,(R Z5836 u120 120),Z2136,Z2136⟩,⟨(R u127 Z3056 127),Z6921,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4270 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1395,(R (R (R Z5194 u22 22) u86 86) u90 90),Z1395,Z1395⟩,⟨(R Z2343 u111 111),Z6155,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3232 63),Z7099,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z717,Z4708,Z717,Z717⟩,⟨Z1542,(R (R Z5352 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6547 u34 34),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3437,Z7241,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,(R Z7546 u88 88),(R u65 Z130 65)⟩,⟨Z975,(R (R (R Z4921 u22 22) u76 76) u86 86),Z975,Z975⟩,⟨(R Z1946 u34 34),Z5658,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u49 Z2932 49),(R Z6805 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z356,(R Z4014 u102 102),(R Z7742 u34 34),Z356⟩,⟨Z1259,(R (R Z5057 u22 22) u86 86),Z1259,Z1259⟩,⟨Z2172,Z5955,Z2172,Z2172⟩,⟨Z3124,Z6970,Z3124,Z3124⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4310 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1413,(R Z5238 u102 102),Z1413,Z1413⟩,⟨(R u112 Z2375 112),Z6234,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3254 127),Z7121,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4762,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1606,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z6631,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R Z7309 u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R Z7410 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),(R Z4799 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5411 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6734 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,(R Z7595 u34 34),(R u1 Z213 1)⟩,⟨(R Z1045 u22 22),(R (R Z4952 u76 76) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2033,(R Z5791 u102 102),Z2033,Z2033⟩,⟨Z2988,(R Z6840 u34 34),Z2988,Z2988⟩⟩,⟨⟨(R Z402 u88 88),(R Z4098 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1302,(R (R Z5087 u22 22) u86 86),Z1302,Z1302⟩,⟨(R (R Z2240 u108 108) u111 111),Z6043,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3197,Z7036,Z3197,Z3197⟩⟩,⟨⟨Z669,(R Z4520 u102 102),Z669,Z669⟩,⟨Z1479,(R (R Z5314 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u49 Z2509 49),(R Z6358 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z7181,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R Z7501 u88 88),(R u1 Z37 1)⟩,⟨(R Z889 u22 22),(R Z4870 u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1813 u100 100),(R Z5506 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6754 u34 34),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z272 u22 22),Z3848,Z7634,(R Z272 u22 22)⟩,⟨Z1141,(R Z4989 u76 76),Z1141,Z1141⟩,⟨Z2108,Z5817,Z2108,Z2108⟩,⟨(R Z3017 u90 90),Z6889,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4168,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,Z5141,Z1371,Z1371⟩,⟨Z2317,Z6107,Z2317,Z2317⟩,⟨Z3218,(R Z7083 u88 88),Z3218,Z3218⟩⟩,⟨⟨Z703,Z4628,Z703,Z703⟩,⟨Z1504,(R (R (R Z5333 u22 22) u86 86) u90 90),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z6494 u34 34),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z7218,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R (R Z7524 u34 34) u88 88),(R u1 Z91 1)⟩,⟨Z950,Z4896,Z950,Z950⟩,⟨(R Z1919 u102 102),(R (R Z5558 u90 90) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2881 u52 52),Z6784,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u15 Z318 15),Z3879,(R Z7693 u34 34),(R u15 Z318 15)⟩,⟨Z1191,(R Z5036 u76 76),Z1191,Z1191⟩,⟨Z2142,Z5841,Z2142,Z2142⟩,⟨(R u127 Z3063 127),(R Z6948 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4282 u22 22) u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1400,(R (R (R Z5199 u22 22) u86 86) u102 102),Z1400,Z1400⟩,⟨Z2348,Z6175,Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z7106,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z721,(R (R (R Z4735 u22 22) u76 76) u86 86),Z721,Z721⟩,⟨(R Z1550 u86 86),(R (R Z5362 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2573 113),(R Z6563 u34 34),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,(R Z7248 u34 34),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3733,(R Z7556 u88 88),(R u36 Z160 36)⟩,⟨Z982,(R Z4930 u76 76),Z982,Z982⟩,⟨Z2004,(R Z5719 u102 102),Z2004,Z2004⟩,⟨(R u113 Z2947 113),Z6814,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z369,(R Z4038 u120 120),(R Z7748 u34 34),Z369⟩,⟨(R Z1285 u90 90),Z5067,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2182,Z5962,Z2182,Z2182⟩,⟨(R u127 Z3151 127),(R Z6982 u34 34),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4336 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1425,Z5261,Z1425,Z1425⟩,⟨Z2381,Z6250,Z2381,Z2381⟩,⟨(R u127 Z3261 127),(R Z7129 u34 34),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4778,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1630,(R (R Z5390 u22 22) u86 86),Z1630,Z1630⟩,⟨(R u116 Z2682 116),Z6659,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3500,Z7321,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7423,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4813 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1762 u100 100),(R Z5418 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2745 113),(R Z6738 u34 34),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,Z7604,(R u65 Z227 65)⟩,⟨Z1063,(R (R Z4966 u76 76) u90 90),Z1063,Z1063⟩,⟨Z2040,(R Z5796 u102 102),Z2040,Z2040⟩,⟨Z2992,Z6848,Z2992,Z2992⟩⟩,⟨⟨Z406,(R (R Z4112 u76 76) u120 120),Z406,Z406⟩,⟨Z1306,Z5097,Z1306,Z1306⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6059,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3201,Z7041,Z3201,Z3201⟩⟩,⟨⟨Z683,(R Z4542 u120 120),Z683,Z683⟩,⟨Z1490,(R (R Z5319 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z6371 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R Z7192 u34 34),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7505 u88 88),(R u1 Z43 1)⟩,⟨Z917,Z4877,Z917,Z917⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5518 u90 90) u120 120),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u63 Z2814 63),Z6760,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3859,(R Z7644 u34 34),(R Z294 u86 86)⟩,⟨Z1167,(R Z5007 u76 76),Z1167,Z1167⟩,⟨Z2113,Z5822,Z2113,Z2113⟩,⟨(R u63 Z3025 63),Z6897,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z471,(R (R Z4192 u22 22) u86 86),Z471,Z471⟩,⟨Z1382,Z5167,Z1382,Z1382⟩,⟨Z2327,Z6119,Z2327,Z2327⟩,⟨Z3222,(R Z7088 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z707,Z4656,Z707,Z707⟩,⟨Z1512,(R (R (R Z5338 u22 22) u86 86) u90 90),Z1512,Z1512⟩,⟨(R u113 Z2538 113),Z6519,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,Z7223,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R (R Z7530 u34 34) u88 88),(R u65 Z115 65)⟩,⟨Z965,(R (R (R Z4905 u22 22) u76 76) u86 86),Z965,Z965⟩,⟨Z1928,(R Z5571 u90 90),Z1928,Z1928⟩,⟨(R Z2885 u52 52),(R Z6794 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u79 Z334 79),Z3884,Z7728,(R u79 Z334 79)⟩,⟨Z1201,(R Z5041 u76 76),Z1201,Z1201⟩,⟨(R u44 Z2149 44),(R Z5854 u120 120),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u116 Z3099 116),(R Z6953 u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4290 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1405,(R (R Z5203 u22 22) u86 86),Z1405,Z1405⟩,⟨Z2358,(R Z6195 u34 34),Z2358,Z2358⟩,⟨(R u63 Z3242 63),Z7110,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4744 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5367 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2577 113),Z6587,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3462,(R Z7253 u34 34),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z179,Z3741,Z7567,Z179⟩,⟨Z998,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),Z998,Z998⟩,⟨Z2010,Z5727,Z2010,Z2010⟩,⟨(R u113 Z2956 113),(R Z6819 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z377,(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7755 u34 34),Z377⟩,⟨Z1290,(R (R Z5073 u22 22) u86 86),Z1290,Z1290⟩,⟨(R Z2186 u108 108),(R Z5990 u34 34),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3162 127),(R Z6993 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4360 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5277 u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2393,Z6271,Z2393,Z2393⟩,⟨(R u63 Z3268 63),(R Z7135 u34 34),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4785 u22 22) u86 86) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1653 u88 88),(R (R Z5396 u22 22) u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6699,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,⟨Z3517,Z7332,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3585,Z7443,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4823 u90 90) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1771 36),(R (R Z5428 u90 90) u120 120),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2767,Z6746,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z238 65),Z3827,Z7610,(R u65 Z238 65)⟩,⟨(R Z1071 u86 86),(R (R Z4973 u76 76) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u36 Z2049 36),(R Z5801 u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3003,Z6862,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z426 1),Z4124,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R Z5108 u90 90),Z1343,Z1343⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6071,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3210,Z7051,Z3210,Z3210⟩⟩,⟨⟨Z691,(R Z4592 u102 102),Z691,Z691⟩,⟨Z1494,(R (R (R Z5324 u22 22) u86 86) u120 120),Z1494,Z1494⟩,⟨(R u113 Z2526 113),(R Z6399 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3345,(R (R Z7205 u34 34) u88 88),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R Z7511 u88 88),(R u65 Z65 65)⟩,⟨Z936,Z4883,Z936,Z936⟩,⟨Z1873,(R Z5531 u90 90),Z1873,Z1873⟩,⟨(R u127 Z2846 127),Z6766,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3864,(R Z7650 u34 34),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),(R (R Z5021 u76 76) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2131,(R Z5829 u120 120),Z2131,Z2131⟩,⟨(R u127 Z3045 127),(R Z6907 u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z483,(R (R (R Z4260 u22 22) u86 86) u90 90),Z483,Z483⟩,⟨Z1390,(R Z5180 u120 120),Z1390,Z1390⟩,⟨Z2338,Z6135,Z2338,Z2338⟩,⟨Z3226,Z7095,Z3226,Z3226⟩⟩,⟨⟨Z712,(R Z4684 u120 120),Z712,Z712⟩,⟨(R Z1522 u22 22),(R (R Z5345 u22 22) u86 86),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2546 49),(R Z6538 u34 34),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R Z7228 u34 34),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,(R Z7538 u88 88),(R u65 Z126 65)⟩,⟨Z970,(R Z4914 u76 76),Z970,Z970⟩,⟨Z1938,Z5606,Z1938,Z1938⟩,⟨(R u49 Z2926 49),(R Z6798 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3988 u22 22) u86 86),(R Z7734 u34 34),(R u79 Z343 79)⟩,⟨(R Z1205 u22 22),(R Z5050 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2168,(R Z5866 u120 120),Z2168,Z2168⟩,⟨Z3110,Z6959,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4302 u22 22) u86 86) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1409,Z5215,Z1409,Z1409⟩,⟨Z2368,Z6211,Z2368,Z2368⟩,⟨(R u127 Z3249 127),Z7117,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4752 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5372 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6607,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3467,Z7277,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3747,(R Z7578 u34 34),(R (R Z191 u76 76) u100 100)⟩,⟨(R u116 Z1005 116),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2019,Z5737,Z2019,Z2019⟩,⟨Z2969,Z6828,Z2969,Z2969⟩⟩,⟨⟨Z383,(R Z4072 u76 76),(R Z7765 u34 34),Z383⟩,⟨Z1294,(R (R Z5077 u22 22) u86 86),Z1294,Z1294⟩,⟨(R u44 Z2191 44),Z6015,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3166 127),(R Z6999 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4400 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5289 u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6311 u34 34),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),Z7151,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1657 u88 88),(R (R Z5401 u22 22) u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2700,Z6719,Z2700,Z2700⟩,⟨Z3525,(R Z7353 u34 34),Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31433 ok31433)
