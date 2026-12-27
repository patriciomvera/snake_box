import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s9719 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 13872528070710259286072) (lf 122606687125542) (lf 9518817198302440800262)) (node (lf 1564815) (lf 3309929) (lf 127550328602644) (lf 1564815)) (node (lf 35738222026781) (lf 819740897712635932) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605853) (lf 13691846700) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 13892722831) (lf 8658034753) (lf 122610311200836) (lf 13892722831)) (node (lf 1368103) (lf 79167790317584) (lf 93465736577066) (lf 1368103)) (node (lf 11806492703664705601568) (lf 85770229448732) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 140752589668512) (lf 123153356161068) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 14429905047) (lf 3326229) (lf 93464394285064) (lf 14429905047)) (node (lf 59927477723179) (lf 1008889885857480728) (lf 7248248888) (lf 59927477723179)) (node (lf 1646790) (lf 13422297128) (lf 1646790) (lf 1646790)) (node (lf 66528037642281) (lf 13691224128) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 51131384569877) (lf 3178821) (lf 4026990604) (lf 51131384569877)) (node (lf 1107989974220062870) (lf 819738703118647320) (lf 127550597431384) (lf 1107989974220062870)) (node (lf 14631485651) (lf 95661806960684) (lf 14631485651) (lf 14631485651)) (node (lf 7449731119) (lf 14965735432) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1188963496839159814) (lf 16846250171) (lf 14965833778) (lf 1188963496839159814)) (node (lf 4362346525) (lf 3482023) (lf 765703199876530214) (lf 4362346525)) (node (lf 35738221912093) (lf 1008892084880769052) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101304989) (lf 13422755884) (lf 15101304989) (lf 15101304989))) (node (node (lf 10738606222) (lf 3187075) (lf 122610311200848) (lf 10738606222)) (node (lf 31338833174537) (lf 963849493148254224) (lf 891806191956049962) (lf 31338833174537)) (node (lf 680003) (lf 4295327784) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 109963377115190) (lf 7315726437) (lf 7315726437))) (node (node (lf 48932092846101) (lf 3309867) (lf 5906038792) (lf 48932092846101)) (node (lf 11142328850567594819598) (lf 783709901133545496) (lf 111056580591672) (lf 11142328850567594819598)) (node (lf 120410416455883) (lf 123158724870184) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957033582792) (lf 13691846776) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 14765236378) (lf 3162439) (lf 127550328602636) (lf 14765236378)) (node (lf 31339772715033) (lf 1008889885857677336) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106587207) (lf 100059853537324) (lf 48934106587207) (lf 48934106587207)) (node (lf 16040943791) (lf 122610311200776) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 5033271307) (lf 2056439) (lf 12818513976) (lf 5033271307)) (node (lf 6510092321) (lf 3449251) (lf 91266713321510) (lf 6510092321)) (node (lf 532543) (lf 837755300919853084) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 13691191340) (lf 1843423) (lf 1843423))) (node (node (lf 15944596496403) (lf 3260681) (lf 122610311331932) (lf 15944596496403)) (node (lf 1400875) (lf 8264843990133075312664) (lf 4563861554) (lf 1400875)) (node (lf 178127595151426) (lf 117653515894824) (lf 178127595151426) (lf 178127595151426)) (node (lf 7047274535) (lf 112162668806202) (lf 7047274535) (lf 7047274535))) (node (node (lf 10738671766) (lf 3424567) (lf 127550328864776) (lf 10738671766)) (node (lf 16174669969) (lf 112160386940952) (lf 127550328864824) (lf 16174669969)) (node (lf 1802445) (lf 13691191336) (lf 1802445) (lf 1802445)) (node (lf 7315742795) (lf 1008926176720978010) (lf 7315742795) (lf 7315742795))) (node (node (lf 1319063) (lf 3359063) (lf 108858899480588) (lf 1319063)) (node (lf 66524816023593) (lf 1008916277895102488) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769431) (lf 112162668757036) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248952553) (lf 122606686879764) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 1206988890464952330) (lf 8658067577) (lf 122610311200828) (lf 1206988890464952330)) (node (lf 10805780625) (lf 3383707) (lf 93462515351594) (lf 10805780625)) (node (lf 1564855) (lf 981894680399265820) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537184) (lf 113258019799084) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 3691192343) (lf 3326221) (lf 7247855624) (lf 3691192343)) (node (lf 12483674283) (lf 83567179005976) (lf 111055640952888) (lf 12483674283)) (node (lf 127008023060679) (lf 112161863352360) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 102262903865402) (lf 15638257831) (lf 15638257831))) (node (node (lf 1310873) (lf 3440961) (lf 91263223513100) (lf 1310873)) (node (lf 93696104730989123407757334) (lf 83570937135128) (lf 108858899480636) (lf 93696104730989123407757334)) (node (lf 53331750412305) (lf 123153356161064) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846250155) (lf 1008923977966157910) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269903) (lf 3490145) (lf 91266713174036) (lf 1269903)) (node (lf 137451705688234) (lf 1008918476918358040) (lf 137451705688234) (lf 137451705688234)) (node (lf 138003542139083) (lf 117653516058668) (lf 138003542139083) (lf 138003542139083)) (node (lf 8121147447) (lf 122609640030228) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 2617319431) (lf 13872496543862660726840) (lf 1004418176765280294) (lf 2617319431)) (node (lf 1826959) (lf 3244397) (lf 7248216084) (lf 1826959)) (node (lf 68723839311931) (lf 85766202294300) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 117661166649388) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 13892968591) (lf 8657838145) (lf 1004418178912763974) (lf 13892968591)) (node (lf 30239724216359) (lf 109960826814480) (lf 93464394432554) (lf 30239724216359)) (node (lf 11806492703664705568800) (lf 95660598984744) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 843877) (lf 123153624596524) (lf 843877) (lf 843877))) (node (node (lf 1253401) (lf 3424537) (lf 93465736462344) (lf 1253401)) (node (lf 59926403964941) (lf 1080947480969150488) (lf 5906137144) (lf 59926403964941)) (node (lf 15570903238) (lf 13690732584) (lf 15570903238) (lf 15570903238)) (node (lf 13282160193960349040680) (lf 113263389507662) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10738704538) (lf 3195205) (lf 4563861516) (lf 10738704538)) (node (lf 35737953558569) (lf 109961363849240) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 1008901980485435436) (lf 1810643) (lf 1810643)) (node (lf 16175194347) (lf 14965833736) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1188972292932182022) (lf 1056887) (lf 122610311200818) (lf 1188972292932182022)) (node (lf 6509830173) (lf 3252619) (lf 765703203366191142) (lf 6509830173)) (node (lf 68723839311917) (lf 85769960390684) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832738461) (lf 13422788652) (lf 14832738461) (lf 14832738461))) (node (node (lf 3422724115) (lf 3219847) (lf 122609640079442) (lf 3422724115)) (node (lf 57728185999399) (lf 702645107706527768) (lf 1044928579018358826) (lf 57728185999399)) (node (lf 21743837250) (lf 13422133288) (lf 21743837250) (lf 21743837250)) (node (lf 7047258181) (lf 100063611715638) (lf 7047258181) (lf 7047258181))) (node (node (lf 48932092846089) (lf 3359023) (lf 7248216072) (lf 48932092846089)) (node (lf 11745452199) (lf 819738698689380376) (lf 5906235448) (lf 11745452199)) (node (lf 129206509478091) (lf 13422755880) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638249672) (lf 13691846780) (lf 15638249672) (lf 15638249672))) (node (node (lf 14765260957) (lf 3211601) (lf 7248216076) (lf 14765260957)) (node (lf 66524279136297) (lf 83570937298968) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215052822) (lf 1008906378532012076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16040714415) (lf 14966161416) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 24740957888523) (lf 2056415) (lf 14965997624) (lf 24740957888523)) (node (lf 10805813401) (lf 3539321) (lf 91266713419814) (lf 10805813401)) (node (lf 516151) (lf 1008892084880932892) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 13691224108) (lf 1827035) (lf 1827035))) (node (node (lf 151734215417874) (lf 3293449) (lf 1342275592) (lf 151734215417874)) (node (lf 32438747504683) (lf 702645112806801432) (lf 127550328602674) (lf 32438747504683)) (node (lf 1630279) (lf 123151745122344) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 102262903406650) (lf 16040927463) (lf 16040927463))) (node (node (lf 10738671766) (lf 3473719) (lf 7248478216) (lf 10738671766)) (node (lf 1425552) (lf 927825091356885016) (lf 7248478264) (lf 1425552)) (node (lf 1695823) (lf 1008923970718318632) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 119860190216282) (lf 7315742763) (lf 7315742763))) (node (node (lf 1564833) (lf 3424599) (lf 127550328864780) (lf 1564833)) (node (lf 66524816023577) (lf 1080973871933161496) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332287348761) (lf 13422297132) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753663541480) (lf 14965735444) (lf 140753663541480) (lf 140753663541480)))) (node (node (node (lf 1206988891270258698) (lf 8658067553) (lf 122608834625604) (lf 1206988891270258698)) (node (lf 15100813457) (lf 684626311150501904) (lf 93463052222506) (lf 15100813457)) (node (lf 1564847) (lf 1008916278163537948) (lf 1564847) (lf 1564847)) (node (lf 106390194929471083827036192) (lf 1008923970718318636) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 5838675991) (lf 3178773) (lf 7247921160) (lf 5838675991)) (node (lf 15704899755) (lf 109961363652632) (lf 115454224334904) (lf 15704899755)) (node (lf 117661570236615) (lf 100059853537320) (lf 117661570236615) (lf 117661570236615)) (node (lf 16040911015) (lf 13691846720) (lf 16040911015) (lf 16040911015))) (node (node (lf 12550643867) (lf 3506497) (lf 91266713174028) (lf 12550643867)) (node (lf 104465886920854) (lf 83571205570584) (lf 7248478268) (lf 104465886920854)) (node (lf 1513271052884099088) (lf 123153624596520) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 15772246187) (lf 117661435363414) (lf 15772246187) (lf 15772246187))) (node (node (lf 1826971) (lf 3514795) (lf 93462246801428) (lf 1826971)) (node (lf 137451705688218) (lf 112160387563544) (lf 137451705688218) (lf 137451705688218)) (node (lf 1810525) (lf 123151745286188) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 14965997588) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 4764803079) (lf 113643749955258445145505848) (lf 1004423674323501094) (lf 4764803079)) (node (lf 8191210140627507527822) (lf 3342701) (lf 5906235412) (lf 8191210140627507527822)) (node (lf 33539064438813) (lf 109961632120860) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853197) (lf 123158724870188) (lf 14832853197) (lf 14832853197))) (node (node (lf 1187857) (lf 17248952545) (lf 1004423676470984774) (lf 1187857)) (node (lf 15436464295) (lf 112159850070032) (lf 1044928579018129450) (lf 15436464295)) (node (lf 565315) (lf 100059182366760) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 8322482220) (lf 1925351) (lf 1925351))) (node (node (lf 31337759285257) (lf 3490073) (lf 4026990600) (lf 31337759285257)) (node (lf 59927477723149) (lf 83570937102360) (lf 7248314424) (lf 59927477723149)) (node (lf 15570903238) (lf 8053588008) (lf 15570903238) (lf 15570903238)) (node (lf 132506789404873) (lf 117661436018774) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 120957017759898) (lf 3227973) (lf 108856349229068) (lf 120957017759898)) (node (lf 35737953558553) (lf 112160387104792) (lf 35737953558553) (lf 35737953558553)) (node (lf 1802450) (lf 95665565057068) (lf 1802450) (lf 1802450)) (node (lf 16175194319) (lf 122609640030216) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1188972293469052934) (lf 2105595) (lf 14965833784) (lf 1188972293469052934)) (node (lf 4362346521) (lf 3375481) (lf 91263492096038) (lf 4362346521)) (node (lf 68723839311901) (lf 837755296893321244) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 113263388508204) (lf 794719) (lf 794719))) (node (node (lf 5570207763) (lf 3178761) (lf 122609640243282) (lf 5570207763)) (node (lf 57727112241161) (lf 702645109048705048) (lf 93465736839210) (lf 57727112241161)) (node (lf 178127595151426) (lf 13690568744) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315693637) (lf 112163609296950) (lf 7315693637) (lf 7315693637))) (node (node (lf 84628054252200188107210772) (lf 3457327) (lf 7248248840) (lf 84628054252200188107210772)) (node (lf 11745452175) (lf 83567179038744) (lf 7248412728) (lf 11745452175)) (node (lf 128657491869899) (lf 113263388508200) (lf 128657491869899) (lf 128657491869899)) (node (lf 16108036296) (lf 1008923977697722454) (lf 16108036296) (lf 16108036296))) (node (node (lf 86441664369572614215221262) (lf 3244369) (lf 5906071564) (lf 86441664369572614215221262)) (node (lf 66524279136281) (lf 112163609051160) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116164807) (lf 100063611633708) (lf 135804116164807) (lf 135804116164807)) (node (lf 1974385) (lf 122609640030220) (lf 1974385) (lf 1974385)))) (node (node (node (lf 24740957921293) (lf 2023663) (lf 14966161464) (lf 24740957921293)) (node (lf 10805813393) (lf 3187075) (lf 91266713518118) (lf 10805813393)) (node (lf 516143) (lf 85770228989980) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 1008919572671741996) (lf 1827031) (lf 1827031))) (node (node (lf 151734483853330) (lf 3326217) (lf 3758194696) (lf 151734483853330)) (node (lf 90068884532266470469812234) (lf 83565836828696) (lf 7248216114) (lf 90068884532266470469812234)) (node (lf 12027736550504384708614) (lf 8053424168) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 112163609329722) (lf 16577798375) (lf 16577798375))) (node (node (lf 1253526) (lf 3350935) (lf 3758260236) (lf 1253526)) (node (lf 1966254) (lf 963853888912719896) (lf 127550597431352) (lf 1966254)) (node (lf 1071978770998050958) (lf 117655797940264) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943819) (lf 123158725066848) (lf 16040943819) (lf 16040943819))) (node (node (lf 1826977) (lf 3318163) (lf 7248478220) (lf 1826977)) (node (lf 66524279021593) (lf 109961364307992) (lf 66524279021593) (lf 66524279021593)) (node (lf 66526426882073) (lf 13690732588) (lf 66526426882073) (lf 66526426882073)) (node (lf 7718199347) (lf 14965833748) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 5301985295) (lf 8658067521) (lf 122609640030276) (lf 5301985295)) (node (lf 352291) (lf 7895891089861657165840) (lf 891806189405798442) (lf 352291)) (node (lf 11806492703664705601592) (lf 109961632776220) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140752589668572) (lf 117655797940268) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 12282175639) (lf 3195157) (lf 91265370996744) (lf 12282175639)) (node (lf 15704998059) (lf 112160386908184) (lf 5906071608) (lf 15704998059)) (node (lf 126457663258823) (lf 109963377033256) (lf 126457663258823) (lf 126457663258823)) (node (lf 15503777959) (lf 13422755904) (lf 15503777959) (lf 15503777959))) (node (node (lf 33537051025429) (lf 3522881) (lf 93462246801420) (lf 33537051025429)) (node (lf 135252682399910) (lf 819738699360550936) (lf 127550597431356) (lf 135252682399910)) (node (lf 1513271053890756624) (lf 131949449314344) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 68727060930605) (lf 123158993502304) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237135) (lf 3539297) (lf 4026990612) (lf 1237135)) (node (lf 1126004372998013082) (lf 963853891194765336) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725987057755) (lf 8053588012) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577781943) (lf 122610311200788) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 22541666230281) (lf 13872528070709319761976) (lf 1004423674591936554) (lf 22541666230281)) (node (lf 2214830105) (lf 3285391) (lf 7248478228) (lf 2214830105)) (node (lf 68723570860077) (lf 963856087935975452) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305037) (lf 131954818023468) (lf 15101305037) (lf 15101305037))) (node (node (lf 44531361882121) (lf 3162371) (lf 1004423676739420234) (lf 44531361882121)) (node (lf 15436529831) (lf 112163608985616) (lf 93465736675370) (lf 15436529831)) (node (lf 581699) (lf 102258474057768) (lf 581699) (lf 581699)) (node (lf 1917158) (lf 112163609231406) (lf 1917158) (lf 1917158))) (node (node (lf 48929945329673) (lf 3522847) (lf 4563861512) (lf 48929945329673)) (node (lf 11142328850567594852366) (lf 83571205537816) (lf 108858899480632) (lf 11142328850567594852366)) (node (lf 1900745) (lf 13691846696) (lf 1900745) (lf 1900745)) (node (lf 16108036326) (lf 123158994157664) (lf 16108036326) (lf 16108036326))) (node (node (lf 120957017759898) (lf 3342661) (lf 5906038796) (lf 120957017759898)) (node (lf 66524816023607) (lf 963853888912883736) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761367) (lf 95665833492524) (lf 1761367) (lf 1761367)) (node (lf 16175194287) (lf 14965997576) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 2885787659) (lf 2105591) (lf 122609640030264) (lf 2885787659)) (node (lf 6509830169) (lf 3424633) (lf 91265371144230) (lf 6509830169)) (node (lf 68723570745373) (lf 837755300651417628) (lf 68723570745373) (lf 68723570745373)) (node (lf 778327) (lf 123158993305644) (lf 778327) (lf 778327))) (node (node (lf 5570453523) (lf 3211529) (lf 14966161496) (lf 5570453523)) (node (lf 57728185999369) (lf 7895909108658213191704) (lf 1044928579286925354) (lf 57728185999369)) (node (lf 178127595151426) (lf 113254932512808) (lf 178127595151426) (lf 178127595151426)) (node (lf 7047274567) (lf 109963377573942) (lf 7047274567) (lf 7047274567))) (node (node (lf 84628054252200188107210760) (lf 3359031) (lf 5906235400) (lf 84628054252200188107210760)) (node (lf 8781505959233624260750) (lf 109961363685400) (lf 115455969345592) (lf 8781505959233624260750)) (node (lf 1679562) (lf 123158993305640) (lf 1679562) (lf 1679562)) (node (lf 1925227) (lf 117661166927958) (lf 1925227) (lf 1925227))) (node (node (lf 1319067) (lf 3162451) (lf 7248314380) (lf 1319067)) (node (lf 35737953443865) (lf 963880281621315608) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108007568553853078) (lf 100063880069164) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16175194345) (lf 122610311200780) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1206980094371930122) (lf 9445859000902036996286) (lf 122609640030268) (lf 1206980094371930122)) (node (lf 15100813469) (lf 3219847) (lf 1044926379995103270) (lf 15100813469)) (node (lf 1564859) (lf 112163609083932) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 113257751363628) (lf 1827023) (lf 1827023))) (node (node (lf 151734483877909) (lf 3293453) (lf 5905678344) (lf 151734483877909)) (node (lf 129205167055019) (lf 819738698689347608) (lf 4563894328) (lf 129205167055019)) (node (lf 118211393167559) (lf 8321859624) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257863) (lf 112162669297722) (lf 15638257863) (lf 15638257863))) (node (node (lf 10738671766) (lf 3375425) (lf 5905743884) (lf 10738671766)) (node (lf 1966224) (lf 1008889885857513496) (lf 7248314428) (lf 1966224)) (node (lf 1071978770998018190) (lf 1080987063388209192) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846250187) (lf 123158725099616) (lf 16846250187) (lf 16846250187))) (node (node (lf 1269911) (lf 3440993) (lf 127550597431308) (lf 1269911)) (node (lf 33539064487979) (lf 963882480644571160) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526963769369) (lf 113254932676652) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147479) (lf 122608834625556) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 11745239183) (lf 8658034785) (lf 14965997636) (lf 11745239183)) (node (lf 417827) (lf 684626316250775568) (lf 93464394399786) (lf 417827)) (node (lf 96718788228421268288241696) (lf 963856090218020892) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564941984) (lf 117656066375724) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14429659287) (lf 3277077) (lf 93462246801416) (lf 14429659287)) (node (lf 33538124898317) (lf 963853888912687128) (lf 127550328635448) (lf 33538124898317)) (node (lf 126458200178887) (lf 100063611633704) (lf 126458200178887) (lf 126458200178887)) (node (lf 1908841) (lf 13691191360) (lf 1908841) (lf 1908841))) (node (node (lf 33537050976269) (lf 3547567) (lf 93464394285068) (lf 33537050976269)) (node (lf 135252682399894) (lf 900819991233216536) (lf 127550328864836) (lf 135252682399894)) (node (lf 12470512451469747699730) (lf 8322482216) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13429734148749317144620) (lf 14965440520) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1826967) (lf 3211625) (lf 4563861524) (lf 1826967)) (node (lf 35738222026797) (lf 85764860084252) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555816989) (lf 8322023468) (lf 53332555816989) (lf 53332555816989)) (node (lf 16577650871) (lf 14966161428) (lf 16577650871) (lf 16577650871))))))
set_option maxRecDepth 524288 in
private def p9719 : Prog := (q (q (ReplayFast.packedGroup 6 0x101c1498426857f016421842af832a065c0018005055d0a9e015840a84d3052c0d341e583ca09a208bc021022d097e06580a483f704dc0da416f83f605ba12ec2ed054e001c1a34227844e09920dec01d04bd02162098411010905d60fb8175040902d601d8175016901060ff8040814b06f40524255857e095407580f1075109561d780e30779091e123825504b90af615e82e505ee0efa172c0f101ea0b920ccc21f03310be6272813085ef03bc17d42c586b20d4c0ba82c08037017c00d42bf86820d2c073833c85770d041a580f3057509d613a82c502e20afa13ac17704e90bc619482b501e60cd2177c445091a02b425f42bd857a0d44079834285d703c40758368837706ec05242e9891e13440568448849309241e442d586960d240bb82ba840f06a40d684de811302241034289872205dc16842078512081a101c22104060442158c04708f9094e038807d005109260bb82ec84330e140bb82ce81130a240468089056104060808103021a0c3a080c32102020ee2101c249040504d610c8177026909361268252833702440cd411f83f2039c08f4285889e0a14265411f8442047a144c0910116023c1564285808a1212105c2850511081e1748087062501e603c80fc8407081c1058202851b0434184427582e60d520b5c187033902d60fb816a8017001400580b480830104070425584aa091a119c221011a08ca08fc11f0492081212ec2d702e20b5212ac17702ea0e6a123c2d9074205cc1ce42338072091c08f400b8466002a104c1f9040902f605e814e8387070c098401b818a006a07cc20901f106d6010825c836707fc13a4193836606d410b404d811a01320b2c27d04aa0462094c169025105860ca819302f605840b2424f849e0a3215bc195032e0ada148c02d05210b86117823c85bb06540cb84030572108a0c8c091044604442748190856f100415c841a855f101415c8424802f08e400b421b8076023c0b9821b05ba0662115c02d04560162149c193032e09be0ed814c848b04ac115c29304cd067e00e8244818f088c0cf801d03c2031a0e1c22b038501be037826e853f08540f9429d80220062149c12d0065092612a8292846f074c0ef41af801608cc0e140b5835e070a00dc0b5049208dc00d4299826213b400540ed81da03cc1b44297800a003214ac005008a00320c5c00f0031059e0b383d903160bda0b3c16707b605c40ba82f881ef012c006401b801e006a05ac0f703a602d20fac1af02270014089412983ea00bc0944291809200ca123c24704ad019e04a80668517000c00684ed025503662258047090500e6076803903f20362144c2f1055e0f32142c27b079e05dc177427b82e205cc17a41eb83ee08020c5c17707b5016e02d806280cb062c032402383d6008c08b40c789d6031a13ac04102dd08ae1158262809f013c08841578136055a04bc225033901ae04b822500d509ce11c8284848b0784063404f848a013a0f3c1e703e509c60dc80a484df01e4014414980420522136c00104c10916122825a84bf0784064425d83ca045a0afc21b026b060c0cc4127824a13c207cc11b01f1048e14f829c8223044409140c7822a031a089c1270269036608980d881930454064411f8222047a08ec111023904a6094815e80db097c036425584be0972122c27b048908e612a8238846b095411a423784ea08da126c289049909ae1488272849f0a6413842478532093a113c28b04d9068614b826a80030a54000418f852a09ba036c24700d90006113800082d7063c0b54199831a06620c8c091056d055e0c881a08233088c0cf40cf8236033a08bc19702ad037608c80dc81c3046407040fd822e03f20b7c19502dd036e08c80da81bf046406f414983ca05220cec19103390b7e08c83dc85bb013413b82438522090a128c29104a1033606680ba857306f409f42b7831a088c0cc4281856e0a0415d80e506790a060778280856f0b8c1d480e90681029e0dc80a681f302dc07c419b831a066a159c1b903950a3e148828e853f0a7c15982b901ce0ada159c0f301da0cea14fc0f501d603c416e42418372071a097c12500660904097429d853e0a72154c1db034d03ee08b80fa853f0a7c07780e5067d0a7e1a280e907550a7617082c501c60baa140c2df01c60b8a119c28104ea08ca02bc09900ad02f60ed80bc816b027400780b4834308940d040158552061c00a829f053a05c417842a985da0f140ba83c8802b0abc00a81770799005618f839d002a0aa2157c17502e60f5214ec2af053a005416a429f85660a7c00a82d888ab115c025804708a9115e233804508ad11ee21f847b008e127a03bc06f00ee015a279c1f103de085a120c267025b0954120412184360444048810b0241016609281ad0259015602a807100b113c609684ef801213b61178262833f04440cf44eb84ae092e14c824a807f00fc02b4155832e008c0aa44e984b609e613d8278833f02440914189822e08240f1821680d706440c4819e80d301a4037806a845f0a5c11741d183a21322143c467050e127a273c1d103bd04c6092813089cb0994141c28b05050f760ff804101bd0a1e06184d2847f0a1c11f427f832206820aac1eb02a909a60cb8154845308a4134422b845609fa0a4c193029205521edc2fb07ba05cc1ed44e3807a015a095c1250255) (q (ReplayFast.packedGroup 6 0x16608c82570496011c0bb80590591011e1b2836d0146011a01dc03b011e0634068800506c204540288087024e09dc13e805d04d601b405a801d026606d41bb409b851a0e8a027c307021a0e7a01ac221043a0e92016c02d01a200141d0836305ae0e6c0278221011a07dc088825904ae09ac147824b016a00d409981bd036a0e52027c3a105ae0e6c110808d0076013a037c2db021a0aaa033c06f00cd01ce1c5810d060901661698009059501460288005066a01640df81ef01360ad405280990652055c1998091023e027202cc00500a2051c195405180a2034400281ed00ca130425b81ad00b20994141823709ce126403984b8816700140ab804281630b3c1c281730705029604c800502ae0ccc0b8803f0661027627183248137001419a8329044203cc08e825904ae0a3c125832b000a0cd419480f3044205d419880d10646055c07b8333065e05dc0de81f901420104192408385d60df4071836c80ff06b40f2406580ca0df407782d880cb03c407a82cc808f0d940de8396808708641c44031849a06f2010c02106e606441c2402d800a055c123402981fe0b8c07882f48043060403f831d02fe0f4a007c09b0051002e04a806f00c9002605181bc800b0144005800f001200840688005014a00b406e8122805b042c235400f80a2094c004802101a2001405280e1001d0086107829e801f002c091800e802f069405d400b8012051c0688073029e00840588005014a002c09d809b012a026402082bd018e0eec17683a707920c5c1d6810901460392007c10b020d002e014813d034a0332002c009006207cc0f180d103da011c05d800508e212a405f84d8800b02ec01281bb0106001422d846f001610e2002c0b3000a06ac25380bf09ad00160028043092a124c245802d026202740078267024a005c23c40b3888602fc226408388ee12bc05f84dc808f002401881f303c603440f68143037602ec0238253042a03840418106808f094c06180c5094a06a410a802501c2011c041c0570501011e07d80430911002e056800a808702b404140318012083c0f6804704a6050c01880fd098d00c612980250085005e01880168087050c06f8255089611ac26a84c5099a00140d58131005a09841318043045206840fa815d04f6134a023c00901a206d4107820d044a094c0378143016601cc02380fd08ca030c24e404780de02cc039814304a6011c07e8106808f01cc0a18253004a03f4061843f008e001423d813481fb037c12a40b38286053c1d383c70786041405880b301fa0ed2083c45d01821182082c3a707760f2c0cf84eb024103fe07a80ef07790026068827100a2002412980da8173041407f830d020e0c52004c0d104e202e401281230012011e26284630186126a004c28701f600242418491008e04ac00184ee801301641338235021e030c22c81010011043e244847b0013000c00440fb887e112c06184348173034405c80bb00de076407d405181320142063c343069e0d3406383388217042c06280bf0941042e26080c3093103fe07f810b062100ce01983b1020e0f02082c109021e04141d94113813e037a080c113020104a60db816e80c7018c0d341278306086a022c04508760124229411388aa10cc02484368203115421a409f83fa069a029c1d700a5002e0d5800a808b012c02284868127111415884bc810b06b40ad81308107000c0d881ae8103075c0a6407f830605f418c407b8552053a000c001032501d600084f280c700040c440538002085a016c027024d00360a081b7038d00060b0800102c600341f083df07c60f941f3802d044e06b41f5400d82c200040b1808300fe01d403d800d081e103404283f3012600b409781ad082900360b0800100ea01fc0298163042601ec00683f9083a10ac022809f01020b7414a83ed082e018c02f82ad01f603c4080409f82c200040b1823504ce08cc098400d8252027c00180a902260fec0f4802d0019044e0408231046a08fc1338291026206b41ff409f825206540cb8201013e063c116823507e208a413382b902620fdc0d18169022508061fd81e9005a0804097409f80ea01fc0298129032a065c025818f07e20ae41fb809f02d20bf40ca80f105cd063e016823882530fd420f8291047608f40c7822f01020adc0948408849f051c105423980920912119c1ad085908060d6842e83d3020c03f807500f602141f3804507f5024e023804907c101de049807700c50496092826d026104d60d68126810f021c09a40e581ca08ca028c25300a105ae112816a819f07a406741998116060c0cc41f9843e08220cdc175049e02d2026c173009906061eb831b03020f420b2c22302c9039e0fc80e7040105960b2819a809b00ec0264227809204ba102c1ad0186079617c81de82b7089c0ad41db85120e3a0e1c275058904e609c81a6831705dc161411b835606c40e140218042079208bc32b0546001c16740f7826e045a04fc04b052d020600180a901ed01ce0ed80ba806b02a40568204806700cc1c9810306e100ce08580ff076d00660d281c6802706cc052804080230204039811b0052034a000c42908420fbc1f480270032099c096823900220ff41538001002600d200cc2bf0841000609282a70816106404f805f006a08ec00082af07d1003601982e10019004600c818b0022) (ReplayFast.packedGroup 5 0x142000c019006607c400881c5036e000400b8023009e017e12483c6806700440e581a70282076403d807502da011c07c80330246016602d84c10976024c115847c8097032c023404581b601f40678046803301240258123003100ae12980d680330124022801900b6017c02c8481005612ca02fc05b00ba00dc0a2405d835606b426a403780a204c4133812d04be014c01b80c505dd00ae0158244806f120c260805f006d016e23184b7018a131202cc2f303820bd2029c469086a02b422c40518216041c235404b85be093a024c00d03990116080802d808a031404940198032051c16a40198092070c16a8019005a048a024c04900b6014c16381dd0896131414582410921012602d805302ee0144025804900b20d7a028c05b02ee0144029405b85820d5c1ad81dd008b011406c405983ba10ea02bc4cb03da054c04284c280a301441af405383160d72028c1dd01b1011e02380d2809f05440a78179010101360318211013e02dc03c80ce808f001406a403f839e069a01ec0ed01d20db201dc32b071207041c3403983aa014a01ac1fd03fe027c0a5813e806300a415d402d827206ca010c1d3040900761c782a506ea0e340ac816480270194178400b830a0542004c00903a2134a004c4c308ce134c26481ad03be09cc14e4005800a002419b800500120ca4028810d02060bfc193809500b500260ab800b000a0dfc002800b06f60df410f8013001201dc0108303037e022c0af8277051e007401e805680430014005814706e500761be808304120da2009c00500160dec004809906fa05c401f83788017008400e81bf00a20014005809b00260244078820280430024002805100ee026404d801302e200fc027401d80a20014005814700e5004e185810d0749002e03b8009800a002c1b98157003a022400580b3000a019402880d1006a004c088825904ae0a3c1258009001602cc002806507020524010401d801602cc0028065070a06440bd8066802701bc077809b0232096c13c80b10716057c182400b82ae0014032801306fa0b341bd800b06060dfc0bb80d1000a0d840cc803b04ee0de412882df003a00e41b4400b8026002a00ec0a1014601041b4400b800a002c1ba40138062007402c800500ca046412b824b04b20a3c121819104460144068806f005a013c0fd80098026011c0268367073200241b7404d821a039c180402d8446013403081eb06150076002806501a20e841b182d7005a088404681fb02220e5412b81e1003a092c06480a1014601041b54059800a01940c8817b00d100c6002806501a2091c00981fb00b20e841b182d706d60e5405180310071))) (q (q (ReplayFast.packedGroup 4 0x3405881c9036e00ac0b7400d801a000e000801103da07c402181c5034e004c0e780430282091c0ed814f00f600e40b6800301b213142678483096a00bc122400380fe126c25b847f08c6006c25840018002000c0258027050d000e00080170032008c0128003004f005c01840038892134c261848f0006081c14c40198052012c00c8287015e00cc013402985d200b4014843c8063051c0184017802e0122011c0d7002f000400b804b004500ce23980c3095500b605580a908a100a605780a9092d005e00b8001005207b40188449091e134426180ad023500a600b8146804f13840578452802f000400b804b0372029c15982710032050416f82b902aa009c13482bc804f132c23384d3004e015a00bc001002e00c400540178002005c011c023005212b405f84da8053031406184a28047117c23a80c108d9006622984370186110200bc001001607140f8804702460af402680bc8017119c26980c50979000600c82d50052000402580508003006410580410246006416a804700be0004028800b029e09bc00b8022803300040a3401780b6014c02e802d006d000600c801103e200040dc80a7056609c40a082df057205540d38039006a059a000c0190002082c00b81c5034e01440228122802f082c0e2807b02cd000602080010246) (ReplayFast.packedGroup 3 0x10d2001c0f901720af402c400180aa002400280030002004c0a3803b09a100160048005000600040098449028e045a004c0010006051c02140038012073400180010012001408b8013089100260a081b7038e05040db8133000606fc0008009026e00441428017066a0ccc198821f0019005e0a981ed0026112426984c3000e0212008c2d104d2053a004c005028206dc0018001027e00440048333056a0a84197815905090046002801103fe01d4009804f0039002600281ed0002005c080803d0892134c261800700420024154849e802f0b5c16c829b05a60b2c0ac80eb0995003615a83350026066a001c0010006)) (q (ReplayFast.packedGroup 2 0x50402a8047036e004c00480d703da05ac15282d1065a001c223844b007e01fa001c0550006002e00080470013007c00740038002000c03580d68007000c00080d7000b011c11281e68007035c0008225008e06740c3816300060af40054003800208940ce827f00e2000c0d38113038a04a4091801504ba) (ReplayFast.packedGroup 0 0x400580d6800300040028007000600040e68097030e0e02003c0030002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9719 : (runProg 5 (evenMask 217) (s9719,get4 s9719 0) p9719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u114 114)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u90 (R u82 Z1323 82) 90) 122)
  have u92 := (R u122 (R u90 (R u82 Z1329 82) 90) 122)
  have u94 := (R u122 (R u90 (R u82 Z1332 82) 90) 122)
  have u121 := (R u122 (R u106 (R u90 Z3001 90) 106) 122)
  have u124 := (R u122 (R u106 (R u90 Z3007 90) 106) 122)
  have u126 := (R u122 (R u106 (R u90 Z3010 90) 106) 122)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s9719 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3094 u58 58),(R Z6256 u98 98),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z754 79),Z3799,(R (R Z7115 u74 74) u92 92),(R u79 Z754 79)⟩,⟨Z1503,(R Z5075 u86 86),Z1503,Z1503⟩,⟨Z2358,(R (R (R Z5373 u36 36) u38 38) u86 86),Z2358,Z2358⟩⟩,⟨⟨(R u79 Z335 79),(R u63 Z3271 63),(R Z6556 u98 98),(R u79 Z335 79)⟩,⟨Z917,(R (R Z4768 u84 84) u86 86),(R (R Z7432 u92 92) u118 118),Z917⟩,⟨(R Z1630 u24 24),(R (R Z5192 u124 124) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z5413 u86 86) u124 124),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z3420,(R (R Z6788 u68 68) u108 108),(R u79 Z557 79)⟩,⟨Z1085,(R Z4933 u84 84),(R (R (R Z7641 u92 92) u94 94) u118 118),Z1085⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R Z5258 u36 36) u84 84) u96 96),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2665,(R (R (R Z5724 u38 38) u96 96) u126 126),Z2665,Z2665⟩⟩,⟨⟨Z690,Z3632,(R (R (R Z6971 u70 70) u92 92) u94 94),Z690⟩,⟨(R Z1392 u92 92),(R Z4989 u124 124),(R (R Z7846 u108 108) u118 118),(R Z1392 u92 92)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z5316 u86 86) u96 96),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u63 Z2826 63),(R (R Z5984 u68 68) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u36 36),(R u127 Z3165 127),(R (R Z6412 u89 89) u98 98),(R (R Z163 u2 2) u36 36)⟩,⟨(R u15 Z761 15),Z3830,(R Z7295 u92 92),(R u15 Z761 15)⟩,⟨Z1514,(R Z5084 u86 86),Z1514,Z1514⟩,⟨(R u106 Z2387 106),(R (R (R Z5380 u36 36) u86 86) u124 124),(R u106 Z2387 106),(R u106 Z2387 106)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z3318,(R Z6640 u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z978,(R Z4892 u124 124),(R Z7459 u118 118),Z978⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),(R (R Z5598 u36 36) u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z581,Z3524,(R (R (R Z6824 u68 68) u92 92) u108 108),Z581⟩,⟨(R Z1154 u24 24),(R Z4937 u86 86),(R (R Z7662 u92 92) u108 108),(R Z1154 u24 24)⟩,⟨Z1899,(R (R Z5273 u36 36) u84 84),Z1899,Z1899⟩,⟨(R (R Z2696 u84 84) u114 114),(R (R (R Z5759 u36 36) u38 38) u124 124),(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z3642,(R (R Z6979 u70 70) u92 92),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨Z1402,(R Z5008 u96 96),Z1402,Z1402⟩,⟨Z2191,(R (R Z5341 u86 86) u96 96),Z2191,Z2191⟩,⟨(R u127 Z2847 127),(R Z6016 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R u127 Z3253 127),(R (R Z6474 u92 92) u108 108),(R u1 Z201 1)⟩,⟨(R u15 Z768 15),Z3861,(R (R Z7341 u92 92) u118 118),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5137 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z5388 u38 38) u86 86) u124 124),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z460,Z3355,(R Z6696 u118 118),Z460⟩,⟨Z1023,Z4917,(R (R (R Z7568 u89 89) u92 92) u98 98),Z1023⟩,⟨(R (R (R Z1737 u2 2) u38 38) u42 42),(R (R Z5202 u84 84) u86 86),(R (R (R Z1737 u2 2) u38 38) u42 42),(R (R (R Z1737 u2 2) u38 38) u42 42)⟩,⟨(R u49 Z2598 49),(R (R Z5654 u38 38) u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z3575,(R (R Z6875 u68 68) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R u88 Z1218 88),(R (R Z4943 u38 38) u86 86),(R (R Z7679 u92 92) u108 108),(R u88 Z1218 88)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R Z5283 u38 38) u84 84) u124 124),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2706 49),(R Z5779 u36 36),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z743 79),Z3716,(R (R Z7007 u70 70) u118 118),(R u79 Z743 79)⟩,⟨Z1412,(R Z5017 u36 36),Z1412,Z1412⟩,⟨Z2248,(R (R Z5354 u38 38) u86 86),Z2248,Z2248⟩,⟨(R u88 Z2903 88),(R Z6108 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),(R u63 Z3265 63),(R Z6520 u94 94),(R (R Z270 u2 2) u38 38)⟩,⟨(R u79 Z789 79),Z3881,(R (R Z7423 u92 92) u94 94),(R u79 Z789 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5152 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2477,(R (R Z5396 u86 86) u126 126),Z2477,Z2477⟩⟩,⟨⟨(R u15 Z518 15),Z3380,(R (R (R Z6729 u68 68) u70 70) u118 118),(R u15 Z518 15)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R Z4926 u84 84) u96 96),(R (R Z7635 u92 92) u94 94),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,⟨Z1799,(R (R Z5213 u38 38) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2624 113),(R (R Z5707 u124 124) u126 126),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u92 92) u108 108),Z3616,(R (R Z6920 u70 70) u92 92),(R (R (R (R Z617 u68 68) u74 74) u92 92) u108 108)⟩,⟨Z1366,(R (R Z4950 u86 86) u124 124),(R (R Z7703 u94 94) u118 118),Z1366⟩,⟨Z2039,(R (R Z5308 u84 84) u124 124),Z2039,Z2039⟩,⟨(R u113 Z2744 113),(R Z5803 u38 38),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z748 79),Z3762,(R (R Z7066 u74 74) u118 118),(R u79 Z748 79)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z5025 u38 38),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2329,(R (R Z5367 u86 86) u96 96),Z2329,Z2329⟩,⟨(R u63 Z3025 63),(R Z6148 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3095 u58 58),Z6272,(R u1 Z91 1)⟩,⟨(R u79 Z755 79),Z3813,(R (R (R Z7116 u74 74) u92 92) u118 118),(R u79 Z755 79)⟩,⟨Z1504,(R (R Z5077 u86 86) u96 96),Z1504,Z1504⟩,⟨Z2364,(R (R Z5376 u36 36) u86 86),Z2364,Z2364⟩⟩,⟨⟨(R u79 Z346 79),(R u63 Z3274 63),Z6580,(R u79 Z346 79)⟩,⟨Z922,(R (R Z4789 u36 36) u86 86),(R (R Z7439 u94 94) u108 108),Z922⟩,⟨(R Z1631 u24 24),(R (R Z5193 u84 84) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2509 49),(R (R Z5414 u86 86) u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z565,Z3434,(R (R Z6791 u68 68) u118 118),Z565⟩,⟨Z1086,(R Z4934 u84 84),(R (R (R Z7647 u92 92) u98 98) u108 108),Z1086⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z5259 u38 38) u84 84) u96 96),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R Z2670 u36 36),(R (R Z5753 u36 36) u38 38),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z3633,(R (R (R Z6972 u70 70) u92 92) u98 98),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨Z1399,(R (R Z5002 u36 36) u96 96),Z1399,Z1399⟩,⟨(R u122 (R u106 Z2168 106) 122),(R Z5323 u86 86),(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,⟨(R u127 Z2834 127),(R (R Z5992 u68 68) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u36 36),(R u63 Z3233 63),(R Z6436 u89 89),(R (R Z164 u2 2) u36 36)⟩,⟨(R u15 Z762 15),Z3854,(R Z7305 u118 118),(R u15 Z762 15)⟩,⟨Z1515,(R (R Z5086 u86 86) u124 124),Z1515,Z1515⟩,⟨(R u106 Z2392 106),(R (R (R Z5381 u36 36) u86 86) u126 126),(R u106 Z2392 106),(R u106 Z2392 106)⟩⟩,⟨⟨(R u1 Z414 1),Z3320,(R Z6656 u108 108),(R u1 Z414 1)⟩,⟨Z979,(R Z4905 u86 86),(R Z7480 u108 108),Z979⟩,⟨(R (R (R (R Z1734 u2 2) u36 36) u38 38) u42 42),(R (R (R Z5198 u36 36) u84 84) u86 86),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2544 49),(R (R Z5606 u96 96) u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z585,Z3536,(R (R (R Z6827 u68 68) u92 92) u118 118),Z585⟩,⟨(R u88 Z1156 88),(R Z4939 u86 86),(R (R (R Z7668 u92 92) u104 104) u108 108),(R u88 Z1156 88)⟩,⟨Z1900,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1900,Z1900⟩,⟨(R (R (R Z2697 u84 84) u114 114) u124 124),(R (R (R Z5760 u36 36) u38 38) u126 126),(R (R (R Z2697 u84 84) u114 114) u124 124),(R (R (R Z2697 u84 84) u114 114) u124 124)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),Z3690,(R (R (R Z6980 u70 70) u92 92) u118 118),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨Z1403,(R (R Z5010 u96 96) u124 124),Z1403,Z1403⟩,⟨Z2214,(R Z5348 u86 86),Z2214,Z2214⟩,⟨(R u127 Z2852 127),(R (R Z6024 u68 68) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩⟩,⟨⟨⟨Z255,(R u127 Z3255 127),(R (R Z6476 u92 92) u108 108),Z255⟩,⟨(R u79 Z785 79),Z3864,(R (R Z7360 u98 98) u118 118),(R u79 Z785 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5144 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5389 u38 38) u86 86) u126 126),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),Z3357,(R (R (R Z6713 u68 68) u70 70) u74 74),(R (R (R Z483 u2 2) u26 26) u42 42)⟩,⟨Z1025,(R Z4919 u124 124),(R (R Z7575 u89 89) u92 92),Z1025⟩,⟨Z1765,(R (R Z5204 u84 84) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R (R Z5662 u96 96) u126 126),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z3577,(R (R (R Z6876 u68 68) u108 108) u118 118),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4944 u86 86),(R (R (R Z7680 u92 92) u108 108) u118 118),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1977,(R Z5299 u84 84),Z1977,Z1977⟩,⟨(R u49 Z2707 49),(R (R Z5782 u36 36) u126 126),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z745 79),Z3719,(R (R Z7028 u70 70) u108 108),(R u79 Z745 79)⟩,⟨Z1413,(R Z5018 u36 36),Z1413,Z1413⟩,⟨Z2249,(R (R (R Z5363 u36 36) u86 86) u96 96),Z2249,Z2249⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6124 u74 74) u92 92),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R u63 Z3267 63),(R Z6536 u98 98),(R (R Z272 u2 2) u38 38)⟩,⟨(R u79 Z793 79),(R Z4735 u86 86),(R (R Z7424 u92 92) u98 98),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5153 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2479,(R Z5404 u86 86),Z2479,Z2479⟩⟩,⟨⟨(R u15 Z519 15),Z3412,(R (R (R Z6746 u68 68) u74 74) u118 118),(R u15 Z519 15)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R Z4927 u36 36) u84 84),(R (R Z7637 u92 92) u94 94),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z5236 u84 84) u96 96),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2633 113),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3618,(R (R Z6930 u70 70) u118 118),(R u79 Z647 79)⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z4951 u86 86) u126 126),(R (R (R Z7725 u94 94) u108 108) u118 118),(R (R Z1388 u89 89) u92 92)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5309 u84 84) u126 126),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z5805 u38 38) u124 124),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z750 79),Z3763,(R (R Z7070 u74 74) u92 92),(R u79 Z750 79)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z5027 u38 38) u124 124),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2348,(R (R Z5369 u86 86) u96 96),Z2348,Z2348⟩,⟨(R u127 Z3061 127),(R (R Z6152 u74 74) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3096,Z6280,(R u1 Z92 1)⟩,⟨(R u79 Z757 79),Z3817,(R (R (R Z7153 u74 74) u104 104) u108 108),(R u79 Z757 79)⟩,⟨Z1508,(R (R Z5078 u36 36) u86 86),Z1508,Z1508⟩,⟨(R u106 Z2379 106),(R (R Z5378 u36 36) u86 86),(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨Z353,(R u127 Z3298 127),Z6588,Z353⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z4790 u38 38) u86 86),(R Z7441 u94 94),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5195 u84 84) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R (R (R Z5417 u86 86) u124 124) u126 126),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z579,Z3437,(R (R (R Z6818 u68 68) u92 92) u94 94),Z579⟩,⟨Z1096,(R (R Z4935 u84 84) u124 124),(R (R (R Z7650 u92 92) u98 98) u118 118),Z1096⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z5266 u84 84) u96 96) u124 124),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2679,(R (R Z5755 u36 36) u38 38),Z2679,Z2679⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z3635,(R (R Z6973 u70 70) u92 92),(R (R Z719 u70 70) u74 74)⟩,⟨Z1400,(R (R Z5003 u38 38) u96 96),Z1400,Z1400⟩,⟨(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R (R Z5325 u86 86) u124 124),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108)⟩,⟨(R u127 Z2840 127),(R Z6008 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),(R u127 Z3248 127),(R (R Z6456 u92 92) u98 98),(R (R Z165 u2 2) u36 36)⟩,⟨(R u15 Z764 15),Z3858,(R (R Z7332 u92 92) u94 94),(R u15 Z764 15)⟩,⟨Z1516,(R Z5127 u96 96),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5382 u38 38) u86 86),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3351,(R Z6668 u118 118),(R u1 Z415 1)⟩,⟨Z980,(R Z4910 u96 96),(R (R Z7481 u108 108) u118 118),Z980⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z5199 u38 38) u84 84) u86 86),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R u49 Z2547 49),(R (R Z5608 u36 36) u38 38),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z588,Z3540,(R (R (R Z6837 u68 68) u94 94) u118 118),Z588⟩,⟨(R u88 Z1158 88),(R (R Z4941 u86 86) u96 96),(R (R (R Z7671 u92 92) u104 104) u118 118),(R u88 Z1158 88)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z5277 u38 38) u84 84),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R (R Z2699 u84 84) u114 114) u124 124),(R Z5775 u36 36),(R (R (R Z2699 u84 84) u114 114) u124 124),(R (R (R Z2699 u84 84) u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z741 15),Z3691,(R (R (R Z6987 u70 70) u94 94) u108 108),(R u15 Z741 15)⟩,⟨Z1404,(R (R Z5012 u36 36) u38 38),Z1404,Z1404⟩,⟨Z2229,(R (R Z5350 u86 86) u124 124),Z2229,Z2229⟩,⟨Z2859,(R Z6080 u70 70),Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z261,(R u127 Z3257 127),(R (R Z6488 u92 92) u118 118),Z261⟩,⟨(R u79 Z786 79),Z3866,(R (R Z7381 u104 104) u118 118),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5147 u96 96) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5393 u86 86),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),Z3359,(R (R (R Z6719 u68 68) u70 70) u92 92),(R (R (R Z484 u2 2) u26 26) u42 42)⟩,⟨Z1048,(R (R Z4921 u84 84) u86 86),(R (R (R Z7576 u89 89) u92 92) u118 118),Z1048⟩,⟨(R Z1789 u36 36),(R (R (R Z5206 u84 84) u86 86) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2622 113),(R (R Z5663 u36 36) u38 38),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R (R (R Z615 u68 68) u74 74) u92 92) u108 108),Z3613,(R (R (R Z6889 u70 70) u74 74) u92 92),(R (R (R (R Z615 u68 68) u74 74) u92 92) u108 108)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4946 u86 86),(R (R Z7685 u92 92) u118 118),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2027 u104 104),(R (R Z5301 u84 84) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2738 113),(R (R Z5784 u36 36) u124 124),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z746 79),Z3756,(R (R (R Z7029 u70 70) u108 108) u118 118),(R u79 Z746 79)⟩,⟨Z1414,(R (R Z5019 u36 36) u124 124),Z1414,Z1414⟩,⟨Z2252,(R (R (R Z5364 u38 38) u86 86) u96 96),Z2252,Z2252⟩,⟨(R u49 Z2932 49),(R (R Z6132 u74 74) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),(R u63 Z3268 63),(R Z6548 u98 98),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4745,(R Z7425 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1628 u24 24),(R (R Z5156 u36 36) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z5406 u86 86) u124 124),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨(R u79 Z544 79),Z3413,(R (R Z6774 u68 68) u108 108),(R u79 Z544 79)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R Z4928 u38 38) u84 84),(R (R (R Z7638 u92 92) u94 94) u108 108),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z5237 u36 36) u84 84),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2636 113),(R (R (R Z5715 u36 36) u96 96) u124 124),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z677,Z3619,(R (R Z6934 u70 70) u92 92),Z677⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z4980 u96 96),(R (R Z7730 u94 94) u118 118),(R (R Z1389 u89 89) u92 92)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5310 u84 84) u124 124),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2768,(R (R Z5812 u38 38) u124 124),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z751 79),Z3764,(R (R (R Z7107 u74 74) u92 92) u94 94),(R u79 Z751 79)⟩,⟨(R Z1499 u89 89),(R Z5045 u124 124),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2351,(R (R (R Z5371 u86 86) u96 96) u124 124),Z2351,Z2351⟩,⟨(R u127 Z3062 127),(R Z6156 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z3097 u58 58),Z6336,Z158⟩,⟨(R u15 Z759 15),Z3823,(R (R (R Z7165 u74 74) u108 108) u118 118),(R u15 Z759 15)⟩,⟨Z1509,(R Z5082 u86 86),Z1509,Z1509⟩,⟨(R u106 Z2385 106),(R (R Z5379 u36 36) u86 86),(R u106 Z2385 106),(R u106 Z2385 106)⟩⟩,⟨⟨Z366,Z3317,Z6616,Z366⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R (R Z4859 u36 36) u38 38),(R (R Z7451 u98 98) u118 118),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5196 u84 84) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114) u121 121),(R (R Z5464 u36 36) u38 38),(R (R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨Z580,Z3467,(R (R (R Z6819 u68 68) u92 92) u98 98),Z580⟩,⟨(R Z1153 u24 24),(R (R Z4936 u84 84) u126 126),(R (R Z7658 u92 92) u118 118),(R Z1153 u24 24)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R Z5268 u36 36) u38 38) u84 84),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R (R (R Z2695 u84 84) u114 114) u124 124),(R (R Z5757 u36 36) u38 38),(R (R (R Z2695 u84 84) u114 114) u124 124),(R (R (R Z2695 u84 84) u114 114) u124 124)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z3641,(R (R (R Z6977 u70 70) u92 92) u108 108),(R (R Z721 u70 70) u94 94)⟩,⟨Z1401,(R Z5006 u96 96),Z1401,Z1401⟩,⟨Z2189,(R (R Z5326 u86 86) u126 126),Z2189,Z2189⟩,⟨(R u127 Z2841 127),(R (R Z6012 u68 68) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u127 Z3249 127),(R Z6472 u92 92),(R u1 Z200 1)⟩,⟨(R u15 Z765 15),Z3860,(R (R Z7338 u92 92) u108 108),(R u15 Z765 15)⟩,⟨Z1520,(R Z5136 u124 124),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5386 u38 38) u86 86),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3352,(R (R Z6684 u108 108) u118 118),(R u1 Z426 1)⟩,⟨Z990,Z4915,(R Z7486 u118 118),Z990⟩,⟨(R (R (R Z1736 u2 2) u36 36) u42 42),(R (R Z5200 u84 84) u86 86),(R (R (R Z1736 u2 2) u36 36) u42 42),(R (R (R Z1736 u2 2) u36 36) u42 42)⟩,⟨(R u49 Z2597 49),(R (R Z5615 u36 36) u124 124),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z590,Z3572,(R (R (R Z6864 u68 68) u104 104) u108 108),Z590⟩,⟨Z1181,(R (R Z4942 u36 36) u86 86),(R (R Z7676 u92 92) u118 118),Z1181⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R Z5281 u38 38) u84 84),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨Z2700,(R (R Z5777 u36 36) u124 124),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z742 79),Z3697,(R (R (R Z6999 u70 70) u98 98) u118 118),(R u79 Z742 79)⟩,⟨Z1411,(R Z5015 u36 36),Z1411,Z1411⟩,⟨(R Z2240 u108 108),(R (R Z5351 u86 86) u126 126),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u88 Z2892 88),(R Z6088 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u38 38),(R u127 Z3263 127),(R Z6512 u94 94),(R (R Z269 u2 2) u38 38)⟩,⟨(R u79 Z788 79),Z3868,(R Z7389 u108 108),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5148 u36 36) u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5395 u86 86) u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R (R (R Z485 u2 2) u26 26) u42 42),Z3378,(R (R (R Z6726 u68 68) u70 70) u108 108),(R (R (R Z485 u2 2) u26 26) u42 42)⟩,⟨Z1064,(R Z4924 u84 84),(R (R (R Z7633 u92 92) u94 94) u98 98),Z1064⟩,⟨Z1796,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1796,Z1796⟩,⟨(R u113 Z2623 113),(R (R Z5679 u38 38) u126 126),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z3614,(R (R (R Z6896 u70 70) u74 74) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4948 u86 86),(R (R (R Z7695 u94 94) u98 98) u118 118),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2028 u104 104),(R Z5307 u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2743 113),(R (R Z5785 u36 36) u126 126),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z747 79),Z3760,(R (R Z7034 u70 70) u118 118),(R u79 Z747 79)⟩,⟨Z1452,(R Z5023 u38 38),Z1452,Z1452⟩,⟨Z2261,(R (R Z5365 u86 86) u96 96),Z2261,Z2261⟩,⟨(R u63 Z3024 63),(R Z6136 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u79 Z334 79),(R u63 Z3270 63),(R (R Z6552 u98 98) u108 108),(R u79 Z334 79)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4749 u124 124),(R (R Z7429 u92 92) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1629,(R Z5181 u124 124),Z1629,Z1629⟩,⟨(R Z2503 u108 108),(R (R Z5407 u86 86) u126 126),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u79 Z545 79),Z3417,(R (R Z6781 u68 68) u92 92),(R u79 Z545 79)⟩,⟨Z1084,(R Z4931 u84 84),(R (R Z7640 u92 92) u94 94),Z1084⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z5245 u84 84) u124 124),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2647,(R (R (R Z5723 u38 38) u96 96) u124 124),Z2647,Z2647⟩⟩,⟨⟨Z688,Z3620,(R (R Z6941 u70 70) u108 108),Z688⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z4981 u36 36),(R (R Z7760 u98 98) u108 108),(R (R Z1390 u89 89) u92 92)⟩,⟨(R Z2107 u42 42),(R (R (R Z5312 u84 84) u124 124) u126 126),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2776 u38 38),(R (R Z5960 u68 68) u74 74),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z753 79),Z3794,(R (R (R Z7108 u74 74) u92 92) u98 98),(R u79 Z753 79)⟩,⟨Z1502,(R (R Z5057 u84 84) u86 86),Z1502,Z1502⟩,⟨Z2352,(R (R (R Z5372 u86 86) u96 96) u126 126),Z2352,Z2352⟩,⟨(R u127 Z3063 127),(R (R Z6164 u74 74) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9719 ok9719)
