import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s30344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 990893079265738764) (lf 57349)) (node (lf 6509830169) (lf 1135007172595253302) (lf 6509830169) (lf 6509830169)) (node (lf 1630403) (lf 98959536521256) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 828743701672427540) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9739988966106397196292) (lf 3309933) (lf 9002857866071852417044) (lf 9739988966106397196292)) (node (lf 837765199679471754) (lf 702640714760290320) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364644899552838074382) (lf 927840484519739436) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664576181) (lf 1004406082942500914) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422724115) (lf 13086556184) (lf 1044956066809085988) (lf 3422724115)) (node (lf 33538661834789) (lf 837755296490422296) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139083) (lf 1135006070466347060) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 122609640243282) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 131948912074792) (lf 7231952437086679138354) (lf 12550643867)) (node (lf 66524279021593) (lf 1135020364117164056) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315726437) (lf 14965792804) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 9002812823478508863496) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335431) (lf 3490127) (lf 127550597431308) (lf 1335431)) (node (lf 29139809902597) (lf 131955086876784) (lf 29139809902597) (lf 29139809902597)) (node (lf 12027664488512300269574) (lf 1135002771930857512) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194347) (lf 1099000914557960212) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033385995) (lf 3449251) (lf 846767993437601828) (lf 5033385995)) (node (lf 11068532865973856059428) (lf 79172890624016) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 63228026216531) (lf 13690912812) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440295481) (lf 990893079467360312) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1220629) (lf 13087211544) (lf 7231952430489609371686) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 8053391384) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1567320846489067548) (lf 1080966172667199546) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2056415) (lf 74769206706184) (lf 2056415) (lf 2056415))) (node (node (lf 51129505521677) (lf 113262784528428) (lf 7231970454783723536440) (lf 51129505521677)) (node (lf 138001260109995) (lf 819740897712603164) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 1004396184519131144) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 882780301003620360) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 6936723450620822208532) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 131952334995552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 112162668757032) (lf 1663051) (lf 1663051)) (node (lf 16175194345) (lf 120952655151140) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887580933094851559428) (lf 3441023) (lf 93465736462372) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 918836588229115920) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443400389) (lf 8053850156) (lf 16443400389) (lf 16443400389)) (node (lf 16980599019) (lf 1004413780731969604) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147990677) (lf 878304192388087836) (lf 9003056034351061729318) (lf 12147990677)) (node (lf 1098979476296319124) (lf 1080959575597105176) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827035) (lf 119860458422362) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 8117233999950018412552) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939732) (lf 878301994572759086) (lf 990893080339775544) (lf 8117414157133615939732)) (node (lf 68723570810925) (lf 918829991964557340) (lf 68723570810925) (lf 68723570810925)) (node (lf 15503777959) (lf 1098953083654496264) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 101158828146700) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 801722104780570644) (lf 11208302727)) (node (lf 57727112224777) (lf 79170608758800) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058123378647646346) (lf 1135020364117164072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315699) (lf 1044926379995160614) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 878300893047848976) (lf 101162317971492) (lf 13892706443)) (node (lf 100617462112403) (lf 9298086833846011674640) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104422856248672326) (lf 927853685504589876) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68726792364093) (lf 1044957722384859206) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84626873552489231146975240) (lf 10939105320) (lf 846770195682263082) (lf 84626873552489231146975240)) (node (lf 135801968320663) (lf 100063611633688) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 9298239990318203011150) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 6936723444023752441864) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572614215221262) (lf 878304193998700596) (lf 1098981670956924988) (lf 86441664369572614215221262)) (node (lf 1135011022429913244) (lf 1135019266753396764) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8255283307) (lf 122609640030220) (lf 8255283307) (lf 8255283307)) (node (lf 3424567) (lf 828755793682972684) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 882808885621522444) (lf 155655)) (node (lf 1319057) (lf 107214866661434) (lf 1319057) (lf 1319057)) (node (lf 178127595151426) (lf 113254932512808) (lf 178127595151426) (lf 178127595151426)) (node (lf 13429788193594314407980) (lf 1004406080929234964) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9740061028098951421956) (lf 3408241) (lf 882786898073387028) (lf 9740061028098951421956)) (node (lf 8633913991695749628042) (lf 112159850037264) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 1080962874132037676) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135041812513980596) (lf 1004413779524010034) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5570256915) (lf 107214061027352) (lf 1099005860212703268) (lf 5570256915)) (node (lf 64324987412517) (lf 1080949679992307736) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191345281055680184474) (lf 1080976072969682998) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 120953527566399) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 138551552344104) (lf 9002839868166017318962) (lf 12550627467)) (node (lf 1531963) (lf 1080983764853276696) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 122609103093823) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 7453313342881852227592) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3260753) (lf 765693303332306964) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 113260637192270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893165191) (lf 927840484519739432) (lf 13893165191) (lf 13893165191)) (node (lf 16040943823) (lf 97862910623780) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 3187075) (lf 1044926379994693668) (lf 13624270987)) (node (lf 61026049777679) (lf 8855220860888101011472) (lf 61026049777679) (lf 61026049777679)) (node (lf 12470512451469747699730) (lf 13691191340) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950943288) (lf 882808887433527356) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29139004497941) (lf 138551552344088) (lf 828753598149492774) (lf 29139004497941)) (node (lf 101716973740181) (lf 13690568728) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103053766861) (lf 9298239979323086733370) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153058960071049438) (lf 846751500762972168) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 51131384569869) (lf 10939531308) (lf 9002857885863061717048) (lf 51131384569869)) (node (lf 1126003273486450858) (lf 85768349745180) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7986798663) (lf 882780300131205128) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 1044909887589253128) (lf 3227941) (lf 3227941)))) (node (node (node (lf 107762072748165) (lf 3440987) (lf 6789167512429386874900) (lf 107762072748165)) (node (lf 1035927981531652258) (lf 138551552344160) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175256455500754599946) (lf 102262634922024) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 14966161444) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887652997286160605188) (lf 10939293740) (lf 882803388063301668) (lf 9887652997286160605188)) (node (lf 1974417) (lf 8855274904083629555728) (lf 1974417) (lf 1974417)) (node (lf 2007261) (lf 138546787581996) (lf 2007261) (lf 2007261)) (node (lf 16846315707) (lf 1044942872669577284) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 927848736091652124) (lf 9002812842170206535722) (lf 3691192343)) (node (lf 65424633258023) (lf 112162266054680) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695200) (lf 131955086458976) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 765686706262540296) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 927837191689322542) (lf 1098979471933669432) (lf 270359)) (node (lf 11658900734477227950124) (lf 810733701276532764) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 66527500738601) (lf 6375637004) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522861) (lf 115454224138252) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 7453313349478921994260) (lf 11208417415)) (node (lf 10920940896786378440712) (lf 79172890460176) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120960038027460) (lf 119853210615848) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727597867123) (lf 828755794152849450) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7600842263877932630150) (lf 927848735286345744) (lf 909830483788398628) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 981863891657768976) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038389123694614) (lf 112162266611764) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852675792886373586534460) (lf 1099000917913403462) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330428900450345598984) (lf 98966985670696) (lf 882798992701292586) (lf 10330428900450345598984)) (node (lf 1107986675685179542) (lf 1080966172666970136) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1925351) (lf 8053850198) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 747672312182259720) (lf 3375377) (lf 3375377))) (node (node (lf 1826977) (lf 98964099989539) (lf 1098986069003436100) (lf 1826977)) (node (lf 1548473) (lf 927827293198991388) (lf 1548473) (lf 1548473)) (node (lf 8255266891) (lf 7248535564) (lf 8255266891) (lf 8255266891)) (node (lf 3277113) (lf 909820588183601164) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 1098981670956531724) (lf 77978150488493595035746308)) (node (lf 352291) (lf 102265521111098) (lf 352291) (lf 352291)) (node (lf 1459221259480481796) (lf 131948911886376) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211051) (lf 1004411578487455764) (lf 7584211051) (lf 7584211051))) (node (node (lf 1138699) (lf 3506545) (lf 9002920916466635718676) (lf 1138699)) (node (lf 33538124898317) (lf 1080943082922639376) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510206993) (lf 927841584031383596) (lf 6510206993) (lf 6510206993)) (node (lf 8121147447) (lf 97863783407666) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 102265520603160) (lf 7453250308979743342630) (lf 10403094675)) (node (lf 64325524332597) (lf 95660598951960) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810525) (lf 100063611977782) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 1099000919389798492) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 107214463729708) (lf 846774593728774194) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 8053850136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 14966161471) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 9002839845076273135624) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3195219) (lf 882786895388770324) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 1135020368882270286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13356277897) (lf 1135006070465789992) (lf 13356277897) (lf 13356277897)) (node (lf 8855513644349823500462) (lf 122608163455012) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 909820593553129611) (lf 3416479) (lf 828755793682972708) (lf 909820593553129611)) (node (lf 11142328850567594819598) (lf 7600869285471334072336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 113257751363628) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710125199416) (lf 990895278490615868) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10182836929063844724740) (lf 107212853051420) (lf 8560136018197622521894) (lf 10182836929063844724740)) (node (lf 134702322573461) (lf 131948911886360) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353181) (lf 113263388655694) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 74774038544392) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280076) (lf 131954482479148) (lf 882806689282687032) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 783712100156801052) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 945830694914506760) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 828743699054886924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3277149) (lf 8117333085738890510356) (lf 2617319431)) (node (lf 31338833174565) (lf 138551552344184) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206509478091) (lf 119860458373160) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255332403) (lf 1004400584578973734) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723147) (lf 734172510832263184) (lf 1098976173398310948) (lf 5301723147)) (node (lf 32439150206995) (lf 981896878617214992) (lf 32439150206995) (lf 32439150206995)) (node (lf 2007189) (lf 112161863761966) (lf 2007189) (lf 2007189)) (node (lf 9298289549712696230074) (lf 122608700719172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 107212853477404) (lf 8117396148228301717546) (lf 5838921751)) (node (lf 101717107957927) (lf 1080962874132037656) (lf 101717107957927) (lf 101717107957927)) (node (lf 876647) (lf 1135039061183922288) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 882780298319003656) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 95668451147822) (lf 8560181066288524214332) (lf 221199)) (node (lf 16980091067) (lf 8855274910680699322396) (lf 16980091067) (lf 16980091067)) (node (lf 13282196222757368004648) (lf 122607492284428) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457327) (lf 134148203511820) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122313) (lf 3178857) (lf 9002839851673342902292) (lf 1122313)) (node (lf 58827026571307) (lf 6420169578360718196752) (lf 58827026571307) (lf 58827026571307)) (node (lf 14765629636) (lf 131948912312360) (lf 14765629636) (lf 14765629636)) (node (lf 68727597867061) (lf 1004411579963850794) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140957193) (lf 1080953530431176720) (lf 1098981670956531748) (lf 1140957193)) (node (lf 8929043885775664726162) (lf 1134986279256850448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398278171) (lf 927840487338524724) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104664395965) (lf 1044957722653294666) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959660571) (lf 13691543592) (lf 909820590465564714) (lf 3959660571)) (node (lf 31339772813337) (lf 13690994712) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990891) (lf 119854821277786) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 7231889363602151653384) (lf 3490065) (lf 3490065))) (node (node (lf 1237135) (lf 1135006073083625524) (lf 1237135) (lf 1237135)) (node (lf 2105529) (lf 8855419025868775440412) (lf 2105529) (lf 2105529)) (node (lf 16040943787) (lf 81370236092436) (lf 16040943787) (lf 16040943787)) (node (lf 3440955) (lf 1098971775351734284) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 115455969345548) (lf 1335429)) (node (lf 1466531) (lf 113263389466702) (lf 1466531) (lf 1466531)) (node (lf 1613957) (lf 927837185984806952) (lf 1613957) (lf 1613957)) (node (lf 7449960527) (lf 1044957719029415956) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033271307) (lf 3309941) (lf 9003056024455457079316) (lf 5033271307)) (node (lf 59927477723173) (lf 112159850070032) (lf 59927477723173) (lf 59927477723173)) (node (lf 184724396556304) (lf 100063611633708) (lf 184724396556304) (lf 184724396556304)) (node (lf 16577880247) (lf 1004410481391730744) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 119859854393368) (lf 6936777503711955402790) (lf 12013756563)) (node (lf 33538661720085) (lf 13690535960) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057693) (lf 112162669264954) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 1099005867393450088) (lf 2105583) (lf 2105583))) (node (node (lf 33537051025421) (lf 13690568739) (lf 9002920932959310135346) (lf 33537051025421)) (node (lf 138001394393267) (lf 138546787581976) (lf 138001394393267) (lf 138001394393267)) (node (lf 134155989721284) (lf 1004384089891045384) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359007) (lf 8560136001704948105224) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 1044916484390027284) (lf 1409392645)) (node (lf 56628003282983) (lf 138551552344150) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613961) (lf 100062001020968) (lf 1613961) (lf 1613961)) (node (lf 70926084186217) (lf 111057050353700) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944059559941) (lf 3539325) (lf 909820588183601188) (lf 15944059559941)) (node (lf 11745419407) (lf 8855247882485865283600) (lf 11745419407) (lf 11745419407)) (node (lf 1728661) (lf 1080983764853276716) (lf 1728661) (lf 1728661)) (node (lf 8389615675) (lf 1099000917242314812) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312403) (lf 878300893853155356) (lf 882796793678037030) (lf 10537312403)) (node (lf 134702859460757) (lf 819750793317302296) (lf 134702859460757) (lf 134702859460757)) (node (lf 794719) (lf 119860458373206) (lf 794719) (lf 794719)) (node (lf 2105597) (lf 6567707497755597504520) (lf 2105597) (lf 2105597))) (node (node (lf 121506840682645) (lf 138551552344108) (lf 891813888537444408) (lf 121506840682645)) (node (lf 33539064438813) (lf 981870486713892892) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911047) (lf 1044909887320743944) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 1098959680723648524) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 6936777493816350752788) (lf 4764917767)) (node (lf 57728185999399) (lf 810727101253746704) (lf 57728185999399) (lf 57728185999399)) (node (lf 129206509461643) (lf 138552156323880) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662515) (lf 1004411579695415334) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 89619861700624) (lf 909828284765110308) (lf 9731956871)) (node (lf 92487031319406406334308386) (lf 1135019265948090384) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443285653) (lf 95665565466670) (lf 16443285653) (lf 16443285653)) (node (lf 70926889558125) (lf 945864779774967878) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13745439023113) (lf 1134992876326117404) (lf 7231970447087142141994) (lf 13745439023113)) (node (lf 135802102669479) (lf 112162400288792) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 981897976518230094) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 74774038741000) (lf 3326217) (lf 3326217))) (node (node (lf 516119) (lf 107214061633582) (lf 8560280145480326545468) (lf 516119)) (node (lf 12685058205) (lf 981896879422521372) (lf 12685058205) (lf 12685058205)) (node (lf 16175145189) (lf 122608700391436) (lf 16175145189) (lf 16175145189)) (node (lf 3309875) (lf 882796790993436684) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13745036271621) (lf 3391851) (lf 7748479269057321205780) (lf 13745036271621)) (node (lf 90068884532267570048622626) (lf 7600761199080276983824) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5302181903) (lf 1135039055815114792) (lf 5302181903) (lf 5302181903)) (node (lf 13724918087124272316468) (lf 93465736896554) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731956873) (lf 1135014318145765392) (lf 1044943972181000228) (lf 9731956873)) (node (lf 33538930286643) (lf 85764591550488) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961290) (lf 981883682867068980) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606779068) (lf 1004423677276291154) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107389979) (lf 119859854393384) (lf 990885383758381098) (lf 6107389979)) (node (lf 66524279136281) (lf 113255469662232) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990819) (lf 1135039055815114848) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 765686710691774472) (lf 3277077) (lf 3277077))) (node (node (lf 2214830105) (lf 107214598225974) (lf 2214830105) (lf 2214830105)) (node (lf 581699) (lf 1080949680529866780) (lf 581699) (lf 581699)) (node (lf 1126030764498567338) (lf 1004396185324437524) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3277117) (lf 846777889042399244) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 1044936275599491084) (lf 90117)) (node (lf 6509830161) (lf 112162669617210) (lf 6509830161) (lf 6509830161)) (node (lf 1663171) (lf 100059182366760) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 1004403881905946644) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9740061023700435124228) (lf 3342701) (lf 7453367392674450538516) (lf 9740061023700435124228)) (node (lf 1053944579064422562) (lf 9297861653864642740240) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532717255) (lf 98961818288172) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549861) (lf 882803389875388466) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570207763) (lf 10939105304) (lf 120953527566372) (lf 5570207763)) (node (lf 33538661834773) (lf 112160655245336) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733373595) (lf 837769594302578742) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 1098993765584724050) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 10939727912) (lf 8117396152626348228658) (lf 14698127515)) (node (lf 11511308765289616048152) (lf 6443155480) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 7852597349) (lf 122606687084582) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 6936804508817045258248) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597575) (lf 3178833) (lf 1099005860212703244) (lf 1597575)) (node (lf 55528894308389) (lf 13691805816) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 819754091852234792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 122606686879780) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033517067) (lf 3473785) (lf 882796790993436708) (lf 5033517067)) (node (lf 1433647) (lf 1134986279256424464) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 119860458373164) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926621122665) (lf 101162318291000) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 15944596496403) (lf 138546786885656) (lf 7453313359374526644262) (lf 15944596496403)) (node (lf 93091568007182266614972436) (lf 138546786926616) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853197) (lf 8855419042361449857082) (lf 14832853197) (lf 14832853197)) (node (lf 2023663) (lf 747672307484426248) (lf 2023663) (lf 2023663))) (node (node (lf 33537050976269) (lf 10939449388) (lf 8117414170323392626744) (lf 33537050976269)) (node (lf 138001260109979) (lf 837755296490520604) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 1004400582565707784) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 9002893888271801679880) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 7231871355800711905300) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 131954482479200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 927843783054671912) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248952553) (lf 122610311200804) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 1098971775351734308) (lf 9887652990688889487364)) (node (lf 1071952929991475342) (lf 7600896307069098344464) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14161584277) (lf 138546787385388) (lf 14161584277) (lf 14161584277)) (node (lf 16980599003) (lf 1004418178778546244) (lf 16980599003) (lf 16980599003))) (node (node (lf 12147925125) (lf 112160655302684) (lf 6789203553321033809962) (lf 12147925125)) (node (lf 1098981675319574676) (lf 95665565057048) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827023) (lf 1080983771027472474) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 8559955857719852957704) (lf 3227907) (lf 3227907))) (node (node (lf 990895282853224602) (lf 837765199141748782) (lf 9003002001051137835064) (lf 990895282853224602)) (node (lf 68723570810909) (lf 8855220867485170778140) (lf 68723570810909) (lf 68723570810909)) (node (lf 1908841) (lf 1099000913752653832) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 103358119837708) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 9002812830075578630164) (lf 13355786375)) (node (lf 57728185999369) (lf 981863889643962384) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 6443155496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 1044957720237375526) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 837759150552727568) (lf 1098979471933243428) (lf 11745222791)) (node (lf 133602945179827) (lf 79171280355344) (lf 133602945179827) (lf 133602945179827)) (node (lf 12617996332616565440534) (lf 981896881033134132) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852675792889672658419772) (lf 108858899685446) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330320810210796666888) (lf 4496654376) (lf 9002857878166480322602) (lf 10330320810210796666888)) (node (lf 828762948696850582) (lf 1135007169977434136) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1990885) (lf 1135020364117508174) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 7231871349203642138632) (lf 3244301) (lf 3244301))) (node (node (lf 1319067) (lf 112163273736244) (lf 8560235113882099269700) (lf 1319067)) (node (lf 516155) (lf 927827290917290012) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 120952655151116) (lf 7315742795) (lf 7315742795)) (node (lf 3473719) (lf 846770192460890124) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286727) (lf 3342661) (lf 990895278289027084) (lf 286727)) (node (lf 1335331) (lf 981891933633462330) (lf 1335331) (lf 1335331)) (node (lf 178125514752004) (lf 5771722792) (lf 178125514752004) (lf 178125514752004)) (node (lf 13429788191944845590572) (lf 882786897200971796) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731907719) (lf 3441009) (lf 9002893894868871446548) (lf 9731907719)) (node (lf 33538124898341) (lf 927820693310341136) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998018190) (lf 98964099989548) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023543) (lf 1004418177570586674) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 98966985670680) (lf 134148204101668) (lf 5570453523)) (node (lf 64324987412501) (lf 85769960259608) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675162) (lf 927841586850152502) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 120953527591004) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 95668450738220) (lf 7231970451485188653106) (lf 14698111115)) (node (lf 33539064487979) (lf 119854821228568) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 122609640030271) (lf 7315693637) (lf 7315693637)) (node (lf 3326235) (lf 8117396129536604045320) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597587) (lf 3293521) (lf 801722100888141844) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 113262784675918) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035941177349128326) (lf 98962489376808) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943791) (lf 122607492284452) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 3219847) (lf 91266713174052) (lf 11476885643)) (node (lf 11142112669538808283150) (lf 9297942718657935556624) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12470512453668770955282) (lf 138552156323884) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710259515448) (lf 1004410481660166204) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 29138736029701) (lf 89620666974236) (lf 9002839861568947552294) (lf 29138736029701)) (node (lf 134702591025331) (lf 113254932512792) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733389981) (lf 1135009369001230394) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067577) (lf 882780298318807048) (lf 8658067577) (lf 8658067577))) (node (node (lf 85835946946058649289785356) (lf 13087014956) (lf 7453367412465659838520) (lf 85835946946058649289785356)) (node (lf 1126003273486450842) (lf 1080949679992406044) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7986798631) (lf 1004410478170505224) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 9003056017858387312648) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3490139) (lf 6936741465019331723284) (lf 1105927)) (node (lf 1035923583015338118) (lf 131954482544752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328513094792527882) (lf 1135009369000722472) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 134148203995172) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 95668450910254) (lf 990889780730806308) (lf 1171471)) (node (lf 16107552912) (lf 9297996761853464100880) (lf 16107552912) (lf 16107552912)) (node (lf 1810581) (lf 810743598491795502) (lf 1810581) (lf 1810581)) (node (lf 16846250203) (lf 1044957722250641476) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 107212853395484) (lf 6936804527508742930474) (lf 5838675991)) (node (lf 93696104730989123407855654) (lf 927840484519739416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843877) (lf 13691191392) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 801715503818375176) (lf 3326211) (lf 3326211))) (node (node (lf 516129) (lf 95668451065902) (lf 8117450201319434911804) (lf 516129)) (node (lf 11658900734476825231388) (lf 8855247889082935050268) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 66528037642281) (lf 14965571596) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 120952453365772) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3424615) (lf 8117396136133673811988) (lf 13355901063)) (node (lf 1400875) (lf 1134986279256260624) (lf 1400875) (lf 1400875)) (node (lf 13758972100) (lf 1080983764853276712) (lf 13758972100) (lf 13758972100)) (node (lf 66528306159669) (lf 1004403883382341674) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1187857) (lf 79171279937552) (lf 990895278289027108) (lf 1187857)) (node (lf 133603213631667) (lf 9298140877041540218896) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 1135019268364009524) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 1004418179181199434) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428900450345582600) (lf 107214463729704) (lf 7453376411968333201450) (lf 10330428900450345582600)) (node (lf 1107986125593821334) (lf 102262634922008) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990887) (lf 138546787385430) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 9002758780282980319240) (lf 3408145) (lf 3408145))) (node (node (lf 1269911) (lf 98966986227764) (lf 1099005860212736104) (lf 1269911)) (node (lf 1548449) (lf 9298086840443081441308) (lf 1548449) (lf 1548449)) (node (lf 7181262891) (lf 14966161420) (lf 7181262891) (lf 7181262891)) (node (lf 3309881) (lf 990885382684229644) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1044942872669356044) (lf 1106053)) (node (lf 417827) (lf 107214866939962) (lf 417827) (lf 417827)) (node (lf 1679557) (lf 8053424168) (lf 1679557) (lf 1679557)) (node (lf 7584211047) (lf 1004413777510744084) (lf 7584211047) (lf 7584211047))) (node (node (lf 1006739467) (lf 3539313) (lf 8117513229723985657876) (lf 1006739467)) (node (lf 59927477723179) (lf 79172890591248) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583948817) (lf 100061329932332) (lf 7583948817) (lf 7583948817)) (node (lf 7986896983) (lf 122607492759602) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013707411) (lf 107214866432024) (lf 8117333095634495160358) (lf 12013707411)) (node (lf 31339638464533) (lf 98959536488472) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057755) (lf 1080963974181027894) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 127550597431391) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944730714125) (lf 100066497314860) (lf 9002857882564526833714) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 138546787385368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 74773166129160) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 7231970428395444469768) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3227987) (lf 909808493555646484) (lf 1409359877)) (node (lf 1368103) (lf 119859854393430) (lf 1368103) (lf 1368103)) (node (lf 1908935) (lf 837769590141796392) (lf 1908935) (lf 1908935)) (node (lf 1974385) (lf 107758515421220) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559947) (lf 3441021) (lf 846770192460890148) (lf 15944059559947)) (node (lf 11745452199) (lf 810727103535677456) (lf 11745452199) (lf 11745452199)) (node (lf 1810643) (lf 119852807929900) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 1004423675799896124) (lf 2056315) (lf 2056315))) (node (node (lf 10182836931262867980292) (lf 783715955829489692) (lf 846767996659007526) (lf 10182836931262867980292)) (node (lf 103916265447573) (lf 8053424152) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103053652125) (lf 1080977173957705806) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034785) (lf 1098953083653816328) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914386186389) (lf 10939727916) (lf 9002893914660080746552) (lf 103914386186389)) (node (lf 33539064504365) (lf 112160655376412) (lf 33539064504365) (lf 33539064504365)) (node (lf 16577798375) (lf 1004418174752014344) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 846758097832804364) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 765693307761541140) (lf 4764803079)) (node (lf 22542605918217) (lf 702640708586242064) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455051) (lf 13690994728) (lf 113813212455051) (lf 113813212455051)) (node (lf 7718199347) (lf 1004403883113906214) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 878287698908119056) (lf 846777889042399268) (lf 5301723143)) (node (lf 63225878454323) (lf 112159850496016) (lf 63225878454323) (lf 63225878454323)) (node (lf 16443482309) (lf 1080976072432812078) (lf 16443482309) (lf 16443482309)) (node (lf 2072701) (lf 1098986069003329604) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 1080953531236483100) (lf 8560118005998136262698) (lf 12282159251)) (node (lf 101717107957911) (lf 98964099989528) (lf 101717107957911) (lf 101717107957911)) (node (lf 942183) (lf 138552156323960) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 909801896485879816) (lf 3227913) (lf 3227913))) (node (node (lf 516123) (lf 107214061436974) (lf 8117477222917199183932) (lf 516123)) (node (lf 103916399665309) (lf 837755300651417628) (lf 103916399665309) (lf 103916399665309)) (node (lf 13282196226605860044840) (lf 122607894986764) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3506479) (lf 765703198936973324) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13745036271623) (lf 3211625) (lf 7231970434992514236436) (lf 13745036271623)) (node (lf 32438613270539) (lf 6641530507245635469328) (lf 32438613270539) (lf 32438613270539)) (node (lf 1695823) (lf 8053850152) (lf 1695823) (lf 1695823)) (node (lf 66528306044981) (lf 1004418177033715754) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 2214731789) (lf 1080971122617221136) (lf 1044942872669356068) (lf 2214731789)) (node (lf 8929061900174174208146) (lf 1080943083460100112) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 67626206978123) (lf 98962489655348) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606975708) (lf 111057922941002) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107144219) (lf 10939449384) (lf 9002920928561263624234) (lf 6107144219)) (node (lf 66524279136309) (lf 131955086458904) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925315) (lf 1135026961187078234) (lf 1925315) (lf 1925315)) (node (lf 3358995) (lf 7453250292487068925960) (lf 3358995) (lf 3358995))) (node (node (lf 1826967) (lf 1135014320561684532) (lf 1826967) (lf 1826967)) (node (lf 140750106329248) (lf 1080949679992864796) (lf 140750106329248) (lf 140750106329248)) (node (lf 16846250187) (lf 122605478903828) (lf 16846250187) (lf 16846250187)) (node (lf 3473723) (lf 828760191729549324) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1044956066809085964) (lf 1597573)) (node (lf 29140078370853) (lf 13691805782) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 95663954444328) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 81371108990996) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885804043) (lf 3252619) (lf 1098959680724369428) (lf 2885804043)) (node (lf 59926403915789) (lf 927820693310373904) (lf 59926403915789) (lf 59926403915789)) (node (lf 184725470298128) (lf 112162668757036) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577781943) (lf 1004411580903374904) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 13087014936) (lf 7231925408891845099558) (lf 14161240211)) (node (lf 64325524299813) (lf 113254932480024) (lf 64325524299813) (lf 64325524299813)) (node (lf 1567320846489067610) (lf 927843784262795322) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105567) (lf 134148204101727) (lf 2105567) (lf 2105567))) (node (node (lf 51129237069837) (lf 13691543596) (lf 9003001997752602951730) (lf 51129237069837)) (node (lf 103916399583387) (lf 85764860084252) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892455) (lf 74773166325768) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 846751503984590856) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 81371108507668) (lf 2483134469)) (node (lf 30239321546759) (lf 119859854442586) (lf 30239321546759) (lf 30239321546759)) (node (lf 15637979273) (lf 1080963973643681832) (lf 15637979273) (lf 15637979273)) (node (lf 7584194665) (lf 122609103093796) (lf 7584194665) (lf 7584194665))) (node (node (lf 24740152582149) (lf 3359103) (lf 945849385739436068) (lf 24740152582149)) (node (lf 16040452263) (lf 810727105817378832) (lf 16040452263) (lf 16040452263)) (node (lf 14832787653) (lf 119854821228588) (lf 14832787653) (lf 14832787653)) (node (lf 8255266907) (lf 891820484734795844) (lf 8255266907) (lf 8255266907))) (node (node (lf 12147925139) (lf 819744752848519196) (lf 9002893904764476096550) (lf 12147925139)) (node (lf 846777897163571348) (lf 837765192095219736) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 778331) (lf 13690994774) (lf 778331) (lf 778331)) (node (lf 2105585) (lf 6789068426640514777096) (lf 2105585) (lf 2105585))) (node (node (lf 121508719730837) (lf 810743601377476654) (lf 8560199078488010473528) (lf 121508719730837)) (node (lf 68723570860077) (lf 85768349777948) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911015) (lf 1044957718224109576) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 91262015537164) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 7231925398996240449556) (lf 4765048839)) (node (lf 57727112241161) (lf 837748699420622864) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478226456770) (lf 113256140750888) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 1004413778718703654) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 107212047745040) (lf 945857082320945188) (lf 11745239183)) (node (lf 92487031301390908245950482) (lf 8043708236831480463376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269451923604) (lf 1080959576134516782) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 68727329366109) (lf 1004418178912763974) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759301653) (lf 1134996726765027356) (lf 7453331375972059414570) (lf 31337759301653)) (node (lf 135802102669463) (lf 927841584031383576) (lf 135802102669463) (lf 135802102669463)) (node (lf 876579) (lf 113257751511118) (lf 876579) (lf 876579)) (node (lf 3358987) (lf 1098953083654012936) (lf 3358987) (lf 3358987))) (node (node (lf 778263) (lf 1135002774548742190) (lf 990895279363031100) (lf 778263)) (node (lf 16980091061) (lf 112160655802396) (lf 16980091061) (lf 16980091061)) (node (lf 131957033582820) (lf 122608834625548) (lf 131957033582820) (lf 131957033582820)) (node (lf 3326259) (lf 1044926379994693644) (lf 3326259) (lf 3326259)))) (node (node (node (lf 22541666164741) (lf 3178861) (lf 8117414150532183326740) (lf 22541666164741)) (node (lf 90068884478223274941366282) (lf 702640712478588944) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028197556295) (lf 138546787581992) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936101522781798452) (lf 122606955888682) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10805715081) (lf 89620666875928) (lf 108858899480612) (lf 10805715081)) (node (lf 31339638579237) (lf 85764859985944) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357961242) (lf 1080962874132398132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054572732) (lf 1044950569250971730) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85232590957988797898440714) (lf 13087014952) (lf 1044928579286925354) (lf 85232590957988797898440714)) (node (lf 31339638497305) (lf 113256140750872) (lf 31339638497305) (lf 31339638497305)) (node (lf 1597603) (lf 138546787582048) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 6789203534629336137736) (lf 3293461) (lf 3293461))) (node (node (lf 2214830097) (lf 981884785264377910) (lf 2214830097) (lf 2214830097)) (node (lf 614467) (lf 9298239962830412316700) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 801722103908155412) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309885) (lf 882806686598234124) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 101162317971468) (lf 155653)) (node (lf 10805813393) (lf 112163273785402) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 102258474057768) (lf 1728707) (lf 1728707)) (node (lf 110016824881924623630630956) (lf 846758098034458644) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9740061028098481635332) (lf 3285391) (lf 8117450179329202356244) (lf 9740061028098481635332)) (node (lf 1053937981793255562) (lf 79167790317584) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998051014) (lf 981883680853491756) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104664461493) (lf 1004410480989077554) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422740499) (lf 13086588952) (lf 1098999263142838308) (lf 3422740499)) (node (lf 64325524299827) (lf 981870486713761816) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407790235) (lf 112162400550966) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056863) (lf 1099000918718709842) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 13087211560) (lf 8560118010396182773810) (lf 12550627475)) (node (lf 12416639157) (lf 131948912230424) (lf 12416639157) (lf 12416639157)) (node (lf 7047258181) (lf 122607895044152) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 7231952413996934955016) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1204363) (lf 3211601) (lf 134148204101644) (lf 1204363)) (node (lf 29140078338053) (lf 138552156323875) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736550504384708614) (lf 837768490630152232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194319) (lf 93464864047140) (lf 16175194319) (lf 16175194319))) (node (node (lf 80396297311661228071944203) (lf 3506553) (lf 909818389160312868) (lf 80396297311661228071944203)) (node (lf 25841409253391) (lf 6641611572038928285712) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668972421186) (lf 13690994732) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077753) (lf 122607895412792) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29139004465171) (lf 138549404860440) (lf 8117396146029278461990) (lf 29139004465171)) (node (lf 93091568025198314593222676) (lf 98959536521240) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16980353243) (lf 102262635233338) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 765686706262343688) (lf 2023647) (lf 2023647))) (node (node (lf 51129237020685) (lf 13086933036) (lf 8560136028093227171896) (lf 51129237020685)) (node (lf 138001260044443) (lf 112160655343644) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449927751) (lf 1004403881100640264) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 8560280116893024223240) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 8560036929110215540756) (lf 10000343173)) (node (lf 127005875364007) (lf 13087211616) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081278475) (lf 102261024309288) (lf 50033081278475) (lf 50033081278475)) (node (lf 140753663541480) (lf 127558314950692) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887652997286160605194) (lf 3539327) (lf 828760191729549348) (lf 9887652997286160605194)) (node (lf 1433745) (lf 8043618164838932889616) (lf 1433745) (lf 1433745)) (node (lf 16443400341) (lf 131949449314348) (lf 16443400341) (lf 16443400341)) (node (lf 16980598971) (lf 990899676537126980) (lf 16980598971) (lf 16980598971))) (node (node (lf 810733704834072708) (lf 112160655564828) (lf 6936777505910978658346) (lf 810733704834072708)) (node (lf 1098981675520925844) (lf 819754091852234776) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8657838173) (lf 119860458618970) (lf 8657838173) (lf 8657838173)) (node (lf 3285391) (lf 9002677715489687502856) (lf 3285391) (lf 3285391))) (node (node (lf 990895282651873428) (lf 878304193596047406) (lf 1044936275868319800) (lf 990895282651873428)) (node (lf 68723570745373) (lf 783712105122873372) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129454243881) (lf 81370235961356) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391789) (lf 107756703219724) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 6936804515414115024916) (lf 11208351879)) (node (lf 10920940896786378440740) (lf 79171279847440) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 121509793849541) (lf 131948912230440) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056519836713138) (lf 122606687453222) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 927820693310300176) (lf 882808885621522468) (lf 13892706439)) (node (lf 102816485367955) (lf 1080943082923016208) (lf 102816485367955) (lf 102816485367955)) (node (lf 12618104422856248672278) (lf 112162266415156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658288700) (lf 122608834936902) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330428900450345598996) (lf 95668450738216) (lf 7453367404769078444074) (lf 10330428900450345598996)) (node (lf 1107986675685277862) (lf 112162668757016) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1876163) (lf 119853210615894) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 8117315064743311228936) (lf 3293453) (lf 3293453))) (node (node (lf 1319063) (lf 981891933230809140) (lf 990899677409542212) (lf 1319063)) (node (lf 516151) (lf 927827291588378652) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 122610311200780) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 882798990016725004) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 1044938474622779404) (lf 155659)) (node (lf 303139) (lf 102265520914490) (lf 303139) (lf 303139)) (node (lf 1459221259480481796) (lf 119852807585832) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314358828) (lf 1004410478975811604) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731907717) (lf 3457393) (lf 9002902902068126203924) (lf 9731907717)) (node (lf 24741897609229) (lf 981863889644093456) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 1135006070465789996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147495) (lf 1004423675128807474) (lf 8121147495) (lf 8121147495))) (node (node (lf 82814444134824463330082835) (lf 107214463729688) (lf 6789167522324991524902) (lf 82814444134824463330082835)) (node (lf 33538930286629) (lf 1134992876326060056) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029609626) (lf 100062001283126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 122610311331932) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 107214061027372) (lf 8117414167024857743410) (lf 14698373275)) (node (lf 67624059232299) (lf 1135026961187029016) (lf 67624059232299) (lf 67624059232299)) (node (lf 7315693605) (lf 122610311200831) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 8560117987306438590472) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 828743699055018004) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1080977171206242382) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630405) (lf 1080962874132037672) (lf 1630405) (lf 1630405)) (node (lf 16040911055) (lf 122607894986788) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 3375485) (lf 1098969576328445988) (lf 13624369291)) (node (lf 11142328850567594852390) (lf 6862999522521609830416) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309248211) (lf 113256140750892) (lf 16309248211) (lf 16309248211)) (node (lf 13872496543863466164280) (lf 1004411581171810364) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182728842672787832836) (lf 107212853018652) (lf 7231970444888118886438) (lf 10182728842672787832836)) (node (lf 103915996995733) (lf 5771722776) (lf 103915996995733) (lf 103915996995733)) (node (lf 16980353229) (lf 113263388573774) (lf 16980353229) (lf 16980353229)) (node (lf 8658067569) (lf 990866690986311688) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127537679366701088780) (lf 131948911886371) (lf 7748515317645549535288) (lf 85837127537679366701088780)) (node (lf 1126003273486385306) (lf 85769960357916) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6912794663) (lf 1004411577682149384) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 81366276538380) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3539291) (lf 7231889370199221420052) (lf 1006706695)) (node (lf 1035927981061849222) (lf 1135039058432458864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328519691862294538) (lf 113263388508200) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896979) (lf 134155384815652) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154255887) (lf 13691805731) (lf 1044932977064558628) (lf 3154255887)) (node (lf 1466419) (lf 927853683088670736) (lf 1466419) (lf 1466419)) (node (lf 2007237) (lf 819750797746552878) (lf 2007237) (lf 2007237)) (node (lf 16846250171) (lf 107759387836479) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175955) (lf 981891931620196380) (lf 7231952432688632627242) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 981883680853491736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 138552156323936) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 828737101985251336) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 981880387217866798) (lf 8560172059089269456956) (lf 778273)) (node (lf 12685107381) (lf 810733702887145500) (lf 12685107381) (lf 12685107381)) (node (lf 13282196226605860044900) (lf 122606686879756) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408175) (lf 127550328438796) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3506535) (lf 8560117993903508357140) (lf 13356032135)) (node (lf 32438747504683) (lf 702640709391581200) (lf 32438747504683) (lf 32438747504683)) (node (lf 14765629642) (lf 119854821228584) (lf 14765629642) (lf 14765629642)) (node (lf 68727329415221) (lf 882798991828877354) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9346855575561) (lf 89619862126608) (lf 1044938474622779428) (lf 9346855575561)) (node (lf 6863008549520194945170) (lf 1080943082923098128) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398278219) (lf 927840485727911988) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 1004423676739420234) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269787) (lf 100066497314856) (lf 891806191956049962) (lf 1269787)) (node (lf 1515577) (lf 113263388508184) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 131949449314390) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 6789167505832317108232) (lf 3440913) (lf 3440913))) (node (node (lf 1269903) (lf 98964100112436) (lf 1269903) (lf 1269903)) (node (lf 2105533) (lf 85768350122012) (lf 2105533) (lf 2105533)) (node (lf 109412288176133265261412394) (lf 134148203995148) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359035) (lf 1044928579017981964) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 107759387836428) (lf 1138821)) (node (lf 1368227) (lf 1135009371618508858) (lf 1368227) (lf 1368227)) (node (lf 13758931077) (lf 138546786959400) (lf 13758931077) (lf 13758931077)) (node (lf 7584211023) (lf 1004418175557320724) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812045835) (lf 3195253) (lf 990873289130475540) (lf 1812045835)) (node (lf 59926403964941) (lf 1134986279256391696) (lf 59926403964941) (lf 59926403964941)) (node (lf 7584096273) (lf 100062001020972) (lf 7584096273) (lf 7584096273)) (node (lf 7986798647) (lf 1099000916571226162) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 13691543576) (lf 8560054953404329705510) (lf 12013723795)) (node (lf 64325255864357) (lf 100059182333976) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555816989) (lf 1135007169977974838) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 127558314983528) (lf 2105595) (lf 2105595))) (node (node (lf 33537051025429) (lf 102265520603180) (lf 9002893911361545863218) (lf 33537051025429)) (node (lf 103916399648939) (lf 131949449314328) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443580645) (lf 122604673400840) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 7453331357280361742344) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 945837291111481364) (lf 2483101701)) (node (lf 30239724216359) (lf 10939531350) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630345) (lf 927841584031383592) (lf 1630345) (lf 1630345)) (node (lf 62129856946281) (lf 122608700391460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740152582155) (lf 3473789) (lf 882798990016725028) (lf 24740152582155)) (node (lf 11745452175) (lf 8043591143241168617488) (lf 11745452175) (lf 11745452175)) (node (lf 1728709) (lf 131948912230444) (lf 1728709) (lf 1728709)) (node (lf 8389615731) (lf 1044957721713770556) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182836931263069331460) (lf 878297595318222876) (lf 9002857875967457067046) (lf 10182836931263069331460)) (node (lf 134702859493557) (lf 138546786959384) (lf 134702859493557) (lf 134702859493557)) (node (lf 1135028616763637916) (lf 113263388852302) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8657969249) (lf 666607514057605128) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572230805) (lf 13087211564) (lf 7453376419664914595896) (lf 121506572230805)) (node (lf 33539064504349) (lf 927827290380140572) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257863) (lf 990866691188293640) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 882786895388639244) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 9002776801278559600660) (lf 2617368583)) (node (lf 57727112241189) (lf 79167521751056) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314784459) (lf 131955086458920) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577896691) (lf 1004406082137194534) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 89619861667856) (lf 882806686598234148) (lf 5301985295)) (node (lf 32439284424723) (lf 1080976070419546128) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832672917) (lf 112161863958574) (lf 14832672917) (lf 14832672917)) (node (lf 68727732084845) (lf 1099000917779185732) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159239) (lf 1080971123422527516) (lf 828755797172748330) (lf 12282159239)) (node (lf 135802102669491) (lf 1135006070465789976) (lf 135802102669491) (lf 135802102669491)) (node (lf 843843) (lf 113256140816462) (lf 843843) (lf 843843)) (node (lf 3260681) (lf 990866690986508296) (lf 3260681) (lf 3260681))) (node (node (lf 778267) (lf 1080959579020197934) (lf 8560199080687033729084) (lf 778267)) (node (lf 139100906021045) (lf 927853683893977116) (lf 139100906021045) (lf 139100906021045)) (node (lf 13282196226605860028456) (lf 122608163454988) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522863) (lf 828753594659684364) (lf 3522863) (lf 3522863)))) (node (node (node (lf 22541129293831) (lf 3309929) (lf 7305757411287486660628) (lf 22541129293831)) (node (lf 58827831877675) (lf 6862891436130552741904) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 138546787385384) (lf 5302214727) (lf 5302214727)) (node (lf 13724936103172250681444) (lf 1004423674591936554) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 2214731785) (lf 107212048367632) (lf 107759387836452) (lf 2214731785)) (node (lf 8929061901273685835922) (lf 9298239956233342550032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 1080962874132316212) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975676) (lf 122609103372362) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959644179) (lf 5771911208) (lf 945849387484594218) (lf 3959644179)) (node (lf 31339772715033) (lf 13691191320) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925283) (lf 9298239996915272777818) (lf 1925283) (lf 1925283)) (node (lf 3490067) (lf 8117333079141820743688) (lf 3490067) (lf 3490067))) (node (node (lf 1826959) (lf 837769597188259894) (lf 1826959) (lf 1826959)) (node (lf 1597507) (lf 85769960816668) (lf 1597507) (lf 1597507)) (node (lf 16846250155) (lf 747678908379611156) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 846774590507466764) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 120953527566348) (lf 1138823)) (node (lf 24741763391493) (lf 119860459233370) (lf 24741763391493) (lf 24741763391493)) (node (lf 47834057990151) (lf 1080959575597105192) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927727) (lf 122605479493652) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033287691) (lf 3375481) (lf 765703198936973348) (lf 5033287691)) (node (lf 59927477723149) (lf 79171280011280) (lf 59927477723149) (lf 59927477723149)) (node (lf 184725470445584) (lf 1080966172666970156) (lf 184725470445584) (lf 184725470445584)) (node (lf 135805928259766) (lf 1004413779926663224) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14161436819) (lf 131954482479128) (lf 9002812839971183280166) (lf 14161436819)) (node (lf 64325524299797) (lf 6442778648) (lf 64325524299797) (lf 64325524299797)) (node (lf 1567305453124927516) (lf 8855364999165921312826) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2056439) (lf 134155384815724) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 13690757164) (lf 9003056040948131495986) (lf 18143888187405)) (node (lf 138001394393259) (lf 783712100156768284) (lf 138001394393259) (lf 138001394393259)) (node (lf 7449944167) (lf 122604673597448) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 9002857859474782650376) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 1098959680723779604) (lf 4630618117)) (node (lf 56628540153895) (lf 119859854639194) (lf 56628540153895) (lf 56628540153895)) (node (lf 1908873) (lf 100063611633704) (lf 1908873) (lf 1908873)) (node (lf 8657969257) (lf 115455096930340) (lf 8657969257) (lf 8657969257))) (node (node (lf 24740957921293) (lf 3383707) (lf 990885382684229668) (lf 24740957921293)) (node (lf 96218744414351) (lf 9297969740255699828752) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482323) (lf 1135026961187029036) (lf 16443482323) (lf 16443482323)) (node (lf 8255135803) (lf 1004411581708681284) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516339626117) (lf 878301993364799516) (lf 8560280133385698639910) (lf 99516339626117)) (node (lf 1098981675520925874) (lf 112161863352344) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 778327) (lf 131955086458966) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 6936642379230459625480) (lf 3162371) (lf 3162371))) (node (node (lf 846764701413228692) (lf 878300895061114926) (lf 909828287046959160) (lf 846764701413228692)) (node (lf 68723570860061) (lf 1080949679992438812) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 74774039224328) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 93461307228172) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 8117369114535909539860) (lf 9597689991)) (node (lf 31338833158153) (lf 112159849906192) (lf 31338833158153) (lf 31338833158153)) (node (lf 8043708269824413548682) (lf 1080977167783411752) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880243) (lf 1004418176765280294) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 783715955024183312) (lf 990893079265738788) (lf 13892722831)) (node (lf 92487031319405306755432466) (lf 8855364976076177129488) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426781003847) (lf 819754096281436212) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366077) (lf 990900776048754758) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 18143619751945) (lf 1135014318951071772) (lf 8117414162626811232298) (lf 18143619751945)) (node (lf 100617327796375) (lf 100062001020952) (lf 100617327796375) (lf 100617327796375)) (node (lf 106994141370981130044981282) (lf 1135020364117311566) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440907) (lf 6272640657369000624136) (lf 3440907) (lf 3440907))) (node (node (lf 516111) (lf 1135014320159031342) (lf 9003002003250161090620) (lf 516111)) (node (lf 16980091037) (lf 1080976071224852508) (lf 16980091037) (lf 16980091037)) (node (lf 1925227) (lf 122609103093772) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 91266713174028) (lf 3391797) (lf 3391797)))) (node (node (node (lf 22541666230281) (lf 3195245) (lf 8560136008302017871892) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 702640713149677584) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 43435743043599) (lf 112161863352364) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250566708) (lf 1099000916034355242) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 87970662170760) (lf 107212852920344) (lf 1044946171204288548) (lf 87970662170760)) (node (lf 31339638579221) (lf 783712100156669976) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 98964100350004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609204125884) (lf 1044957723190165586) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10537361555) (lf 131948911853603) (lf 1098971775352274986) (lf 10537361555)) (node (lf 66524279119913) (lf 1080977167783411736) (lf 66524279119913) (lf 66524279119913)) (node (lf 8929278100447367282850) (lf 1135039055815180400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 6936777487219280986120) (lf 3326229) (lf 3326229))) (node (node (lf 6509830173) (lf 981891933365026870) (lf 6509830173) (lf 6509830173)) (node (lf 680003) (lf 1134992876326813724) (lf 680003) (lf 680003)) (node (lf 62129722712109) (lf 1004400583371014164) (lf 62129722712109) (lf 62129722712109)) (node (lf 3350935) (lf 891813885987192844) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 1098979471933243404) (lf 90119)) (node (lf 1319069) (lf 927848738104918074) (lf 1319069) (lf 1319069)) (node (lf 1613893) (lf 13690568744) (lf 1613893) (lf 1613893)) (node (lf 13429734148749317144620) (lf 846758100181942292) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9740061028098951421958) (lf 3375473) (lf 8560172037099036901396) (lf 9740061028098951421958)) (node (lf 1053944578863022218) (lf 810727101253877776) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999912930287337614) (lf 98962489376812) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549813) (lf 1004411580500721714) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570224147) (lf 95668450738200) (lf 127550597431332) (lf 5570224147)) (node (lf 29140480991253) (lf 85768349646872) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 112162400632886) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 1044957723861254236) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 138549404860456) (lf 828760195219259442) (lf 14698111123)) (node (lf 12416630964) (lf 119853210615832) (lf 12416630964) (lf 12416630964)) (node (lf 7047258149) (lf 122608834625599) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 7305739390291907379208) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3244369) (lf 747678904554389524) (lf 1597579)) (node (lf 55528894341157) (lf 138552156905596) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843527) (lf 112162266054696) (lf 15503843527) (lf 15503843527)) (node (lf 16175194287) (lf 122606955348004) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 3539321) (lf 990883183660941348) (lf 11476787339)) (node (lf 61026049810447) (lf 918829991159250960) (lf 61026049810447) (lf 61026049810447)) (node (lf 12470404365078690807826) (lf 131955086458924) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710259515496) (lf 1099000916973879352) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 15944596496389) (lf 138546787147800) (lf 8560118003799113007142) (lf 15944596496389)) (node (lf 103916265447603) (lf 100059182366744) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832853149) (lf 1080966173204283450) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 828737101985054728) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569877) (lf 119859854393388) (lf 846777892263657528) (lf 51131384569877)) (node (lf 846779546229620890) (lf 927827290380107804) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7449927719) (lf 1004406080123928584) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 990866692060708872) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 9002758786880050085908) (lf 13221666949)) (node (lf 819750800901554310) (lf 138549404860512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328519692063694914) (lf 1080966172666970152) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1990771) (lf 7248535588) (lf 1990771) (lf 1990771))) (node (node (lf 9887652997285959254020) (lf 107212047671312) (lf 846774590507466788) (lf 9887652997285959254020)) (node (lf 1974447) (lf 837748701971038224) (lf 1974447) (lf 1974447)) (node (lf 1810629) (lf 1135039055815114796) (lf 1810629) (lf 1810629)) (node (lf 16846315739) (lf 1004423676336767044) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 112163273539612) (lf 7453286339975785627690) (lf 1237015)) (node (lf 1499191) (lf 837768490630152216) (lf 1499191) (lf 1499191)) (node (lf 6510321697) (lf 1135026966556016730) (lf 6510321697) (lf 6510321697)) (node (lf 3293443) (lf 747672307484622856) (lf 3293443) (lf 3293443))) (node (node (lf 990895282853224596) (lf 112163273687086) (lf 9003056044246666379320) (lf 990895282853224596)) (node (lf 11658617006051033448476) (lf 918833290499489820) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 66527500754985) (lf 122605478772748) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457325) (lf 108856349065228) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 7231952420594004721684) (lf 13355835527)) (node (lf 10920940888539839889416) (lf 1080943082922508304) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 120960038027460) (lf 138546787303464) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007157) (lf 1099000915765919782) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 927831143100301328) (lf 891816085010481188) (lf 13892968591)) (node (lf 133603213615283) (lf 1134986279256768528) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104422856248573974) (lf 1080976072835465268) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672121417788) (lf 1098987168514957382) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330428896601853558792) (lf 107214061027368) (lf 8560172049193664806954) (lf 10330428896601853558792)) (node (lf 1107986675685277846) (lf 102261024309272) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1876131) (lf 1080983764853276758) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 8560036922513145774088) (lf 3326221) (lf 3326221))) (node (node (lf 1319055) (lf 1080971125033140276) (lf 1044942872938086468) (lf 1319055)) (node (lf 516143) (lf 8855364982673246896156) (lf 516143) (lf 516143)) (node (lf 7449960523) (lf 127558314950668) (lf 7449960523) (lf 7449960523)) (node (lf 3522871) (lf 891806189405683724) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 103361341259788) (lf 286739)) (node (lf 319523) (lf 1080966176089964602) (lf 319523) (lf 319523)) (node (lf 1459221259480481796) (lf 6442811432) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 891794096455729172) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 3482023) (lf 8117477200926966628372) (lf 79174032212100)) (node (lf 59926403964965) (lf 79171279978512) (lf 59926403964965) (lf 59926403964965)) (node (lf 7584096335) (lf 112162400288812) (lf 7584096335) (lf 7584096335)) (node (lf 8121147479) (lf 1044957721042681906) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 107214597963800) (lf 6936741474914936373286) (lf 10134659219)) (node (lf 33538930286613) (lf 2953117720) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956382669815962) (lf 1080963973643943990) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 1098999263142862940) (lf 974943) (lf 974943))) (node (node (lf 8043618171440365453450) (lf 98966985670700) (lf 8560136024794692288562) (lf 8043618171440365453450)) (node (lf 94902964506261946789871642) (lf 131948912312344) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852564549) (lf 127558314950719) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 828737105475076104) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3162451) (lf 846758097832935444) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 1080977173353726030) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15637995717) (lf 98964099989544) (lf 15637995717) (lf 15637995717)) (node (lf 16040714415) (lf 103360468844580) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3391869) (lf 801734195516096548) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 918833289694183440) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698569875) (lf 1080977167783411756) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259417144) (lf 1004418178241675324) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182836931263069331474) (lf 89620667007004) (lf 8117414160427787976742) (lf 10182836931263069331474)) (node (lf 134702859460787) (lf 6442811416) (lf 134702859460787) (lf 134702859460787)) (node (lf 14832738461) (lf 981897982155374670) (lf 14832738461) (lf 14832738461)) (node (lf 8658067553) (lf 1044909887320064008) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280084) (lf 131952334995500) (lf 8560172056890246201400) (lf 85837127663781805736280084)) (node (lf 1126002723126591642) (lf 1134992876326158364) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 108203214782563847118569510) (lf 1004413776705437704) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326245) (lf 765693303332175884) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3244381) (lf 7453250299084138692628) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 1135039060579942512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 13690912808) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255332435) (lf 1004396186532397094) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 138551552344099) (lf 97863783039012) (lf 5301739535)) (node (lf 32439284441139) (lf 112159850414096) (lf 32439284441139) (lf 32439284441139)) (node (lf 1613973) (lf 927853685101936686) (lf 1613973) (lf 1613973)) (node (lf 16846119099) (lf 107759388057668) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659603) (lf 89620667432988) (lf 7453313361573549899818) (lf 5838659603)) (node (lf 93696104730989123407757334) (lf 98962489376792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942181) (lf 131955086524528) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 846751500763168776) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 981891932828155950) (lf 9002893916859104002108) (lf 221207)) (node (lf 12685107357) (lf 819740902141902876) (lf 12685107357) (lf 12685107357)) (node (lf 13282160193960349040680) (lf 122606955347980) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440943) (lf 7248052236) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7305658333200028598407) (lf 3539303) (lf 828743702544842772) (lf 7305658333200028598407)) (node (lf 25841543503883) (lf 702640709660016656) (lf 25841543503883) (lf 25841543503883)) (node (lf 120960038027460) (lf 1135026961187029032) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727597867109) (lf 1004410480452206634) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 18143082815497) (lf 107212048171024) (lf 103361341259812) (lf 18143082815497)) (node (lf 8929061901273753084066) (lf 79172891050000) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 67626206978131) (lf 8855364995867386429492) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224719037) (lf 1044946171204460618) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1946378259) (lf 102265520603176) (lf 8560199070791429079082) (lf 1946378259)) (node (lf 31339772813353) (lf 119860458373144) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892515) (lf 1080983764853325914) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 6936741458422261956616) (lf 3457297) (lf 3457297))) (node (node (lf 1826971) (lf 107214464286772) (lf 1826971) (lf 1826971)) (node (lf 1515681) (lf 1080949679992782876) (lf 1515681) (lf 1515681)) (node (lf 16040943819) (lf 134155384815628) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 93465736462348) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 108858899480588) (lf 1204357)) (node (lf 1400995) (lf 1135014320964337722) (lf 1400995) (lf 1400995)) (node (lf 1876165) (lf 810743593928343592) (lf 1876165) (lf 1876165)) (node (lf 7584210991) (lf 1004423673115541524) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 3277173) (lf 9003001981259928535060) (lf 2885787659)) (node (lf 33538124849165) (lf 810727101253910544) (lf 33538124849165) (lf 33538124849165)) (node (lf 184725470445646) (lf 1080963973643681836) (lf 184725470445646) (lf 184725470445646)) (node (lf 7986667575) (lf 1004406083345154104) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 13691805720) (lf 765703203366191142) (lf 14161207443)) (node (lf 64325255864341) (lf 102258474024984) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605853) (lf 1080976073238118458) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 1099005860212703327) (lf 2105591) (lf 2105591))) (node (node (lf 51129237069845) (lf 107214866432044) (lf 9002902918560800620594) (lf 51129237069845)) (node (lf 103916399648923) (lf 1135039055815114776) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638241477) (lf 666607518017028104) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 8117414143935113560072) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 990873288056274964) (lf 4630585349)) (node (lf 25841275035655) (lf 13087014998) (lf 25841275035655) (lf 25841275035655)) (node (lf 1908933) (lf 100061329932328) (lf 1908933) (lf 1908933)) (node (lf 7584211049) (lf 122608834625572) (lf 7584211049) (lf 7584211049))) (node (node (lf 24740957888523) (lf 3506557) (lf 891806189405683748) (lf 24740957888523)) (node (lf 16040452267) (lf 810727104206766096) (lf 16040452267) (lf 16040452267)) (node (lf 2007251) (lf 119853210615852) (lf 2007251) (lf 2007251)) (node (lf 8389615707) (lf 103361341546556) (lf 8389615707) (lf 8389615707))) (node (node (lf 99516339626131) (lf 810737553593761820) (lf 8560172046994641551398) (lf 99516339626131)) (node (lf 134702591025301) (lf 810743593928343576) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826911) (lf 1135020369486250062) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 6124985639985762959368) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914654638229) (lf 138549404860460) (lf 8560181064089500958776) (lf 103914654638229)) (node (lf 68723570860085) (lf 85767678689308) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257831) (lf 1004423672310235144) (lf 15638257831) (lf 15638257831)) (node (lf 3375401) (lf 81371108376588) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 6789203541226405904404) (lf 4764852231)) (node (lf 31338833174537) (lf 79167790186512) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410282221707) (lf 13691191336) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846332147) (lf 1004410480183771174) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 107212047712272) (lf 891813885987192868) (lf 9731956875)) (node (lf 63225878470707) (lf 112159850692624) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443482261) (lf 927837188803641390) (lf 16443482261) (lf 16443482261)) (node (lf 68727732084797) (lf 1004413780866187334) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100065692762246) (lf 107212853674012) (lf 9002839863767970807850) (lf 100065692762246)) (node (lf 101717107859607) (lf 837769590141796376) (lf 101717107859607) (lf 101717107859607)) (node (lf 843811) (lf 981897974907617358) (lf 843811) (lf 843811)) (node (lf 3293449) (lf 1044909887320260616) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 95668451344430) (lf 8117513251714218213436) (lf 188431)) (node (lf 139100906021021) (lf 112160655720476) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175145191) (lf 107758515421196) (lf 16175145191) (lf 16175145191)) (node (lf 3162419) (lf 846767993437601804) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541666164743) (lf 3342697) (lf 7453331363877431509012) (lf 22541666164743)) (node (lf 58827831894059) (lf 918820095554453520) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 131949449314344) (lf 7449731143) (lf 7449731143)) (node (lf 13724936103172250681396) (lf 1044957720505810986) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10035172900632860393480) (lf 1134996725959720976) (lf 1098986069003108388) (lf 10035172900632860393480)) (node (lf 1482805) (lf 1134986279257047056) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 98964100268084) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345000124) (lf 1099000918181838922) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107127819) (lf 119857706909736) (lf 8560280135584721895466) (lf 6107127819)) (node (lf 66524279136297) (lf 138552156323864) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990851) (lf 131949449314400) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 8560054936911655288840) (lf 3178773) (lf 3178773))) (node (node (lf 999887088542466190) (lf 927848737836482614) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 565315) (lf 1134992876326617116) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 1004393986301149204) (lf 15772246187) (lf 15772246187)) (node (lf 3522875) (lf 1098976173398310924) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1098999263142838284) (lf 1204359)) (node (lf 55528357437477) (lf 13691805792) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736550504854511682) (lf 95665565057064) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449731119) (lf 1098959680724262932) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3424633) (lf 828753594659684388) (lf 2885902347)) (node (lf 11068316684945203691532) (lf 1080943082922672144) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728595) (lf 113263388508204) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 1004418177973239864) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7748434236364146507923) (lf 10939727896) (lf 6936804525309719674918) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 131948911853592) (lf 64324987297813) (lf 64324987297813)) (node (lf 1567320846287716380) (lf 927843785873408058) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056431) (lf 666607512983797768) (lf 2056431) (lf 2056431))) (node (node (lf 51129505521685) (lf 13691805740) (lf 1098976173398786098) (lf 51129505521685)) (node (lf 102816351084699) (lf 810733698323644444) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986815079) (lf 1004393985495842824) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 8560172030501967134728) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 6789149498030877360148) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1135026965952036954) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127556637982856) (lf 1135007169977434152) (lf 127556637982856) (lf 127556637982856)) (node (lf 13577380161132323242088) (lf 122609640030244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 1044928579017981988) (lf 80999653353768227677749252)) (node (lf 131403384971407) (lf 918834389205827600) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832787605) (lf 131948912312364) (lf 14832787605) (lf 14832787605)) (node (lf 16980599027) (lf 909834881834975295) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312389) (lf 837759151358033948) (lf 1044926380263669798) (lf 10537312389)) (node (lf 9002857885867424759956) (lf 95663954444312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778319) (lf 138552156323926) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 7231790284410349322248) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 819750800632234030) (lf 8560280143281303289912) (lf 990879889489084564)) (node (lf 33538661785629) (lf 85769960390684) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577781927) (lf 122604674187272) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 97859890610188) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 8560090972305744085012) (lf 10134560903)) (node (lf 57728185999397) (lf 927820693310210064) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634004080183119200394) (lf 113257751363624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315731) (lf 1004423674323501094) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 878297594512916496) (lf 1044936275599491108) (lf 11745222795)) (node (lf 102816619602099) (lf 927820696129224720) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 837768494790950964) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329235005) (lf 1004423676470984774) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31337759285257) (lf 2953117731) (lf 8560136020396645777450) (lf 31337759285257)) (node (lf 135801968418983) (lf 1080963973643681816) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 1080977168320561230) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 6789149491433807593480) (lf 3178765) (lf 3178765))) (node (node (lf 778255) (lf 837768497676632116) (lf 1044938474891575356) (lf 778255)) (node (lf 139100905971869) (lf 112160655999004) (lf 139100905971869) (lf 139100905971869)) (node (lf 7449976939) (lf 115455096930316) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 1098969576328445964) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79790579942186610048679940) (lf 3244397) (lf 846758101054357524) (lf 79790579942186610048679940)) (node (lf 129204361715851) (lf 8855139796094808195088) (lf 129204361715851) (lf 129204361715851)) (node (lf 61028197556239) (lf 112162266054700) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980549875) (lf 1004403883919212594) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 10939072536) (lf 115455969345572) (lf 1204243)) (node (lf 64325255864371) (lf 810733698323546136) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 1080962874669400116) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056891) (lf 115455969452114) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 131952334995496) (lf 6936804531906789441586) (lf 10537361547)) (node (lf 66524279119897) (lf 113257751363608) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876069) (lf 122605479125012) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 7231925392399170682888) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 1080963977066709046) (lf 2214797329) (lf 2214797329)) (node (lf 1614019) (lf 95660598984744) (lf 1614019) (lf 1614019)) (node (lf 68726792478765) (lf 828743699524943892) (lf 68726792478765) (lf 68726792478765)) (node (lf 3547567) (lf 909828284765110284) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p30344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1382272c53d09c913a629e84e889c714f427144e78a7a139a240c53f090111261fd8448889b0fec226444787f6111a255c3fd0955152629c8548a5bf085c97147498a821d22961c71f25854b0610a92c0a59b085c966527d8b8249f294dc5eb253549ee201927aa503198c940522f87ee48ba921c58d248549861fc9260a4db1504936448d8a861232140c21705010a1610b82848507085c14145078a82141a231c40308c51176201845c88b7100c22d520184324802243c543090d12162a184848917150c245424d842a0932124c2150491093e10a824e850f085c14351fd814e47f2176c21905d90bc610c82f0896310142584247842a091a17ac21905e90bbe10c82ee85e708641794289842e0a22215c4010855117e201845e88c3100c230450f8a82143a285c5410a1514262a085088a1b150428651f7880647da965c40125bd4abe10b92ae8af715ec9654609842a1822981c6490dc94c0602292c502894bfe0b292fd90b21e0e4508782a5f707ec05e91ff03a206aa3cdc79b03c14be6081840ea5ef16542ed92f58ad61a223dcc8a10f714bce3f2884190be21023f0c8a10fc14bc628c8cfca5df06040de52ed8cf24bae20892e990122262973c101081d4b961648abaa5c70ad40538284a5c31dec44c42c18e520b040fb52df80da170421540e381c6037c01652dd8ada008c12552db82e206ba3cbc7ff0f2d4b5e36283a88c47188c310857c9e83216444fc8a1113d3cb67cc8f2f03463d0a78fd2d71e5a069c0d48f1e9e5b3d040d18f2ca5b316dc2ed52d79e7a3ca40d28f96a5ab0184969c045011d4b463eb8800881f0fdc0208131252e103a967c985124201f447a52cd880617dc2be52cb8ada008c12652c986ea2f3a963c01b0046023a962c01f011d4b0e38c86f8a583018412652bf8b7e16ec39442db84260b6a95ec6c50755499e39b9266a5771ce41f952b98b42014c2e88085256f21d43abc8530ead4ad610a85b704914ace06682b0a56306040e152af8bee02bc14352ad8e5619c437252aba5424a9a954c5850ba14a9e108809704f91cfe14a873ea54b161420752a38bca084404b928d04fa4a8690a875ea53f350c6a885131a914a7639686e4881b00f4206529b8422028c13e473f8b1617941fb8211012e00f439f480990a620223bdc8530ef54a6632186410e514a5e405877d8ffa1df294ac5690ad61b42902c5c12409091638f871d048a0dac0f882c2a5271ce437c4889915e22c4444529187ee10362c5840ca51f03c4569528d812e492a945c58d0bca084404b924304f648543d252898802150c21547d791521f5a943cca50c023532942c0dd01f94a0e941825d04ae428a941d12104a643528f4d2830b2216348f45283a1ea162487b5281823a12c21a6c3e506991d463a88802a4ff00dc206527d86a2481293dc18302fe117293cc495091e2b323e5c8bd0f9549de42b878f91621e3a935c69124d51afe36086bf0af949d628a8ca2a4e717bc318424b842a092a902c215240949c62ca85daa4df05cc27e44898a86039c244526d8d8e12b4285485d90be2172935c3e5046a185c15881d7069d49a636692678c421ca20e3c5410d9e1ca20e2c1c503c6071a922c55d248a182a932c30b020204ca931c587045d49862d6805b0849497e129925d845a496e04192598f4e1d464558750a4af0c6c14c8230a4ab1cdc379525390fe1ea2928c83b117a1dfa927c2610459493636d860aa49700c4924c0f1018510261fb8408a48f1574922c87b1152218a921c20d00760a6c11852418bc6181a208c3f7082148fe2f282950c0d48f636e854ca4770e6c0fb5239881a182c91bc80510ff226c43f52358c660b2a919c31b0dba19ea3ded2330f791d163a288970cf51cfe13e87bd0e7e20042084817902e48ce4548800a4630694063522f8b1e0104208522d820604ca915c591063e08c2914c1fd03c215243cc88bd10a9489e09992258f561de64428778a447052c34781690d5e48863c3885f1149487e1f281490d220d3c35787df117a22723a4c6c30a15183620187488c1316dc1ab806904991536306854d0c1122562f1860a8e9317dc057845e8e83160c3a887570e821d2444a88750cf2154c2e8521d8aa2173a087c111021e07da244c62f09111bf614990bc8df71bec38a86fca3f7086419891fa8f6b150c244474d8e9a1ed290dc7b31027214c409521985660b2a90bc8a9102d203639f880ca42b22a43de5213901e206241ac745106948462d08422a41f1744439c74110e5203e3a0880ea41b182c40b88a910f5207e3a4881e8f8f1f1c4478792a417133c7e247b191521ec23dfc89b0f7d482635786748edf223c3b7520782aa054c01644af8a82037406c802d095e142c28485f308bd4816036824c83bb07740e886b907261b9c901c7ed117a22b2900c32902260bc28ffc0bd01ed47f610a82bd050147ee089865905e147e60f281eb038547de0bf818308c147d638d87190802100c24651f383ce07b40e1422d841a08b2808d1f523ee47ca7facff51f860c2480851f7a3ee43c417d9192a3eb47d418882f9061a43428fbc2ff062a431a8f9d1f323eb47d4182831b218947d68718301231147ce869917f061246a28f8c06500d207da205c3f7081547be8f691ef006200d47d651efa3da3cd401d8f1ea3db00cc01c803f1e41) (ReplayFast.packedGroup 6 0x33c406e92290a22145467c86c3089e4c3c3da85070c5a18a4256857ca45313a464583d119be0ec461780bb19fe33a45e68cfd092a2aec2478cf1260e07f439a8171264248a43e987f511220e4c38482c50c7e332c12a82aca6432f3466f817119160a3c14d81b10f1a1fb41c986bd19f24c7e294931d889e11b267bc453016113a667f8ce91a0213a467e83b1079e322c67b8cdea637113c24452b3910e1f2c3f692b3055d33de30082070e5a27bc4f5849515760b14665861704da077428885130b4e33e20eec6b90dce077445687cb055d13a65e68cff19d2340439683b119160f843008cfd0a3207f424a848f157633c4104854301ba152442c8857107e21b437387070d661adc67c844f031a121c0fb850f0836051c24f84e919ed4c66227818d0d9e1432935d26b262f07f428c86b725154c5691488b6a6231e24426530784da0b1466547c7882611c205dc0bb07ba02ec4f789eb179a33f43e385110a2a33a467c86c3261e4c1c98886f30cfe4c4e311841308ce191422a85d70af94c4655d8cfd092a33fa987c6830de54c2693b81b08f8f02ec5e68cfd26122aec0fe849519fe0ec41e882c71916337c66580bd02e209b40d887c7053d4c362668470a61705c40d8530799fa4c1c5e693090a2a33e4674841308ce113c67882c9091e33fa984d307017633a464583d1058a337c665826d08da4abc85e5307817614b467453058e7a2002981c78f0f014ace0e88392a54b187c15852a3906a201a2ffc6b709f502ee1f492a5040e0f3c05d8d01185e0ec44f789eb16a633f410092a30a2217fa951c72f0d6a4a8a952cb531a022f3467e81fd0a321cbc05d86b507624a8e2a48cf710b2215c0a58693107e21b498184e4a5171524373927f90da215a936c121037d3376404879893db218c42a49e9830633e22e2c75d10a902ee1f485c5040e0f3c6808c2f13de27ac5a980bb0a2233f42ffc51319d233e42a081830b4e2aec2ff805f011e01140df405f80ba017c0fb45ff80fa060c67489ef13d63d341ba8cdd037e060c936813f027212e4179850b0a121c7422b920706cd169e0c1928b01fa06fc06b80d9027e04e401640bb879e337c35c8c8b076227b44f4927f157607fc03e8cfd0e5e152442a885710b61f2c3f6886d0ede47fc37386010bfe33fc1638ccb019a09b415782ab01ee0e4c2d38237016a02ec0ba928d8e8e1e6293fc2c924fe1cb467f528b8306104c045808d037e11a409c8457005949fe35c82c50592332c67f826d0c020a8437387c9117149be0b9926b8a4633e2931c1e110cd17162e29262a4cf189424545c5979a3404978807116a630bc6808bcd03f20ec467e872f0a92215c42d878f0f8a21b43b7886f0b8a2aec64580bd115e07440d85265803a023a931cb53185e34045e692f103f20ec467e8cf70e5e052c2a4885910ae216c3c187c510da21bc2e28abb00fa3d540b184c70992049c7a88f5b24bf163c97645c593da27a416282c9199633fc64586170c020a84374863f04e2160c33c85c510d61572926c6250c8948e635b8884a4671cbc915c5190a9148a642e8548a43f1fdc4305211823a198c17951ff8dca162437344af81ae12ba462c5392451230e1fb923891830ddc93548bf806a497a45ec591246522ee2c4924c91630de490f48af83f647fa455c295254522a601b92a491431b04933489b87ce4aca44bc29b2515223e1fb927e911b0a5494648858a7649ba43cc3f92421217e01f922a90a70834931484b80824992114c20d04510abe1f382ae84f3084413c427d842209f213dc21104f5107e1fc841e884b0fe4212434f87ca0d3a120c20f048108fe107823e8487083c12142b187ce0ac2155c3e70555112e1fd844a86970f941a542ad87ce0ab2117c20d045d08ae106822a8463083411842dd84260b7216cc21305b11ffe020840a89530ff4254442187f21082211c3f9084512961fe84a4894f0ff425344fd8a7613f227cc53b09f11dd63ff87748fef1ffc3fb47e78ffe1f9a3eac7ff0fa91f263ff87c88f131ffc3c441e190be0782086c85f02191e5642f87949043217c41047fd90be212a3b8c85f0ee11e1e42f878682f71ff40bd40118ffa00423d7c7fd0f5d1d9e3fe87668eb31ff43ac47db8ffa1f6a3a3c8530e8d20ae429882a8ecb214c3b2483790a620da437c88f11191f4644787d08f77223c3dd47a391421e8a41fc8a1107d17b645885ec90db22c445748479162211a3f7c8b10fdd1f7645887dc8f8b22c43e24863917a218a3aec8bd0eb91d6e45e875a8e9722f43a54845917a211241dc8bd10751fb645e87ec8fbf22f43ef486b910a225a428c88510a11fe644287f88fd322143f4484f9136213a413c89b104d206e44d881a8ec7226c3b14825915620923cfc8a90f3d1cf6454873c905f22a44174713918a1c4a434c8bf0e25219e461871290cb2304389486391761c4a2f6c8790bd916be43785ae8f4721ac2d747a190da16ba2aec8650ab91e7e431855c8f3b21a42ae479990ce15720f0c7a103c11e2e3cf81e08eeb1e8c0f047738f3a07823aec79903c105ee3c5817a821b1dd4086475b8ee60432052c75d01491d2e3ad80a480231d2c00847478e8e00423a1c74300211cf639e8010a5c711c42305257841a162492b438f87c60e3a1c8c3e307210e4e1f1839289f714ec27d44e18a7a)) (q (ReplayFast.packedGroup 6 0x4c4912822ea78f010c9c64b4d969e2d342898b54a7874f0c11753c584624f0e33c93c190d61eaa9dfd2f309cd4ef60308246a7770f8c35c8862a773010c20491ff04591976330865ca76f1ae437353b5815211aa9d9c20503854ec601a825d0b220c549d7c08524b208ba9d6c051006e02143a8840aa7571a3c0a58733040205943bf87871076229427386af08364ea62e1843ea74f0634367850aa4ff1cbc93f53a581ae036401653a382e21ae41c853a18d360daa9cfc41309b54e7634b8151069d4e6e1e2826d26694e6628c81b0a72f052c34784e4a72b1f843f85393859a4e4633383429657123c595538f8776144c8ed538d8b2610423cbc3bd0f2d4e2e2898d44a7131f9c4305387a40e00b417083668f2721bc3c9538583fa05cc28a9309a612152266fc1fd19bd4e0e1bc81490d220d3a943d2871a914e068ec900d034a41f29bfc5130a322ee29bec51316194dee1008168a6f31a3c3554c938292052c649411b82fa06f208bc11b022e07da9bbcb770a322c0a9bac141037934160a4814b1a094d660c083d303794ca60c081f69ab30394312935895d335642488ae8a62f14bc994931700594dce39a86010d6e144c3734adf95be35dc57984911abd2b7e56f84950926356a56fcaef091e2b7a9b8c62f01ce122a9b7d36f198933de0708cf6a6df330424a8aa0a6431af4990536ba6d62b5a9b6c18125794dae6a584951a9d4da60f692df0759337e0b886bd0a2a0e4c66f81b0a6cf054434b81e10fca0d329b2c05104814d8e2fa8286a6c3073c1c9535f8d6e1b9a9aeccdf035d4d6e6a5851917bd4c660a98362a62f05f409c81bea4ff152493f86e4a6071f9c38941dd84da0772978c40508061422972c181038149be00f8144a4d74c0c0d54d01830e07da67fc309072133f62868cf183da1ed2674c4e90361337e3ca87f48f2f05c435c87970361322e3c18772985f07b42864b53807a104455dc0c313df1d9c40549e990e6200a05dccff25ca2d4c9378d01040e2d4c67480bb13d24ac466f49e993d20eec64549e993d20b2467f49eb838a47cc0e192f101f927a667f8cfd157627a46178d0093d32d4c1038abb19fe2d4c6748cfd092233c431280bb13de27ac0e291f3038627a4805848b02fa05fc0788429005a01147cb4cff99fe4d7455d926b19e22d4c1028ce9017627bc4f59285038a070c978c04501164d32935c48f19f933a6674852f16a544be02f808e99f33e5c897825321d530be39b8c2e999710a42434bcd9f3644cc12990ee96a733f45a982c5199602ec1648cff04122f344f789eb091e33a4678854301ba4a14045808d191649ac68092bb070e14b42098469089e11442298cf9240e00b4142851503ee061466f83b904da4572935cb5301760b2467f848f19e233a46458735058a332c30b8bcd0a3249ac1e28601201643ac98b828d19f2077498c8cdea4d71cbc5e68ce919160f14300926a96a72f3455d926f16a63402937d35d19fe1cec67e8c2f817627bc4f5849119e233a431286450bae176435f935a96a702ec64580bd078a2d4c978900a96a714449ae8cff058e332c0668c8b078a02f40fd8ce924de02ec64583c5017a30bc5a98f28a6bb125467e535b8a5a1be29acc42909154d5e3608286a6ab071437d84d908e14d4e4238856a6a314b4238534fa3fe1042999c17126654d360be817f00594cce1de9332a69705240b4534983ee0d74161534782fa04e40e053458e2e1c7437c53438c164d063b38882a67f1b241d5865d8cba1ca299ec61f055d4cee10392b0a67321cc3d349e98176144428989e903854cde39e87a504611a561de8694a66b05c4999c6b907254cbe1368392a65b219441f84e6a65304fc0df5313845e47fe3d7880a9eeb1b3c28746958d7205c41f185190e5e07f429c885510ae1fb43c7886d07260e440d781b10dce1b948ff80970bca192c080860710f648543eb879f04f60b6c34a861d10c522e6422878c8f2f1b9c274c797117102ee7ba83dd179a3dd42748ce90e6e33f44f789eb26522aec2488cf10c4a19142ec85d70d7e02ec2888515265a4c4c67c40bb99fa07f42748f750e6e02ec61783b107a20b1c6458cdf199602f40b880cd04da06c43c687930f961dbc155825301ed4cb6288867f8cfe1bca990c17909f94c7629787c6a2ef104c23551518b6e4cc27bac4e90e7602ec6808cfd26522aec2488ce919e20fa41639321079e3dd42888513263a33e2889c44f08cd3dd66458ccb19be09b46748c2f0a5e4cb499791511eea097c12891772226175c998c06104954cbe957846ca65b03c412e9000a6434ca455d84e9058e332c0668c8b07d233f42488cf119d2080c680873b01760ec45e683e10a3202f4996932f00e222bc3b5878f036205b40b98cf90d9e4c82997cccb019a30bc99788af1f161da412887cb05560a3c7d3532f8c4a30bc12e826104a646fc89285d70866092c072848aa4df01c4937532d89d2322c9948abb179a02f46808cfd0a320b1c66580cd19d2080c61783b116a649be457876b0f1e49bc0d84b5380fa2d4a313c6270c894cae2db824aa6530b242745327829605a2274c3ed09d14c960f680fca45305cc28b86b709f913a627483dd24514c8e29687c6a643113c286530f8b1a4c1e14d924324a6182a914ccff19d213a45e68cfd13de27ac24a848f1576) (ReplayFast.packedGroup 6 0x14dc1bf867109963c1c27684f11de22e1473b868d0a4207e449386f31ad5249e108814b0d1e128c0b2877f10761d74273809b00ae1cf2346c92304021ccca4089230e6608046c785370a8612a4004810702ca1dfc3c3875d114a1abc3468691084a3b849658e63054a090a424ce191e320b74324858f0822201c43586750fef249ca4242dd9ae63c642c78411100e21ac40087d71016248c6c785370a823bf420292811d1e015425c8e1880ab192c3be858f07ee0c2c42581010cf619e40fc81730ca20b7416d851709f60ef40a48849109a1f843fb87752706015499a4d739e32163c208880710d6202c3be88010fae0fdc4918d8f0a8235cc77e840525023a3c109864b09663c1c25c8e190616212c080867903f2065c16d8d570a3219ea6abc5370a82150c6b28d5702a24e5c0699487907e1dca6b9cf190b1e1044400882f0c9212ac0818e191ae652162658f06a5ff052c100872f25fe15226b9c9231e32163c208880710d61924400882f094a12ac0818d731e29520e1c092229ae714442c784070e421c6c2a086db0de635cc33d867504020dfc3999481a44601c49d5481b8bc620cc41a881b100e11340019290a8fb018c94454778e8a201aa17cce5178e14546714adb81e211d456d52e1882247fca1548bb852a22ea936c5410a86117422d80250ae212c275ad42f10152e3626b86f4970b15042a18b79815e17dc2314b4d8cb20bca491c9230a222d3436984cb098e12cc2648b851c323b2c77e8f1902060104324922f1002202c417877d095604c435b82f716f222144228f151bce215436c819d0a9251da23ec4df09ba11f423d926296f3248c2638b79088211aa5c2c4cb098e12cc2648e191d963bf478c8041245e040c5c24b4d969a2de6393871b0c8a2de45b88b83891e2dca5bcc54316d92d3649184c91699034e06880d30e792d36491852d172614bc58681fd1706386478c8b93124614445bc8b990d1e1ccc2a48b4d10b20c5c44f86ae9707132c4914b4d898e12cc7658efd0082163c081864925c1248e0f481ef0a823c1ca3e8b05037e13447838f191246249e36d8f14924749b470c8f070a8251f45828de729022d3478c819116f2150c5c68923124e2e0409c8e45061200ec747947f1dfa128c2768ef11d6a0bcc2b5857108c6024400e80af251239dc770828d279e10745c14eb59e0e51f4a408b4d1e3239141848e8f1d6a379c1ca8b35051a39da75acf0728fa52045a68f191d6a0c6c7225481a4da3864783854128fa0504582526d83d23c1c2a0947d160a07bc9364b4d8a822d32a3ec7210e361bcca3e8e191e0e07a40f78de7037e06949868b02a8ff1504a32547d89a21c8438d86f2a8f714545b7547986d60e1a970c13125c219eaa3bcb93169e19c45c84b05960a51dc5c38519171951de28a8517172551d61ec8141038151ce2688e18a8e31c8438d83dd0df14cf606a933c9a7f150469c85131a7d51be390871b28db1a1c379546ba8ca136aa34c0431c892e1694b812c8ea71d8c3a94b838ec61d0a5bcc54316f22e0ca34848f170951a6393871b0c89519e2a080ff020604046f08dd10cc612c2a32c4052501518e18f822ea82f200c439880b0eb2200440694169bb7376c9658dcc8dd31cbc37454618d9e06341d6541f8b16507a328c6510d720b729bec3d525792c16582937d160d27a64f485cea64b078c992545f80b608faa2ec2b30495506604c9418a8b70a6c42f545990d21fbc1c84f79851a3de29eec0990bc64f72913c297244d515e2b88286a8ab0e549574837892214723ecd425106e1f62a29c7230c89514625480090849513e923943ea89b1b0c28352278632068c9138230a8970acca24c2850ad2092aa23c5f708c151162c09411267208b2a21c099018551062f1943f8c76181aa1ec39505e550ee04c85e3089550e62d08053084550de2f28295254d50d61a8824ca8671b1437a53658b464d92a18c35105e150be3be81308d0b1a1437a542d815a02bc1d6542b808608c2906c0990bc648342255429807600d4795423d8b22192c11782db0fae1e9211dc20f047608f4946542783621abc44f8790a84b042c32984aaa7c34f8443347db85ba1f6c3ce4055841e026c02a80108e9b1d34405542382be103aa10c5e50c0d507e20892370c0d01fe028815f00fd50763528678a6234c440b4541b853608b245dc5e511755066276844ca82f168402985cf0106124c21154158456504e9298606a823168431d85cea81f031c28b8894a56f020c95b85cea81b11d4225540b812e1eb4a04c7652495501e2d085cea427484c2255405820604c2a01c315045d500601b84110ea2020a9ffc4b30a194ff64098798a7f7098c01b880b10061d64439808506f24aa29efc28327be0a029fcc7e10ee54fde0a5937927eb48840b253f380a602129f8c03f02be09749d753ef8ae21a229a7c043269e08ba9f6c2ef05da15ac00f824ea7d7025c06153e98bee02bc14453e79082219a9f2d3390b9d4f8e2f2879ea7c314fc06a81e0a44b00fc189815f24494f7e2b4801d049d4f763d287ad0f52485c3b2887f0896030c2498606a7b7168420f53d98132492a9ebc1a30265047608e866305e9181643f8604a7ab4f3406153d38c2e0ab49e8c7d50e254f3e04b80c6a79b1d8c3d452f3a5e64e72912c131244a214a9e5c03f2793))) (q (q (ReplayFast.packedGroup 6 0x202c401880d0f62485c3ac876710e6113422580ef09e603cc0838edb259639742d1805126ca08fc9d685d10b9e1a4430b81490d4613d2083c5a100a611ec0838424834300f4a0c88170821053e0bb8585097236cc21a84111db6200490b940c81a712e40698eeb0bc63c02083c5d1010a1a7c35193e7272d03b62c2804d01da5004079c2611c7d034e2ac85511c321484007803d02ee161429b854308222004417814f1b123bdc20f8daf01a6509425284ab001a002408480f3020e396c965843e81df00f40d080ef0181041e40087b1007a096c9b2823f09fa4fec06a936681e715042a1881e81a7362401e85850822200c43988010f6220342a885370a861aec27880d328723b5c9658e5b00a2096c9b2823f275a1744a0085cf0d22185c0a486a301da03bc93140d389e21aec6c4803d0b0a104440188251002202c2ad83f70a6e120408384df09461374069809701e5137e2348d3a89bb150c251883700223b5c02892cb1cb503ce30c8d890a6e11a46a5869f0d46219c43481e10bda03cc31d849c820f20bc2ac81070952052c2348b708903186427886bb007a1614208880710d6202c3b38801105e20342ac85130cea1a7c351886710421374240854709be35c226ec0d10f31107e290814f1dee362470c800f007a05dc2c28411100e21ac400882f101a156c2ac855107ee14dc038881d0d7613c421a8ed7083e18646b884a309ba137c06984690f12144c33a86a310ce151e2a381e08f1314dc5b88d4b0d4a1a8c0b387138f121c4a6b8c5590aa2514241bc4a3083a1cf23ccc03d0a2a1e6220fc4351dae01c46c485370a86107c21184df00ae11a46988b6d0a8e322c0b1481d807a1614208880710a221ac4058767100220bc2a08543284a12ac744800d01fe207440fc4691a5d20760228541103e1a9474e832908d205146a081910f331244060414f8a42178c78e85590a423864007803d02ee16142088801105e13b425584a5029e03fc90b8099089221242f5880310e6201c428886b10161d9c2ee85510f32207441b86750dbe35c46d18da71b42207c1ca8015050d35c62c282610ba120de35284690a8235049d58b6e903b02642a08071008a207c34f86a508d22dbc0b384750efe20ec27347998a423864007803d02ee1614208880109da485c04c8449103a1e6240fc67905ee05140c888370181207621a84751c6d1e662908e19001e00f40bb85850822200441784ed242e0264224880310e615443cc85cd0a82123c6b8479982ee1a8c34f85591b023a3a007c4b902ee3b0476a8ec30b0619247708e7709da0feca0c881d103e20d43cc800f09553b862a185a30b423b2e72b92cb1d793a3e2f385370bd2219c42084ed094a12ac0a784e7083610fa27ec1a101de13f40604e778bc63b4227ac4f509e6498a731ce6525963b92722c5431cce4b2c7744e199c3212e477c4e198a423bb40bb8f111c32133c76385830822200c4398801101a379c6c685370a82150c72286a51cc610d42348edf08ea2db46968d2f1a62108c0a5820102ca13dc02b8c8a9cc714840bb8f111c32133c76385830822200c4398de703ea07a42a18db71cc6173c23480fd24f24a3a722c1771bce160c2e88e451b6e398e1308e429c8b3bb42a1843508d23b7c23a8d349c3300f42678ec69bcf150c2d185a11b77397c9658ede8a43134470b8e130a4238726c7c587007608c2424c4ed2849148604c81770b02178c4248e150982383401e84111002202c40292170ece21fc22685211ae70a6c6f948498bc60feca0c9217100210342668e0c86631964089833105e5148604c940e82ef379c0bb8e4505363c520bbc177099221246b9852103d207bc2a081bf177135ce2688176909305dca398de702ee06944244beb8b2650aa491c017258921262648f068a4314847658de7007a05dc25b84c909a23bf47838e1909da06947788b851cee3c543fbc2950ea74f3c4f792908b8b1a9c44f88648a4313340bb44fd8ea6020a23fc05b0b5a108a0bbc1771d9610e40bb8ecb1b76131c7838de703ea07a40f784cf1c3206fc0d280fd01e2104c53b42dd88262b320bbd4691e32163c20389230822201c4358d7305ba127c32485210242040c23f86750cf20c5c094831d09b605dc36c8f1482ef1044400882f0952202c28886b702ee14bc2e28de71246052c3b38d8f0a6e13f45fa45c589ee05e47788b851cee3c5439f8de682ef144435b892302961d9c6c785371bce352c100854909fa215c0bb84f710da031c77886e7052a2e1473b44fd8402152442c88550f0621143ae816909fa027407680c088ff248c78c82dd0c92163c2088801105e148408184a90296048424f8d7310161d9c20383f71b1e1a3c26d851108fe0c5c33881290fee3bc427b85c51092256610089278e6615247a086ae909335342988bda8b8b144429b85430a5a14bc5fb8beb12b20804399854901a617123fbcb851cee3c546f3868d852a4f3a23fc511124619242c78411100220bc08184a90d1e052c403886b10161ebc3be92171b1e14dc916867b03f21adc395847f0d5e0e041178e4488ff05cc452889d0ffa07844318885013a11fc2f3844a8a433c6416e86490b1e1044403886b1c3214843fb867a8a43212470c8f1905ba19246b9858f0822201c4288801105e1ec4406840707ee248c6c787210e36) (ReplayFast.packedGroup 6 0x391420888010fae0db42cf85530b3639646c492c1117e362c743865906560bc400f824c9b1701042088801105e1f5c080840f05b605641a787e5096e21045f184e7095136261a383511d0e040416d4d759afe01046ba841e9b0f150c6c392cb1b0535d62a585531ae935fe2d085a30a96154c2e1869f083e13440218e451aeb4bb420885c7262535c672c8adb80c250d2512cead2596395244cce87259639423a0c5a30b4221a4512947f15b622fc3a0803317c6040c44c4be38a8639749658eda8e831d0445dc5c3103d1d062e1874111761a7a3a0c5a30b4221a472286a515b622fc131803302be2264004874101092b6e2d185a110d2152c2a988bb029e2b6c5f18e450d4a10e49768ee097c7289445d814f099a3b84a3f85a1086a2f8c76d4cbd8a8633b426485151bcd2f8e56d81030b4616842648de717c604cc0d2883697c7152c3bc880708212b6e01f841e944b168c2d088690b3607cc39283671176053c5128e5915b600cc9608dac95b7168c2d088691176053c5128e5903e61c941b3859b258222ec0a785a10b4621a45128e87020222fc44cc15f0b42168c2a58553284604c4770877b099a2264a0e8e44944b168c2a58543259610d47288d9f085a04040af840f1dc122fe2a18dad2596367a45dc4d1083e168c2d088690a96154c72286a5099e3b8402192ec90d3150c74d92cb1ca520de2a18dda90431ec43a7441f8a86107a40fc4d10d3d207602893ae8fb7132c6e347999b9e2e146ee4789901a4982389c2110b024f8a35dcef509da3c0234fc00f1b8d14862908bfa8987042c32987da801f003c0698df2801f130c069800f02ee2e1471384cb1c861a7c2678e348d3f179414a80970b020fdc01e84c51c9a12e471f840d0e7e20044058805071220bc3b3887f0662031c3058e2b0a2e509227ece712596393a26fc4d11c8913161fb88bb246e1032261c0d31c91110e324941c884b132c23840d3801e2e1420181770a82161c01d84f309fa109470e844301a63c0494084c31d263b4426284111e3a202c18487af1b1d110e2a185a30b42398a069cb8509e600ec26f8dbf0886098424087ad0eae034a26fc5410a8608342c38b8509e61a7c26f85dd08b600ec389822d0f5a202435d47138076161c12a8e6525aa03ac9f5876710161aee20884131da11a7e5c284f30076161c3af87a5045a120412a8dbf1cca4b5407593ea8a8f00940a244df87fa48543cf92a70ca619241c48e9306623c72212c4fd001e2e1427981770b0e08342f28425029e137c70a81770e4e1c6c32285468ceb014445f44df884a13f40078b8509e605dc20187270e3607a40f78541250249b46fe86751c1a119470b81bf0c76191426f8bbc8ceb053c01d858707ee10442f2820d1002202c90a879f0f5e50dc16992428a8f0ff42a0863b289e32d42508cb8884b13f400784250a8d17b6405876727d5151e2a0854308ba009400a8b8509e605dc2f285870a8e1ea443f943e8a8f179401d858724860bdca1f88810eca4f3c0c88144884b13f42f2800f170a13cc01d81770b0e10940c88546884b13f42f2800f170a13cc01d81770b0e10942a3d3cf0ece220ca1f4425801e109427e45219aea14546bc44258a4217945c284f3007605dc2c38547099617945c284f30b0e50fc2f280970076161c39081f30e361c9443d8883242a1ebca1b827b2836490c24083890546097c12a82f707c20fa43798e531b4a0cc403084248a8f1c8438d85410bda1be475985471986145465e45ed88ca3aac2f4d43f246e10422a3c5410a2e4dfc65b4521970a13cc0bb87270e361914290863b177914862f28587287e21ec44192150f5e50dc1da924289fb003c5c28df9170a05dc2798587041a15042a184f524da117422d8e73003a17742b492891ce216841fe8e7b02ee1c9c38d85410c8a18eca278d3d0942350a27ac4cb0f8d13ce14d828d1cf5137e2a08cbf0a2a32e226ec113028903be23a847e801f003c26580ee847f168c028825b047d12062c3924e88f7161420844438a86014c0288e62884b0d9c123441f8b4616840d0ce23259638da0a6c9ef082103be00781771c2603bc2638e0d0b0a00f42088801242e11d4a1d8e1c81df03bc007410788d614d2077c1770a8638449658df7086a36642638e0d01de132471040ef8b06014412d80310822202c3ac80d381e2020a007c17703d207bc29b85430a42003c70b8e131afe06fc71083fb0132160c0698e0d007a1044400880b10061ec490b87590ece21cc0a78107089a156c2f385e90342384496584351bee366402880ef04b61cf495480850482053434f86a50d461c4c0b241a19c42385c7068583007a10444009217013207a40f781bf020e11d42244107829e160c01e8411100e21ac400880d07f635fc29b854109da13cc70a8405250237f4109864b020e1a7c351879f0bce110c4338841034213842728059084506862a18d550a2a2f8a0a7c5430b4616846fb92cb1c21041e32586750db63872076cbdf0a2a352a069c4b51c2a13b40fa81e90a82150c21684391c22366407e8ada801f133c70c852102ee1c8438d84b9001e0fdc2c2803d01a603b47758ef70c92104440080f30f3e1bcc2378ef50db62892079c5430b46168472d92cb1dad03b601e81770b0a0fdc25c85370a8602640d08d8b1e0a053c45480ed1002)) (q (ReplayFast.packedGroup 6 0x40c005805503e60284a1581330992110c6ea81a51d65110e91382991bd507ce08180411b9638c405093d6829f38b42e18dd3001e00e406885850822201443f880b0f5e1d9c40092150342040c6c2814f00160fe404d8537041a09849138da51d2e3a94921829b060e39fc0f98e6b0e26179404b873f27d64f3c326864f0c0e09ec39e8171033a18e431a80cd00b2498a0f9c2b3072a4cc42b48282829f16140f98043029e374c208880b0f5e506c752414f83e6010c2c2800b0b86134434f841110161ebc11782f7060e110c226941b1b7e0bdc0a783e9014111366e8814f1b29110e0f980430b0a110c06841f383e6372a221d417082107ce04d85850b86003c01c8411100621cc2e7812103d207bc2a184c91c8606fc0d28ba7091e2ea20d0c585096e170c6f0800f0072104440587af034207cc74f441f907622720f9c5c3001e161425b8e3f07d23abc18c8297285506862e1800f00721614208880b0f5e068412f8e3e834300e471f819f862608ba0cbc7332709015619580548143028471583191d01028618383031c61015639081ef0cb20d4417882ef07d2007c0cb400b8b86002c0078dcc8017399402a8e5d01a207cc72b819f0b0a104440080a11cbe132473386490342396c40683f90136178c3cf800b08ea21e20d0c0d107f2026c5c28e4f0e263992050c0d103e6395c0cf85850822202c3b38801105e485c02a8e5d0342360c2a08543083e028472d8b8508ba393c0488e651b9a0a5491840a18a6e15042a184ed094e35042558d2f0ab2193c2268b6f1a8a0284100873308f9107e0f98e57033e1614208880b0ece14446e681a51b9a39942378b850d1a393a0f9c0551cba133473386490b06131c72f812101a20fe404d85410a8607cc72d8b851c9e3734108841308b617747328295289d07ce2a0854308ea13b49cf8d2e80ab015425a8e5680ab03441fc8585033e1044403886b10161df440087d70a8210149408e510426127c0d08d830a6e12cc25b8e5f1cce0c2c32580548343150408181011cba5194728419f8086388a0a7c72103de01841a89435048e15ac17783e9029d065e123814f85660eb2068c0d101e5015642592ed081e19ec16d8197033e015428c8d5681e7150c0d040d18b8603440a740d38a863b2a068c41f01a222fc01a82610b0e150c069822f0f4a1eb43d587d7105e1dec404886b244a4f2409981f310d20564965844301e613f45f1855709c608f425b8e448aaf25d445484b51d79138e97984e289fb194c16d84a9273a1a5c9df44438a864b2c06888bf28fe0d445f1857b07fa22a475e84cd1c8a110c33d84ab0a2e131c76f441f8206040427e8be30cc603ca0f9ce5901a222fc13080350b0e08bc3d68809082210b472b40d386320c4c43483e90a862892068c837086a034c7568e370aae1c9c38d85c3001e034477286450536322418983e910d1034621a80d11cb2034c7568e3700c207cc39282f7066a0cbc1b3824705460acc73888971dc9034e21a88371c6e107c2b585c30b0e034a2abc4350c763b92069c0d309fa155601f922689fb150407f810309622f8a26fc29b2881034620f856d1c8a110c21a80d088871504324864b17c64a0407940d18b86053c71b8e450b0600fc18f80d110d21a9412f93c281a339640308e451c6e03443eb831f1b12091c2c182b31ce2110c21c8ebc888700fc1068837051a10448ff885e81a3160c40080d1007e10e42088ebc883f51f471b841f01e6155c434947d1cb2170c22184fd062a137c34f4443906e51f42aa8ebd083e03cc2ab886904be161ca3f8be3007608bc3d5886b099a110c7224555883e03cc2ab886904be161ca3f8be307fa51f4021822f0f5a202441b840d1dc9107ea3e8e5900c207cc39282cd083e0d9c126441fa8fa396496093311c6e034401f83070b0e0a8c72c8837056639c4146809704621e9490a87d704f615646c440d18b86053a04dc5c30b36168c2d080d1013622fca3e85550d3e107c2cf80f30612137a2cfc5c30b36168c2d0809b117e51f42aa869f0aae21a46ba84de8aaf51f46b845558b46168404d88bf01a2166c72c841f09fb0c1c18980f315b621a204dc5a10b46170c04d814f801e20da04dc5a10b46026c33c8e4481e7150c44c409b8b42168c65e8ee1006e361c2cf854b0aa615542ab85370a8613440a784c9096e10446f38be31002040c41784a9095613b427880f3170a35fc0ae815909ce210c3ba804d0e7a026c27e4d7f8b46168425b8be30992379c2a984d1029e040c65e8ee1006e152c2088801105e12ac27884a910161d643be8d870b3e14dc09685151afe171c5c84d7f811202140fd804f009a521c2734d7581a20c5420f4cbd8b8632f42d085a30cf21334722467981a20c7c20f40d18b42168c2e180d11dc210e445f8679197b133c34f46798b42168c65e8e4501a23b846c3859f0b3a152c2a985370066107c3a087a50f5a1eac417877b10d619e425a8be28cf3040c2548131095619e433d814b0d461adc9964cbd81a21334770474184c208ba068cd7f008216842d1874106da361c2cf854b0aa615542ab859b0a6e150c6ba8e4508222004405882f0efa36649659289086a012c45f8d8b1ca251fc1958be3020612ac254840f02661cf40b9814b09ce057465e80d1290d36666bf80410a961d042d085a31aea) (ReplayFast.packedGroup 6 0x496aa0cc05124e7163492dc03524b608ba241c48324e51d4644780370ea1505e020925e9e7f00fc79f54158b1a08baa08c5e5052a025c9a180c2a81f162c8f4540d8fe61f4499e53ffa01a0a6c8765161a01e458414690eea7f7163433a44e382e6145427153f58b0e38629f8c59327710d2e348834aa7cf09b415653e3869e1f8c1564d899b1218fa9ebc86f0c7d4f2622784869c330a3470c53c383ca07c407e44e18d1e138277ecefd0dcd4c4e9898d4ea77f1c9c2f8828926ca029c0fb53af8a4a1bca9d6c05b048139760a58e5d26f14e8e0a081c4a4a30504928522b8e5648aa9cfc53d0d1e498a9cec12102c94e661bf9226a407480c99947e38fa21f8a9bfc3c309d145fe832917f060e434a944c2df25120eaa171c2e30cc919fe38f87190cfd4d9e0e184cb03793b8628c8ee0a6cb02ac979535d840239529add35b1aa51af61f186bc839f04a40e753558b7210aa99ad3ff0a1d1be637a84c90df14cb632c82f0a62b03742435313891e34d292ec03524b908a601a925b04514c2e1bf84c29a1f1a3c3488d0ea5e717c4144415581b2055403752ed86064622970d1a920ca0c2c8bf459f8d06167a962c58b28014aa62f7845e915322a4544523b8e4e4a0478c923a872f004c00a80e885db04641cb82eca54f17c4142528f815607da0a8c1511d394a260f58366a407480c9db46bd8a721af432744e98d6e145c0b984e899c7144c6714f418ce21ccc7a04e9d8a2a05cc4624d018a323a7468052818be20a0a93bc68f02964fd435749b58a4e26d2318c56b0ae218c2274c1af09d24ab2935c36706ca05541254d838752360c1d552278e5e04a428c81ce9927324c46244c38e5607f491342138426130a930d2fd0a91494629781c4a49f085410c8364a4631c7c38c86f4a44f0f0c91341cf83f2152442c88570f061e3c0e78164a44f14643388f419e8215222d8c5b10bb5489645f83bd02e24d7231cc03524b61202316c62d0c71488617383aa936b12b441949ab920624142be4701936626d42be46b1935226ac2be46ad8d621c043564f4190b2215c44f886d0d561c1c9564f19814e0a1278ad25126f53c1e35b81730dca3bf627481ae9de34e6c0b88ee98fde1e6a770d315276d3b6e0fc92229daf4fd43554ccf99a212446674ecb896611ba757c4b30a1d3ab60fc872b0a321ba698a86e8953712542478a9a9d5708040ff8a8e9d3b49dc2a44e9b8e6631da74bd25102d13a3e0a483791cba0322743c2df26f93a060f5836a869b05241a64e7d83fa39ee1dc930a9cef04a473544e78d1e139a738c14902c939ae0fc926b02c9399e08781569ccb0e7c0fb4e638d220de43574c8b9916059272ed22102d1396e37086dd2385396608184a89caf00d4240805324b539563998e5382d248843554e51808608ba302c6050f51393e2d6945e9ba704646e94e45891e303a70cc03b1c324faa711c03b018a38669e6822c8d0b05cc674935e839300fc116416b8e3e1c64342416782d607240b341cf839e06ba70ac31f0c69384e1e682869bf333bc55c849119f537de297846e95172a445458893891e2a3a3e4c7c91125379e0c683ae9bbb01b412547518ea202226e7c0691b9d376e3008c589bab0144a004dd3872e0bca6e8c37f1801204e35b88628f671ecc40992609b9f0d5c1264db380663d426d7c39b050d300e1bc8381180536b66018c1306f22c3a6d3c10f0289368e02994009b4319c48e446bd8d7a27b26cfc1170961032634886ae818b032400180c49b33040c39e4caf892232ba6c5c751111d362644f888a9b0f27a4208400d826600340634d85803a0a126c1c0ab050912be0f684ae89870ff42614d7f8b1a50526bac53326a9230e2c588c29ae3160ca0e44df8b1a137a0a7c03b029d01fe12b807e847b0c2411e4d578b0250fa69cc31327e134060fe93988c9f07f4327445d8a2a11723a0c5870e8132f601d941a833f00fc0cf4be3841a516a5d3c03d08212b6e2c09410944b1604a20427b852a09ea240c035090127ae12d936492eb010ca1448bf877a4e8a206c3f70819217e106885e9177161444746358b2618d2454cc4d0922314a13dc0970bca09ea44cc20513d521e622980e1090d210e2d885b30e5120de2db945c869b1a441a648338306142a40fc313062e3d6a392c7230e3e1994311469f8bde118a34bc06703ed1a3610280d903ed19e632e82f28cc7150c06e81f68c9f14542a4451f89da212428f864d909e20ca31cc6290af918d602192e08b3f1c6438f86f28af715046804557840a4a1227ec20707e511760b9845c89c707f40d7445d83fa06c2226c73326f1110e77b8b851cf907ce18f830b1c5504b62a085151a7102862898b7680171334050800b1da1015632c86888017170c40f80a1099a38d42c380d1025a504443b87af001600fc0cf88531d320c1c02a8e8483430a3c6e7414f85365112096c0a1117604b4266814f07d23a62096c0a1025a161c01f84b7099a3b0c7558dd90206489a0a7c25f025b133471a40a18b86207c0f980a10342161404d80410206104440588030efa1ebc439819f0ba2053c096837f026507ce050825f034216142e18dcb001e00e4081841110161df40a7812d06f604ca0a7c4c903e502860a783e9014107ce6e581a51c8502862e1814f09a21a7c02085850822202c3d7877d0342)))) (q (q (q (ReplayFast.packedGroup 6 0x6ae2bf880710a21c4429d81d5039a1c1429c827d0892391c78594c9298a146c28e80f10dbe06ac3c9863e8893201c4288ded1c9603c46f1427d806e201c428880b0f5e09f46f68e4124ae0c7c758934f04ba0fa4750427d8a7614e47238f0b063e146c9a786df04ba3adc1f48ea2848713fc777888f1002485c2238f1280c705d4224857f0a7e14f413e804b00c610244008807101a20bc4288421094a37b476c8edd097e090a13ec57f04fa2004204427d905e129477392d30487112490b84470afe090c71c8e3d1be248bc0208e4b1016201c3be876710a237b472084ff1b9209f471781a3053a0c74006427da45e202c3be827d017a0a544258e2528aa38a23a5c2a3059509f629d853d1965090e2249217088e01c40ea81cd03be010ca6493c7298a202c3d792571c3603dc67f8769051e1d2c02193c710161ebc92b880710a221ac3be87b1242a01c42bf87110a7607540e681df0a72386c07b876d0ed21dac3dc87e10f961fb43c7827d055e33fc30088af269e3714975851b0cf606c42a9864b026600141a680090702090c13448af862a0c7c4574cffa78e202c3d78beb10be381a13ec04324ae1c2c0ea85e5051e09f467f8bea9c37010c92b924317c6381e18a88af9c0e0fa470044499dce01c4388853f0a7607340ef87051c8e53249e394c51002202c90b877d0f5e203478192d31c36217c31f88910ee203dc45780b5051a0a5c42584491cf23adc74894551de53c0e29f853d0096018c2108ee29dcf03ac2bf8e4a9da7104495184a49c9714fc29c84991c3f195c20444a58c9214ec29e84a49bdb14ec29c8dec894f14ec29e8649094e4a426f6c6db0a35129e95184a4888f14fc29d85e3088d05d60ba84a71da5370629f853d27b505d60ba8e1f00823c6c29f853d0a722004401880d104a125ca658f17086610f46e0464d84be067a253cded02ea387c29d8539098e12d47878f03034a129c326851c894f14ec29e8103094d05d672581749b83370477380530841532629f85392999392e72594cf1b8214fc29c93c710062094a648498a99f0114725853f0a724f1c4008803101a209424c80eb011e14fc29e804b00c6108477354cda78e195c24c54c58a7e14e4a624f1ba5223c6aa65c63b1e3553260788dec82eb133c769409fa42a027c13e81750e790b6e32982daa98f00c40414ced892a124c6765483a502511e9f487b4a78b07fc03e9482a3e302bca2343df87be1bea127d1f1049d4d8e1ce93628cbf16449e2465b8cbe196c39454c5a78e195c24b54c38b6e0932a60c1f903f62972a5fc49d0caf209c40246558cae195439440e3827204fc07152a581aa4a92a5ec68f0d5d139e0a584e6a96b039c31794b5091102261ec84fc810f15349a080c4800302240008086a97704f40e254b98b7a1ca2a5bc215058552d695782c2a7a314fc1f3861f27a20ac2a59c809278d52c620183ff08cd52be30b88628d0b07ec1e280bd0d0952b62f9845aa95714c437d54a98e3e1c5432254a78bae176435f41358a6204be34386fa8017002c0bb4005826a00140974d6f9ade35e428b8bf280ff00cc03f545d8b2651721a6c37906991d0601a8740997b163465e49b58d8e26d26eec5c11bb94db61eb936c88fb14fc23e540b852a502a2d3c5270b4d4f4e1f393d2a3ff47fc92154a5853642c2a4bc7330a91458691b84088bdb17b420840ed81da351285acfbd22c13f967f2829b052a42d27f2cfe5051e3f127f1cc9f194a123c6534fbd9f7a3f8a8bdd10722f640827dec29d05260a647de4fe3a92e3f0c1478fe2a92f0a6ca4b54a3a01a0a348af504380c25142427c51b109e20127eccfd90346410a9a7c593269d3b6e2e58edaa9433eec148909ca93b0a5c145949504aa3fb2843d12d21ca09548e65043a062410c12a90869fb33f647e2825520254bae2c7804125d619f2a42d47318a944f6a4e94989e5b3c7c79681a904c2521a796d4191e5a52440d1903904a641127b2cf65290a0984129913c8b7716ec124549fa23e3e0c12990d2a93b42c414a8fc0a9370a5c7f7525b8b0e014c92d4f699ed24384a4d8f589ed35274a4d82511ed152767c78253225139167228c10a937097412b90aaa9334384802828d22a9525e14a829d21655076a0e829505363d22722ce45181151ce629848f18994a8644692a104f544fea39913f220e094c7d45473a8e63d6412a8f68a8e70984a39422980a208a2a4ac29705163f4a792c28b1e493d967b28f5504aa3e92a49c48f176952467e682531fb5523e10483db2575523612e82532255522e12b90aca51b016c94654899e46095479754879f9a096c7dd5485a202096c8535481820651f62c7840ea8e742ac12d9106a3d7161c8f55445a8d23d9c7ab8f4704b23d327b3d44504be09447b35445a88a3e32a34d46904c6095c12e90a8a8d3517c84f825b21bd517e1308253224d51762c58585220d516e2c3858d0b26479aa28c5bb0495513e2dd82bb0495511612a8f5ea88344a4147910ca837094ca0d543f8c9619eaa15d0f32146096c7a854299eee09547ae54258c9219eaa0cd4191f323d3c12a8f60a8335064876825b21415066129826122611a06129941882d71c7c38c86f502d61a043115423a846096c130909ca84742fc1299114a83b3c941478f20a2f70a348bd4f799e623de47ac541b80a2) (ReplayFast.packedGroup 6 0x309a36ac37b06fe315a363c917122a00b2134c5cb04d10b6e08582da8cdb1c8c82183688cbf399c0fb461d9f9e0a2c7f745af807a10444f780c0817f00ec11893cd017d05360a680c482eb00ec14d81748b5315a42b085da8aab15b42b285da8a7f15bc2b385da8a3b085ca5b42e185c20d8a28dd34d037913067f2916921ea0a3480a44318b1a504c65e441d8bca182a02bc0571c850b769a093ce847b084404b873c8203083c946409f892632b202bc51b013e36dc02b843d0a7d015e6f280571dda3c3465e87a910fe2e1473a85e50b1a146c2a186071c32124c02cc49518b5015e16e8ec700ae16442668f1080af379404f8db705ba3b1c2188edf00b2133402b8f1080b3133c70b40578a3a146c01d822d0f5621ac3d6877b0f4a20bc90a809907f208346c685370a86040418f87470aaa4f2c099867b0cbe016c02c80571d6607e40c9875d0f36078442a87ef0fca48ac9c1823d1d1a22fca3f929b1df239d42548395083a346a16ecde50076146c2c9822d0f5a20242068f0c813f37942608f110b220b74776809f0a3600ec11687ad0eca2e1473a888d1e19027e5c28e75012e14742c885af0076146c1068d8d0a6e150c1298e5f25963b7c1fc80f10cda030c786875f0bca5044a0588ab2542027c3cf86dd0db21b5492182d10c3a16a4a2c45fd85464a8216ec4c11e2216446f2803b0a36150c04c85fd04a6397c9658edf05ba17ec76342dd80e237940fa81e90a8603c407e847505b917f604c803b0a3608b43d687652491130626085af8a8601440298dba898337943638eed170a39d404b85fd1d8e130477c83fd0b5d1b1e6f283fb013217f476385af8cda04042d7466d8076146c10687430ec649222fec03b0a36164c2fdc88f10161d9c92445af89b2385a28dcde505363c32080c1030202146a29fc17704c209546db800b1e2214fc18f863508723b1a29fc00f1bc9147632586490a373a34a3f8ef88a1f1cbc37444ff8c9212aa25fc51903fa49fa256c6e30e1218fa253c3e90de906ae1e892bc8317211c41e407583fa4c22002c00500e9061e0c5818680c733a43724005894e14e429e853b1aca0014031844f096e06aa253c4c9000909f60c686cf0755090e1b683f2830f061c01641cd890a121c38f8c2e8357141c284871f19e105d69ee9242821b06347ba40058a7e14f429c8d55014a001429e85391ad64c7c69d40058356043400281750a7e14ec29e8539146e35946aa8a351ad219bc0e6871f0c5a12b413e850f03da121a0e6c53d0a7214fc6aa853b1aca06ac242842d039a04340ba8433086a09f476482431b71129636386cb0af9125e2c78ba68723037424541ab8a7614f429c80630356359213ec42d086a10cc6dc8ec91df600dc2c78ed283ab1ebc65e410d83aa05d41c8810d1bae07540ba8391021a160c13e8e3285b30acc6ee41d5898e0b642168175072204340ea42d982ea0e44086863b0a7e14e416c8ebb1b82112424b42d9872218ec0ba853f0a7212d425382d8821b160c086439182ea0e442c18ecf0812200441784a51dfe029425981cc894f20344178dc1094a3b62224c82710210e461c88831101e37042168ee287230e440ba4447862e35c2210c82510310e4625284b51dfd0b66411849684fb14fc29c863b0536125c416882510561ebc43e88752486181c2a685510ce21732002c4170009076e12f9402800b00140ed8dd683bf0a7491e41db800a3b3c0ba85630a7e14e40ed8499105a1d9c3d78e33053600ec9218be327d6495c17b83091c1639b47548e83022650f20edc0050b3203c421e8da883ab05d47628ecf0a7e14e431d8497105221446f64005800a0752086ce1f0219075605281cd80c6119c0d5c44f00e9043629f85390c76125a052c53b0a7a14e46b240758a7e14f429c8d5480c714f429c8d3a800b00140ba857f0a7e14e4031803d1da601d4208406380c6001203ac803104a125c31d84b31dfd018e2bf853f0a7237a431d8e1f092d00160ba806304fa202c0d587af000a36f46cd8043094e36c425f8d9317c6365a002c803104a14fc29c84490932125c0788dc90afe00dc769800500ea4d3c18f8ddf097e3712002c03710161ebc92b85110efa15fc38781d5039a1c14052831f10be34e49a7860100fa4baca138004814b14f4400880d0a7e10842bf80371da6201c435880b0eb214742fd93b1010a094c28d87f10a7a203429f84210f5e495c10687d707ee15fc388870f0e1607540ed80a506122fac14785fd07261e7c16c85af0fce0d3a052c7cf03be1c4415887f10a7a203429f84210f5e495c1069217088e15fc769921507ee1c2c0ea81db072219b427f810d002202942f2827889ff1c4438788a50f4213fa336c20d0e221c3c0ea81db03be0a3c2fe80a50f3e1cf408687a08bf7083490b8447006e3b4c1fb81d5039a076c0ef807d27724d3c14783150612029439e875b0efe059228ec1cd03b61e0c28e807d269e0c540b2451d913e14f4406853f084208342bf80371da61ebc3ac83f70e221c3c9d8808504a61e8c27f85fd0f3e146e325851b097e377a28dce0f1c0237ec93e8df489ff08342bf83f717d613fc3cf85fb0e1e1c1490444ff8ab219b44614005863e001216cc64b06120b62224ce47299203c46f4427d8afe223c6de8d9b00864a420d5c80710a206ac6de8ded1b69)) (q (ReplayFast.packedGroup 6 0x1bf439786670a721ad41d881590e2e1cec0ad8921123223f4484891d0d6e193c1de83e70c2e2154431868f0d22235c487415b8e760ec420284030a0e1cbc29c85770aca15cc2b682010a9221543ec83bd032a1c04100854910b2227c38b815b089a1aac34889f911af0e149448a0882b71c5c1b6837902b6235c4e292891381235e38b83e7118a032c06a91f5140e4a244fb47d992ae24d44a6895512260f9c35b94ae82b31bf449886fd0cce1ad448283b10e5e0ef40ca88e9258e05643ec88d712ce03341f388c48fb34b1c0ac82010a9221643c187d913b2237c1c0807d02d123a6013857304120fcc142899706560ea23ecc3e70402152442c889f0cce4b1c0ac88c50196033406a88f511d20e043568d1b0b9623ca0acc12102b23c7a246c7d925e2366c48286670d6628c41d8871f0e2a15dc2b285730ada24c40ca87010e5e199c100854910b2227c4d086ab091a0e041f3896693431a3c4d2448d8402152442c889f0802100c355836d02b60fcc46281e7091a2682489c68f12951f6638f86b30e5e14e4200840302da07b424689130a3223f44ab89351296252410083e702961a3c3ec491388021c7c20181ed091a078c0b687150d66199c51883b10e5e0fcc1c28df10aee15942b9856d126226ac4d08c928dfb199c48986fc94271c541f949138e5e14e42008403080a14646b588fd12ae04349788507040225040b681ed0d661c7c1f1848d1292252c0a5868f0fb2206e51789348fb3187c9f046fd804e15cc51782850dfa1ad61ff8403080a28c435986b90d6e1ad42838a0b147a253448c83cd1d5a048c8e591d323ae206c25546518486132409083d90389090e17b84c9048633a40a086510fb233a401385731226144c51789cf07b232b40c08a0b04da0a14825491387b241ea328cce905ee19443ecc3ff134e144c509465199d2009c2b983bb145e0a1465681811416144c37e42438cce0bdc20284d104860ec419783351226366c849905d021628c435b87d90ca128c625f927f040223f2489c72f08061014978850703d61c743598367097e252c49e88fd12ae052c347837904023b5a121c72f0802100c202824320ee41d4702907920f614646b588fd25e2141c100816d03da1acc38f848d129611f44a442438cce0ffc20182431b36244c233894692270ffc84283c505ee244a509d085122718d481b42438e5e100c202810d25e2141c0f1871512260ef447e89570486252a489c72f1426244c50482438d1e052c10082431dad23e647c8ded146138ce1f38e2f945e274a714c6150c2e38965158d5513a5387e70f852f0a62289a70fc9470a5a257270dc1fb2449385e14d919e9c1f0f9c51789bc9c1707bc3944e078b26394240bc475174e205ca1d4e0183020e9a6fdc20d0076026499b4df7806a1634a09822c9a031cbc6804df58b160a543039237111d362e6c580848b5b16b49d649a1934203544c64df187ca0f9c4e04ded8802100c98a4de98a4a36120eec3bb03b93796200840319e1366e6b58d9b12b9293e52789e71362290c525891d12aa378e1e29398930b0dec1bf89849bbf0ffc2018dd78a5a119a517c2c5145d37261ff84031bed37163cd8792820f0ffc20181069b77521c1309490945f0b1c6dd8d55145e28ac2498a429b83052c51b4dbd83c60fca6ddc2c711e63554474848f11dd15562aa83ff080210fa6dccdb9148a1cd45254db98e621ccc5214db789a21bea6dad13f1eca1b84a0c4db186fe4eaa6d4c20707ba4aea6cdcd9b149128be2488495145d245e1de89169b37145451f4d979e523c947904d938e62172c9e24d8da20a432c17f90dc9b0b100c202944c9ae30f6c0974d6b9ad6145c28c8a3a9ad72544289894c9ad3050426d4d6587fe100c2354d558c5e100420180e7091934e60f581e503812386470807d12d5346e20084030c4a123267fc6fd23b6457414790ea8dfb33fc37e910299ff0a2c14c917899e318942424ce983064bc2659cb4d242204643a44caf82fa04dc0e04cad840e0f640e04c2f840248ac9c4834c97c72ff41c08b0c970743dc8d9831321152aee55d831b0f252aee55d903d060a40aa55dc303063a434254fc3bd2405195e32b849a946b05241bc937a93df0d7473249178e5e14649014915953e32bc65f48bf8ac24fba457cc5d092231c222cc0e108b12226a2d945d21ea1604879487d98ee0dfc616485181be02b40fb484b8e7250ca423c285050220f62fa83aa906302bc235482d881a00f455d482ba2c21532414d0390606433222fc0dd01ae117a411c5850b46361a22cc4590f6920662488b7c901f052c74b84e68fe30e040a58f1509cd1f9e31293548fcb10d49b847c9911218fa0ebd1c903ae401a3d1c0af0bee0a123d0c50129591e6e184831b063e41623c9c793060e0c648c94793a1020c04831477582924fe41a6476d82e20ef40d8476b85020384a41476984c2395a3adc65d05e91d1e15c824a8e870f940a487748e232dc45c18b6c8e1f1f143e641518e660542385c6c924411c1636292928db30a0414180250db10d3e15087c90c7d0aae12482470ad236120ebc29522ad07461dd86b904da0aac0e881d707264e541a743df8a660f7a374c281014e4a3a155c3bb04da1ae415587cf0f9a1f843f79361069d05d62c681748db315a42b882f324d51b5636a80bb0702) (ReplayFast.packedGroup 6 0x51e20e6c14b06fe0bdc34780330056006c0a281cd04de08940fc8950844b1a3c1bf814b05ee006c015814504de28bc0138573050a1594369857707fe15b420281650efe1e043c3883b0fba22949cb84e707a6136c6c2866727ee1ab439884eb0d620ffc2018323044e0894190904d209e1044276884e8647100c191832520660efc28f4321844e086c112828b06420ffc201940710e221d441788091092104484144eb8b420fd41ff8403210a423c81b90510b0a083402185eb08222004401879f10e612842e7821b134d0f4e2968a1e84df0ffc202873304023b5c0b286670f06136c42c8511292d07360198129032b1b4c1ff8403128e387c2334159a83a3de2095c1f903fe234a019c1cd006626e2086c3cf1c0100ce09580270ae628bc14281cd0aca00cc4f98a5112520dfc2bb8689080610144c4821b02b2430c85d90b907d242cc1d9831d142e40a408684cb147e13b485e415993e628bc4ee801b125200ac1368a17032a05141e78158832b10142018a2f13ba09b450b810d147e28e429e898904364b740ca826f07a604a44ae84e3879e081c97743d387ce100c2029033204e40d427b82a5191509be1008a488257009c2b98a2f050a07344ee8565006627cc528892906fe233c2bb868907ea100c20292dd1312086c87190d92162436c84f86730cd609b4138826f046e08e450b879d021a28fc51c84ed0946437400884cb025640b2121c3e92101073601985770aca15cc2b683d3039a2644482870112624c2c35841cd804e00cc1218573145e0a140e6844d87d242d20e6c3ff0aee15940198689080a006c01583d3028a136c28880270ae628bc1428243080611341f0810d09c6187c0e68921121a19c48e4909b0626442a0e6c1cd0aee1594344861909d5187e0198601149d186630c8e0f137a279c4f286170a761adc9af88ad116a218c43794990d4218fa30cc37f1b4113ae0e680bb12ae28f452581f902521adc0b986011df9138e0138573145e0a142b280330aee1a2416492c709d6138ca4c8619259e5072271c4e3130a25aa30cc1d7293219c4470941c89d72484486890106fa13aa2cec0bd032d13ae33881d689c712a4490837d121912a61bd83810175113601980270ae628bc142824321690f4e22685650066009c2b98a2f050a06442bb868907a637242548a230056008c013801b13c60dfc36344a983ae278c3388a2287a715dc2b2857307fe15b44c889050e020dfc33891b322ae47241e99006889b0fa42b280330486009c2b98a2f050a081c0c885770d1200ac1ff856d26ce060417990b513221c047fa8671239e458c8f083d3807a1d4a121c3b1048626441dd83c513c2056449c424387620f0c1e083b71262265c0acc20702b1074e1f4941882b306049b340338066287c01981591b9225420e6c72d0e56292a0adc3d325c905660198a490066246c5228a1f02b623bc51789d31bda28ac06a861f02b1056e08381591c52290c6f28a2b0c3e38ba0acc72b03f237047198403080a056451d852325e2141c0b686b3273e28da0acc72b03f23704719853b0d6e05cc0f088670d1e28da083c0cf019a3892019c1cd02b600cc28c872f03fa152442a87ed02b2100c2028107145e074c4e38a1d021a28149cd899e83a7146439781fd0a9221543f681d3147a273c1218121089a282c9cd89a6889b146439781fd0a92216444f87e10f0611144fe9383146a398c12d8978888b0f3422642438a32090c97f8a3284870e044bc41d9877a4b6a0e9c5190e5e07f42a488570f1e0ffc2018405021a148c26d92f10a0e04840b681e30e2a06bc1d883bd14120fcc1b692fe820f06441ff840509d6074c090810709b5074e28c872f03fa152442b878f0aee15942b9856d09c60f14380872f0a3205cc0fe854910ae1e3c51784e3078a1adc0e9898d07ce0334462814b1349074e0e988db059226c20e9c72f0a92217429c898d07ce185c4d08866839b008c00d802b004e3594363403382b200ac011802707fe006c202803311fa050426d852f0d8d00ce0ac83ff080a00cc4ab814109b614bc51140338402056c39781590a720ffc2008403080a00cc3bf8783107621642a4851109b605044898d6b021a07344a08949277611dc273894a8067056c0ac82f707fe101412186510282136c288852f0a4e00cc3478a1a8067233439782010a92216444f86ab0cde19a4357883f07ea074c0ec937b02ca00cc9cb8a1a806700cc2ce8103245a1ddc406882f0f3e12a430c943909cd07660a58a1a83a71cbc100854910b2227c35786ab10aa211441f885d0a72074c37e844502d207640a586b48dfb0804397854910aa14e40b292ff03b21ad64098a3283a74e5c51986b70bfe074c4334445806619a442c883f10ba0fd41ff8403020648b43bb8779101a20bc40384ff095222ec35b84e710ce014ca1c8ebf088a1cf2328c2010e5e0ffc20084051226252c0a5937b02ca01c4246c12109b614442a48859113e4ea4357424382b20db41c0892d02820f641a2415b82b6090c70f444d85be0e1419f424388061014121817302e228fc0868a16848724a41008a510e66056c288854910aa24a40ca82010a72090c51789dc84870f9c3ae80cd01aa23e20cac14b147105660ac84c902b752c45134159945e090c32884c90dfa100c202848d0a0e366c20284030a0e))) (q (q (ReplayFast.packedGroup 6 0x262c08583851376259410d810b02c20fa409185648217241c10c82151396052c0b08063138600a410b801906ca0d8c4eb868b0e2e1c8c0f281f107e6042c4ed8da907b624cc0a289bb131605c4094837f205a39dc14690488217241c4eb814b02c2042c03189c30d721cac2b989d50aee15544c54577920e14f403189c307c622cc456883f10c6139c30a841b091627222b9c90702160b2446e896503fe01f41c08e528aab1cb430086e2869b275c10b8377069a275429f85cb21be454c8e2828f13150d3603189c31196086410a82170e760b241f9898b11ba0b3c4dd83d9126602f47ea8fe11fe63f0413a827305ae0b5410f821d04750b3e167857282c3018c4e181610aaa0e144df89d70d222594483836d0216018c4e18215042e262c2bb82c913aa14fc39885cb0d5222743ef834d0716527485f45778aaa0e144df89070292275c348896506da042c46e81ff00fa39544e845558762018c4e182190aaa26ec19e833b0d0e276c1de85768aab018c4e183b5076e24cc6d489da82c305844dd410b82160ec43338063138608642aa89bb0686262c1dc8577828224ca2aac10b00c6270c0b0c3b31315042e0b089bb021615544ed457384320dbc10d90c48217042c49983dd0246042c49983dd02c226ec10c8021042a00644b2856506124464129808f1ef915964b288dd0042006448381d9811e01f47a74161821624cc333821907b205041a1412392ca275c10b82c913aa14fc2b284e88217199c10c82170216276c4eb8907024626ec1ed833d06860db41c2812112ca26fc0a481d902c20b244ea853f0acb262c2e594a282c3259448381f911ba01f40b087810f0a1e3c3b792fb131507661ed84e9059207644c544e992ca275c4ea83d58a7e172c87641d991ba06c605e8fc28247241c4eb81910052006417b837f0252051409181b107d240ba0d8c21907d21e6a091c21920ae0c24816410b8cce275c33889bb120e01ee03d851913a101ee4b281f913ae1cac03189c304320e044c5812300f626fc1c289cb0682052c9ce407b80c6270c4eb872b03f201ec4c581230702042c9a541238d7205c43bf87810fda1e3c436933303620a54373410b8ace08542b7807d11ba0fa4a34809d8592176a03dc38103f21cac03189c304320cf41a18385024226fc0ec84450f21018e4658219042a085c190810d139a24cc29d817309d20f541e689db074e0ea428b86b703c607ac38e871506d60fcc4df836d07ca275c48389650e561a440fc814900c6199c334866f0686048409181af0f221e343c187e1108a1d744318161069a4e0c91c85ff013a179c03d810b0475048e2748219042e043449983d50246276a031c219042e043449984e9079a0e9c0f183a90e2a0fcc483821503d61c741b589bf07aa276c4eb896506da0c844e688cb00c6048e1e2898a80c705240fc86910e560f9435b851702e614ec3728f0700c622cc45b88ad024e048c3f0889f0ffa0784431834d27061aa491c85ff0126179c32985c9047513a610c8217021a24cc2bc8567137613a496b83a713b6078c0f681ef078615942b9868904321e4c87845738032369a2b6d13521e2094c7ce45659376155633889d689d326ec10c8217021a24cc19089cd07620f444ed890703f204a427489d68643063419043d58432085c1ea92d68a3f113c67e44f78c560b0a275c385011112361368617256618fa23cc71d0e2e0f346de83aa85d30ba41d740c98e660322222c69102921e0c3f0889f02ca0d3420fc6ab02424e4a202d3131a95100e2c9941a880352f420f84e687ff2d443008b5487eb168c2c382550ba10f4e24a8a98864b3fdc4559148864700dc46143218432085c36783ae84df163c2084225840a4d9a0e6cf8708ea3e220d6c47521f904ae3978548819f0f3c27e40338e720f441f9402b806e362a013c71d0ded008ea4a94a08037006c0198ddf1445006e00d80331bbe286a00dc033019e00ac01180270036377c36341078e66193a067c033019e37a46ef8a1c819f00cc0e68225019e06b4137812b0d0e052c1ff8405020e1dfc0b1812107a6136a083c12b029614f44a88e3311de05cc083875c84df06b406781cd044a00cc13782c912a225ec5218db91db506b603880cf035a23bc03e897a835b0b242aa40cf80660734343814b044a1a3c1ff8401080a1ccc10080cf1bda06b4190826f091a0592190c07126f609be1b6948e835b0804399814b0a7a1dfc3c1883b10b24e5c27394970c9e13c4190894908f21dca0cad2fd292d033e0e682250066033c090819504021ccc0a583f502e6193c28a885910ae1e0c41f878f02ca058c9cb84e7035a0e0402984a301e200c4a6388c70e9e1cf405b88da819f08043998687029614f41ff840509b61444296949710b2218441f84e7019e05cc13784010806032c23c84871431033e42c87e110aa234c19083230eba033c06689491aaa24d2191c16d02f225049be8e87059a0d3449e432187ce206a137ce9d0e860f8c1f38a2f138a11144e041cd839a09bc0194225839a00cc112826f9bbe278a112c53107fe10143438d68839b0734112802b0046009c00d94b10d8d08960e680330056008c013801b0a5a1b1a0e6c2f7006615dc01581cd040e14c41ee826f038234e40c082f307ba36a45179345044909be01981cd07ba14c46db4225a5ba) (ReplayFast.packedGroup 6 0x85410b8565051a443412a91528acb3f5412a9002871b07f41c6455583fa340228ec58b102d11661d88aba87ab1b0c9d741db8b0e076a190c3211ecd0e2e15b838a85d3061417443a98b0e1932170c15305c10e9e3148458871b1cbc770438b8be248ea1b5c3c3244d0d26130863886430974a2f422184c2496a0b0c1f9245502e6238852b08c5008e0118161064100a6111822105a60b4408040238642085c7de802304324b5c03180290172280a190c99b005300a46ba8022854f03743da428b829625ca0ecc36d1b5102e61368320816714b49a24029816602e44d480290a7224bc0fe8219042e008c96b899502e2018c1f3855507160e3448189b30e6607641b6838513261a442228775054e21920ecc02304320e9a014c0b9005207644d7896107aa26ca0ecc02100320b2446c896103b2240a11bc515110900a605c89a9125e07f410c821700464b5c4ca80b300c609dc01489a312c2240c4d9825104a6095439992228053006410c80230da600a410a91191fae44cc2c6930705ee0c1c1a441058e96018a05cc0b302c20a2c14882931f9d02ce1b5802300c60ea416489a912c2236406680b30fa60abc381860f09d2268c48189b30b864f12059c02312c20b2446c856500c6033429c892f03fa086410b92d7132a05c446483e70416085442e877103c203dc05c80b3136615d488791450a3a08dc08293048aeb1ccc49781fd035215222b2c5790ace15d42b7807d13550ea61b5896106d6086410b802325ae018c15182cb135e082430b92bb075215542b243a986da018c1c2890313660ea44c9451d842e42cc10a910f0ca609547b7915f08764f1c8ac43a9846a052434893e2874f1a1c19e436b842e3ef40b08321842e526c860412388660e42086c7d51099008e10c821702460b242d0836b004626dc396832107521acc0864349828a4102190c5a10246008c4db872d06d60b244ca86b9021b018c4b082350c2e0f9c10a853f1366240c2e5869127063984981402386d616840318215042e008c30081610bce08d41d3402380460dac0318215042e261c50a823504da443c88b82992139008e1b585a100c6085410b810d130e08d40118618821b086410b83a90d660434190834700c6185c10a872d0c020d242ce83a7a1560a2c88b434980c60f9c10c82151d6e44cc8c88235069225dc49588630a2e22b49af436b80c6168430b8219042a085c28e8321021a0e9c4fd893b12da28044c98517078a1cb4300913321de09541b5451d8a3a264c2ff81608a3b018c2d0861707ce14744b089b7120626544d1872d0d7214f44d9868f10ca227c2e58381297915962b382150ade085c88790b304aa176c8af451d842e42d42b28a15043214741dc8385067605044ad45658432058428e856507760e1419d8141127d168609182c900c6085c4bf8a4d135e168411a89ff074e283c1dd90b4874f086410a821707520e9c38e8e808b43086410a82170b42283c0868953078a186688790a1051e44ca2d0c063042a085c13683bb221d15de1b283630e2e13ae0f283f286d71f249af412380c60a8c165857700420064091836b12c226dc46c861f0e5e080c04784eb0af2159c2ba856f13461c040a5872f07021a3c72a937b0dbe4982275c2151ec23d3c12a89b3278a268a1b5c217216a048c39d806300420064011851d011e0dac27585a10bfe08d42f389868bff28041dd89f48b43085410b8f4705163d721b5c2170bfe365c1dd86188047018c10c8215042e04341d483a70e3a07ac011836b0b3a261c11a8a008b3b018c2f383c5046a24ea091c219042e048c46c88f70b3a0f141dd85a08b3b058446c41238aee086410b865112c2261c2f3867305ee260c4b8812312de0c8408689770b3a24aa091c063042e09b4859934f024519ce3288961130e179c47f857712d2261c03185790432159c10b89830d12378c338892b22c60434335c26d12dd194603e861f02c219444924653842a085c8878253216519461e283bb11f6086410b810d1221187e2bc85670aea15bc4d54619927e02f447145ff936e23dc10b895b017a365a2f3c219042e25841e283bb12de043449545a191c604344684577948e15dc4d48219042e0f141dd8a0d021a253a2bbc161135115ce151923483a708540e994448acb0ef41e289948aab15542b28995077e24fa2b2c3b3076a24ba2aac98f13be0ee449b451d8a3a263c4ef83bb13e1147628e83b70782265228ec9b70766285210fd03b05fa433a031c063058e087a274c7370c89087e274855500c6087c2b2851d11d91596031821f092a124c514455580c613a410f88f1145a1244520451d891e239a274c2c500c50d3689491c505af095487042d58a661f1a167c21702b109d66dd94891e4109ce10a823b9faa3f041298f26843f039c317851c843b14443e34161842e42d2091c41322b1042e094807d02cd01ee8ee90eb06124632031c98b12ca241c0b08021003201ec03184e90592076446e406380f605840108215042e0064031910f04a63dbc091808e80c7087410f88cb00c6270c0b0810b137e01ec13a8273051e0b3c1a682d705aa08ea1a6c21923210b3e48381610042085400c812311ba023c03e8f6080f70b3c08589bf00f60cd41f5834c859f042c4df8063138626ec1c382ce80f7241c0b083db07b2276c03d89328217)) (q (ReplayFast.packedGroup 6 0x38aa007c1d9001e04b42e28ce483b3003c0968ce50a2207a40f794750f6504b62a0812d28ca07ca096c541001e350465281d9051649b4096428b896e15040f9c00f1a8232940ecc1f303b22e142798e49052a389a0ecc6bb053607620f9cdeb1b96378414784ed0f31076671d84ed1c7d04b62a0800f1a8204b40f984b903b213b477b83091d11076678283091d1504b671d84ed1c7e51fc25c81f2801f1444390871b0a8207643d9812d05161afc3c9800f17b204a437982010cce35142a2837f27ed003e0ec800f0ee2145429b47759dd24cba35fc1d90f661716288946e851751ec58141d98e36150435f836d03b202842e28089051517162a0837b0b8907660ec86bf8fa6150435f87750a821f4c2e247758a2207bc3ba8791828232b23bac5410fa602843c8800f0a2207a40f7828b043638b43ba83e903811e1e56c851315a11dd669f87270e36048426793ab087a191235fd38b1aa5171662c851318a114de164849114ed003e2e285370322352465287b30f3e048428887210d7e1e4c00787311a95003e5b88775077e07e469d814b0a8235040b9854302ca39ac3c3800f114a170ca5e84048eeb0dec62945c58a6e06443cd45378eea1f246a485431a6218543cf81210fa64a1c6a68d910e5a05046728deb001e170c2a08d410d6e34ec29b8d4b0d1e19c42e247d38a2251c23e4c79f02421444390871b0a82150c3e48735091e34b46978b6d0a26080469b83dd1b521bdc1b6866727ee34d23e4c541253e1e7c28887210e360f7426886f6814302845b747758a821dc43ba8bda8f3f14440f481ef0a8206fc3b887750f3e14440f781e9037e2f6c0d287b30e421c6c379851103de07a40df87b30d0e1e4c6528dcb0436314a3d9c5410a2f1e746a68d410a2e2f6a3cec79d17c2144c5ec479f8a2207bc0f481bf0ee215043ba8dc7194a35cc70e479b8a821e6a3cec5150a32351a145c541051633aa3cdc7750ee11dde3bb8ce48f271504a1747919946144c65541f383e638846f983091bf907ce0f98e95060e39323bbcce7091e33823bac48f17ba14546a147718a82150c6978d310a2a2f52068c05100a603423a9c6490c963b0ca3f8e84825b04b45eb44eb870a11e494483670e2a13aa3a5c72f0a724a7445988ad113e218c31b86a68e874094146917c8cd71cec32d45798b1e1b6ca3b92908acf165402a428b99c63392031c02900c504161578709265d018e0828063130d0416082896907b6008a031c8ff020a25a4011806307b224aa031c8d503fe0a2c4b08063019a04144b483e7004600141e68ef112dd041608280290dce0dfc4c141058e8600a408285670046018c39d83e9019e258433585788e8700a42b38023043223544b0892b017a0fa4392cfc1200e0c247f94703863e415a380d0af052a433a37ec29522151b9e01488fe8af3086410b914321620c248ab456780520bdc01185790ace1a2437887c712e11b9601489708b5b05240a585ac8d8f09b4a06939a8a5714ac0c186b08d2f01ac34b46858a2e1a1235fc73928d91ad630f81be8d6308140df4673a1e20c2c863465381ca00b2328c52d0df5193624988928c734ff4211462d8d861bd22eac7d5114d174e35b851310c6215409545ad8f6616b22a5c5d50a96174a311c5b9297113e690d8e4e89c30f0495644a589c2062c27c401b803612920c3c01b030d146e00d851a81c7006c071461f80364d3230cc01b294d05ae00d816a8bff006c31645a780361c922bec01b113115d600d93a48adf006c9c344af80364c5a169c01b0b4d0b3e00d862284ef006c35f41d38036481a080c01b095d00b600d802c813b006c2be4029813a085401480230042006430f89b30702040416488d9011e0fa403e8f5e820302744d98029004608544d7853f0b960fa48934029813a00a4080802307b626da080c09d0202187c04e83811365040608082c90052027401183b1004200641ec88d9125e07ec4d18903011e26cc03e81d30e56170c91142738a7a1a3c4f68160820300a404e8023042a18e44d783d91346240c4d9853f125e07e41c087310b9651a4911402980c608d411c809d0432008410a8217003223244c9898f0c7215d448184a9132a00a4164808f11b25114139807d086e10cc7b68f7b1e9a3e1c13b809705a60b444ba81008053018c11a89930aea265410c89b31206268c4648239042e26bc29f85cb0e62454c8c2900321be100413b809700510406111810084e30a3c14d8fd2813b027431c80210032023c10a8f6904e2085c16785ff04ae075e7dd8295213902760eb85670ade02722d0d09d21560a547dd457580c60a8c10c82150ade085c2d04271842a085c7b4828f04e2094c12e944084e3085410b8f6d04a23d72109d117051a3f720ebc02307d2075a105d42328523d220ebc0630432082c10a8217288a15d421c864d05ee186486290b1213e3f0486f90d504e209b411c83f70b0a2e9c109880121b61e7c25b864b03ad186601180630c3209b432883cd13ea0dd4488465180c60a8c10c82150ade085c1b1926b03d61c741d78a110702244230cc215042e1862326c64d0952247c1be890a8c9b15d42ff463987d2008a30cd09d04b242fa2ffc217227916861b1926b03d61c741d740b9817211aa2bac215042e15d412f82511fb60a3488a459d9f9a42fc14a91068aeb) (ReplayFast.packedGroup 6 0x40ba16fc2df079a13aa32ed2cd08d5196e15987a280d301a4032809a8c5307b493d91f70c52122a32ac48f14c917ee01b85fa8c470e7c04d45c5808a12ea2adc6c507a21bda2a2c0e724cd150e055809a897f1ae41de84be8a83026c30f84ba845716341154009801219aa29bc0090d2d1396004912e897b002431144bb8012369a255c00910a1128600489ee88f7002432f444b80121ba2223c0090eb5110e0048678881f002432d43fd80121952127c009049d0b06004868c841b002442141f780124a620fac0090cb907be0049328822f002408b41e980124d220ecc009267d017e004805e83430024160417780122282099c009257d043e004926881a3002408740b780121ca204dc00903ed015e004865b1b3d002e01d803920590026004800b0f25003e2a8844a8017002400580b7007a15042c985c50822202c3d792431c39002e004800f0fb6015a004c009087a034405b804102ee11ec402887f02662e140058255016e16147138dcb02ba3922005c133088202dc020817708f6201443f85850016026c78e8def0886057631d923e8137057405b804102ee11ec403886b0d4a111c324809a82bb04cc5c280b7008205dc23d880510fe03440ae81a1013702dc020817708f6200c4398585013615042e694170c76192c0ec41a1816e161400780570b9612cc6f08e73247e3c020aec133088202dc020817708f6201c435880b0efa20044178585001201c42a081a0826702dc020817708f6200c439880710d6202c3be8801105e161404d800900e21504007805702663bd431d85cd02ba002c77b86a509663bac0d0c1030c9248b427f942525f239640fc922902964c420aec1770266034412a8e3a826702dc020817708f6200490b880d013603442a081330c76172c0ae80ef08ea002c2118f1d000e505c2ac844a82bb002421a8ee482671c9c38d8645016e01040bb847b100621cc2c2809b01a2101c00480710b9a04cc0ae846b1a7a1fc46a4415d816e101c2358b7282671c9c38d8645016e101c2a1847508d634ca068c0d10ffe02da068c0d1087a0022068c0d1100621cc0ae813302ee2b6c724415d886a0022099ce3701a3034405b412d89421a4c27240f39a6a2b5c2488d4a816f1ecc05b40d3a7aa363a05fc297017d02de05b8ec11da215046ec81751c6902de00484350f92151476a8753170a39bc7688dd9052a179421e817701361c4c43d8d5680e7490c01d93d4801300246ca80090f6636ac03980b70a8a370c2c885410f3636fa068c541269d01ce00480b7001e015c02187208013151403980b704ba150400780570996131c9a78e0d1daa057c03980b704ba15049a7800f00ae16449d887d50012034402993cb02ee034c21784d51c2102de0078057016e132c6f940b79b3a01cc2a0800f00ae057c2a28e4d098e12cc71a94811c7d01ce007805700e61e640398d9d1b9602dc0bb84331c6e014c2e28df307ee00c46c08541001e015c0fa81e90a8613242598e4d1c7e163c096826f02064be4a0b88011016201c11e815d105e1df44358e271cb212ac9169425170a05cc35b872b1c7603f404c847d01e2239439e40b78b8a37cc20383f7006236042a0800f00ae03442c284bd02ba132425984111c9a38fc400880b100e04b40819217105e1df443594171cb212ac33d8133047a1a8c0b986b71c4e2e1471d80990e7a156c107844b08fa03ca039c5410a6e01cc0d087550b8a0fdc01a820d0a82003c02b84330ee2014c259938d0c6a2004405829b0efa38743e98f01016e36620d0c4bb0a6e01cc2e28dc728ce164c1fb8035041a15049c68635269e103c400826104a601dc39e81771b9a02446f581ef034101ce03987b30b8a3832039c53700e61ecc6ec40738fb2003c02b84c70a82490c3d687650ef6163414d8035001e015c2598ec307fa040c3ee8ec11bf6510c03981308fbb2e144468e6e8fa715049168f008a6f003c02b85370e43131c6d545379b2a15043e9880b0f5e490c6df44bd8a82003c02b8e350b0a4be471f84bd28fe393429b8e2a83df1c840f782b3256a0a041a883e907551f660078057098e3b423ebc7a710e6501a3cdd1ff08211de62b185da8ee3150431a829b1dc912ee3b88da51c5a150425d87b31d324d3c03e87b31d3200d42a28ea7271a200c412880710d6202c3be8801105e150431a8593001e015c2598e9f1d4a040c324922d09fe509414c829b0c02505c395938509391d560bb8261269d12ee01a85410fae3a643cd87550ef212eca028e9e8977003c25d80568f3700d43cd886927e6098421b81768faf150400780570b264be474f84bd28fe3a9c29b8e7e8fab00d4129881c8a6f163c29b47d3881a36fa3e4c3f707f23af23d9c00f098e015a3ccc4c71c6915063cc83e90a811e7e14d93f08f3315143cc8e4d1d720c642e28e208f33003c02b87991c620c7c2658e088f3700d4028825301091e6618d831d0f2717146f945418a8215147538e2d063e1dc62e28e028d7f009414346bb802649ba2a0c00f00ae151426585408b8b003c26580568a8b003c26480568a83150472683171be5150618983151c4114de18592e689e71f5c16d44ed851e107210ec0411d6a1ffa007c21d001d0a2e0208133252e102a0eac1d5102907ce2c88309287d04b6324864b025a38fa0ecc5411d265194780412da8fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0e39c86c2909b17bc42649af937e26ba0b3c12902cd27062f28770937f49e456a84911a6526f66fc8ced1562123c55b465594ce195452f49bb86ee2d124dcca5d16e612545b849b799ce2abc24a8ce49363010c4d849b38ad215842b8865c810f1b840d480868d371a6c42784510855246601e8918936300ec01f8fb4935f2b4c69884931a910f4e65383d3194926ae8f8827d27d126a624587230e3e19942ff4843908602da3bcc56b0ef122be5cd8c0f182a0e34602464d97ce29fc2488bf280b32a2c4578a8b0c9a01624d3c5ff0915269624a8c0e93473154544849518a517b601e85ec93432f745ea848f17b5267e94a81329337329c60385cb1951265e4cb83190602417a4cbd18f060e41f228dc31b0c6907960f281bc82bb16040ae42bd8046146a127c2bd049d13b62c684ec8fef035c07e4661807a1fda177c66105dd230e39888c2932b07f4919455b8e72156a2b3c32b0acd24be330892e932717946fa487d895221f20a6c585029905461f2815088630a6c218457d804615f22b7d24f0add05ae011816a932312445b6498f960a0e049ad498d86320c6c838498b802a49924c4cca5153226162488c9e92f735fc86a45038a0611aa4bcc46b08c625de291847090df07e4437497386360c14865436786ce493c0e948cf919e08541b1496f8ad20074125496d804615d24b5c5710bea236405b462d8c5a063a4b3c0ab051125967578534846f4d4c11b438d877a0e32177c39905dd2586034824a92bb176404e495b9bba10fa46bc6c511ad1b0e36180b692af52a437a49558fce19124a9c95304ba095c85049539e9e09447b0495192a2254c876825d1f31254e12f82631e9d25468d290d304c23e0a0a6c03d029924de49b90d3214209648764937926e097c12891308b6b16d443a494f9e7a4104129902e85af0b5c894494d9ec609447a8494b8d1e3282303c58b22c2181a4a4d1b10c6a43824a3c8811012223c9e38f4c92834f0c1b1493fa5063e12069c03b01a50b4e10282d28cff132423846058c0a08c22cfc59f0cfd24f609982488cff19fc167410f8ad215c434e810e8d3f1914926869e927702b401649398b06187249bd11f04aa469249ac02303860714022861e926707ac05881d2926302b43ea492f8746046417a46cf8d9e4cd2496c82f013519e60c386789253050428d492581aa4f42490cf8b237e098486e44af8e5e4a2a160c20527864c9407e82c1095d1ac699286b090eb4c9494288748fab017c3ea491f803a10aa48ec7e7087d246e58c8c5718a64eac627491980823eb2489d12121aa09548d745658aca3f02488c7370c8a1c7c37c490f89921bd2109c2132155243638b9452921715a42154909a97e2e9a483c0430b46241a474c8e9051e0a6c7f6490784aa1eca3ccc4cd087d187612d879880ab0cbc02a4291a16a18741488297218124167f082931ff1140e231850308e1240e056818708c5195e32b92909203164c1298dd485b74b4416d48fd83a62362224c0ef08ea11222f5c5eb014611d490980ee91f7014412992c491f317d414148f791be056412e825703ae3da247ac09d109e07d4935442188ea50ec210849a91df23bc7e0829d21a523ce7938f4d05363e3a478c297200923be14c829b1ff123b614d91b08b3b098c12e859c91d33f3414a90be91cf0a04417844a91cb239414e829122a923968d382952295238e7b682951f1d23866188b2306fe31ea46fd49911be0a54a5248df9f820a3c7f048dda83244fc14c829d1b763c8246dc4cf068923662d9869c80df01bc30f48d78e6e1bd246ac3fd03ea0d0a469c1ff14f923462898f40919f213c1b3400980120ff426d48cd815636ba345c68b12b1206e05e881a8bf311442fc48cb81560a1a464c20d24e1231e0fa8340918b1cc435748c38e661cac6bc48ab8b1e164ca07910a914f16541fe8688914304a483544af81ae12ba290c5210a32144c5f846c9816e043c3644899827600b2449c71d11250e6e1cd844a822f045c258439d8bea0e72449c5f9109d22163678de6905f007441748758a6e10aa437c12926fd0e761ce82828f6b114c3da486d882610fa434c069048d093e0f38f190ad2093a432c84f016d218658c8ba50252309a185d0e3218a0c2c8164849a1c22124837485182660932364c6c90139208628c8bc6810b208404248438ad2210a427c69b0d320272426c5f3016d21261839186908715c434e482f804a055a40ec1f524010e6e1cd809a903705c42aa481780461cdc30c86f4902714d400d8eae8fff093430f81d301351f760f681e703811f6e31994068893112424d47d98b2a196496647d582ae026a3e9d1a9063e41923e4d0e908ea439a3d9c5851b0d1e6e2c289e9174d1e6602885a3256d1e4e18b90f08efb1df47e785811f991df62c3858d20411dc695593ea8eb702b404d4755830e142a006c0390ef61d940064753822a055a39ec591007e518a394c58d0b22426a393c03b288501ce14d80728e434fac11e875e8e3707d417846938d261c6c80b828d22d91c6e147829b1fcd1c4e2f984628def1b842a646e9874a0a221fdc5e307f61624324924724811a8e04c80728d2f061c22b80b08d273f1c87d8295216d1a3685e8fcb052a440a0c4c189030a00b233cc0ad08c119ce0a9811e8cd715d407e465f8c2e4f9a275cdc50ce6) (ReplayFast.packedGroup 6 0x188e3a9862284770764163873b249a08ea207c305063a415a11dc2c9288a103c148823a881f1e8c235840f180d1976322843f0a6e1f9a303c1fb14c911e610181fd14a50dc61dc8d2a86df0f141dd8bd2844f0dc41b789ba83b3076421985d90bae190c32082c900c60b1c4a38479044e121430389bf11ee0dc447a84511391181e1d882c900c618cc17b83d907b60f34303865d1456257a32ec8f718b22e945448c5310363102303c47108a2132c26488c70139089e1d884330bb2175c1648607137e23dc0ac8905264611c44bb931d114e286c47084cb129a089c504837f01e21972303c2c90c660bdc1ec83db079a181c482895f01e60e04409490591ee22a2303c2f70592018c3198471099613241a081f5013a17744a6895f1ed2181c482494d859218cc47b81590982286c0af934f1f5a40a44c9903a920b4a0c4a6467d8922317a32ec72f15d24e14540849117d111e64a382c703b210cc2ec85d70c820b2431987a3090a19f44df82f707b20f6c1e6847912be15c432e8963130a329233ec6410866251c16387a3090a0764164917710261b541ed867c902729744c88b708cfb190421982c70f4612141ce85d90bae0b2403183d90cfa02ac99a881311523da4507890492cb4e146364947858e0764219864307e6079c9338947052226fc4a4847108f5252626584c90689251e0ec82c90f4645dc207847b9456301a207ca15115108ee6078a85092230220ecc23b03b218cc20786d307b60f744a38c011736304c6078b0f181604a49d5440f8476170c164840f1826303c5878a85182a302c347849112b2301c60485110a2628dc233440f8c82190c2eb85d9047625240ec83eb058e0b2403186331ed2288c2ee85e5013a23d4522840f073a1e8c96f8a3b08f6233426d917712c9252616480630c660ff4453809d05ee17744a446f9985230ac2488a8684770b1c3208433047612143d188de847710cc11d45eba1ae42c484f85eb21b108ee11d82c911be1e8c8bb88a8847718cc11d41d98bb2175c32186410592018c16383f309fa078c47781d90c321be20ecc63303b217745118c0f161e30544bd836b1735076616480630c6602740fa83fd03b240441418a2712bd29368d78f8504c24352525c58d282608c2524cf91063e3cea4a4ca231291291e523831505fe3d2a523cf8105f63d6a1b8c371137525ee31989499292181c4bd49479ed224fc2a6858b128d2916858910d04a63db20c7c01f031d290e6538493193d11ee466809b08f620bc70986ba948304cc4b042f1822a0bc251fd3f1234128f639d924c94770b1c4fd873b019e0e7414192811085089e0ac86930982014ca0082270b1e1bf251cc42f08d528de2278c0c94670fb41ce80b6946323644264a15942a23ba517ca2f1e4d20c685d8fc9052a43fa161c831005909fe13f82c2945f400c1308fc0847723dc3d1823a92c7295c1c08aa092bf257c60789631736305460286958d2a2652516cb2f16562cc2515cca907022ca2514c48b01ca4caa4e8c9d116660ddc5934a279ed224fc51186350bca42c2511cf690c0e24fa50fc59725b12876209948481cf18bc073467d858e19f2073c0e7058525be15982ab05be0a0c4b782808b3b167446f4a1b963a29542488b1a931f01f456944798c8619042ec82c900c6175c04e81f5143607dc1638479050524164c7890494370b1c1ce423b84763da414d8f4d21b2435c078842085570acc1554a19816e12f434e418f803a063c0344a17909e0d9250acf6912a6283c14e8f2104ae3eea482c9051ea9283e128825d05363c8a37ecfd10dfa430a4fbd3710595241612e8257214d23c62c2858b238923964728905200923be47789f711e2438244cc3ed07d60e749ef928123fa02dc1b0839a85eb045417a467d879a0a0233bc4150091153e33e854f0ced1a16300872d0d09050e0a18898941b0b1c6ee4a0b87a2309242dc60104021ccc28c8161078a3ab4257885b0d4a1c249eb4a0998e60dfc58e437186e22c841b98b1486e30dfc1b84a07856e4a9a502d48d21c5280e2ff82a68b3b16740ac4a0180d24caa4ffc0bd08b926fe4df84a916660df459249fd9f161b6c7c740db81b63c623e9c7d321a527ee39d84fc93f3045417949f79ff2434c14d91a693eb376c62a436f89520df41b749f39fb2421a4f8cfcf034640ea4f7cc73092a2a4a08bc535022e136a4f6c307231527a614b902093cf4ffc8ef471388e211ac2808712801b069400646a3a3aa403435190ec93a70eec257493b8c8a493495448a3999e2a9a3ddc9d30f762bc42498d5c8f77123c24a8ae0875f01140dc81b509c90ba644282e908b61c7c1c842e9875e0ba449d426984d2172c3dd88a3118927960a082bc85233ef414844f78ad24b0427b4931926200b24f1c9e306360c048ca49e3a1ee0c1486444eb88b213aa4f0c99721d9277e4d8823093bb18bc9aa49db8d3e11aa0f2c1eb03c9206632a84951031276618c8bea93af045498c48938e46224a4eac55f25e926ee05d89bb0176308c1bc8b128c630bcc318844293a72bd46bc84911ac1274660183751931273e08a802c939b0dd468a49cb842a0d5c2a049c98daa2c624ddc3811375271e83690df060e46124e2c84d08b5046699681158232045404d49c3909a11821b7c36f16c10dc62548371187926fe6098dd1161d)) (q (ReplayFast.packedGroup 6 0x33ac1e28bc68273002426580a507d20fbc0e38641086610f403182c706da0b9c09f813923f209f2173c1210a8e0a041488c99195632945d9851900f5071e00482c70e76132c32282e708e21914953924d02f90026004873700c6129c0e0c619295105b63d1829082370a3c7f84009801211c400480a5058e1cec1f481c70b86175c2ec86410a5e0e1c03191770f460a440e0811b09d607d4515411b817632345928a97160a320a004c633014a0b1c39d83e907de071c21e85d70bb219040b6843306da012408d85350a2e136c0049465164e2184275896119f22f1c63f83c519d5046e32082c700c6138c08d81e504fb2f24225817c82db0e1c031816d003605a405b886506b60d5422584eb1126115465641c787d21cec13e81c70c8a0b9c34f8467140e49340e2851719fe26220e3c73b0c8a0b9c4ed81c685cf00744c5891c838f14d439d924d0c8a0b1c27181c684fb1cec1f482c712ee4934322818d038f4a040bec291131105b629389b502f905a60e3835504f9045e2de842a821f190c42640d586de0dc45fe40a5821e050439d838509c60f64103811b014a19042238342814b043c0a084e307b22a6c39d82c7070a4e8c0528511040e4d9c0b681e508964c741b6924d022e01c44098d0501e6228c06a81ff04022b4a08bc43f08360a446528b2919522a6465087f1180d043e39d8063022e132c25c8333065205a42ec85a70bb2175c097847105ee18cc03182c7070a0fbc173810f0d921c746c142e799460a444b5892c82d32434a5486450b321994167411787d2045c1c2864105ce045c2ec816926a225dc8bb86410bae018c0fb86c9109a2354368475d88f2249a0b4c1170bb2175c03183850c820fa44b18169003607dc173c8d511b105a629a8a50822f045c3228621249a0e141f7897922ee4ed4417875a822f19143108627249a52a41f483ef02d6332c0c68d8326d20b9c08b40d587ce05a43bf87830eba216406a94971a61332e313838507de1914310892d07d205ac17b8633195b0a44651ccab176626644ce8c9b0d2a3292515c09d06aa21324f1c9e31455326605d8b2519064eac643417d82fa136a4e9c6b913a5324e1e284ae98a30efc4dd41c183823002627c3bf07662e8a618c51915b1259e19a92f6925b0a244b380a712591e1e3c38ad298533cf483e8261205d2a6e29393a2934f1cc43968bfc92af255c7d2825f1ea9109e21389a6815302a44d34a23887e37740ec4a2190a6161c9f240e581ca332a13fc3cf2675037e06f827e90970f44425424f83da093a15fc5f1057d25fe03182c914411ffe03182c912fd174e10a87fe888b0de4222453b8a76174a31cc3f90c7125ae2f8896a80131cec00441c1982a2e6c0e08c128d7f281c35f49c98f6a24562148bc8813f245454d809f1539197632e8af88c9b19344e484951445308e4c681a9034e3ec2511c64d14462722606c7b5085530261da8c049807481421f4be98c3e070a2a3c0150a8d2f9e0bf93668963281c05b43c3827e04e401641c18ce20f0a0bec1c102fa060c258498da0ca468c0d28ff88fa707ac9b346bf8d7e02da3c9cb9f18020ee46124479840211e215fc2bf1e310c463e98be706221e4c817431186220c3c81e47d38fa62634871831d2059256e4ad9444947f28fc8694be786260c3418a908092f725ec970467983da19e42434b158912377458a4be5a86215aca1a4bcb836e06cc02f4935840e24d25e4c65309152e8634881491ca51ed601686530f692e160788e18918b1a3c4624b7b892a124468e47f180fa1fc2539cbc914e612545e54b6d98f631cc28c8bac8a4b1ccc35540278d86149401344ab905e12aa5b0c03700823cd25a2c35127d92cae13093f0964f07b40f18116962b121c24280e528a1079e0f681e703792ba61a983550746382c04d4abb95762ba2582c72b27892ba618d8adb9f56094c8a04abb86362ac613082551ed52a2e12a8f368cab19545bd8493171d219e30b8866950f230c39787351af9194e070865290c3218448d4a5fa25a094c7c941f392ea164411893c103e5199625c83290cc92946a358342804f1c5c0134a4f834640e2511c48f14f106e60dc81b501350f0e1e18a2294773dfc88d8253219128de7b182551f3d23163988d89118928ae872918b0612473a1d1c09b074627e2513c1a32035288e87893f1239d267e4cf824a94373cb47b24a1581e23f0a4b9d0f71f46094c89d407b92e601ea497c24910d224bc0994a0f9eb6442412d90ac860b3d6c1828f4a941340e418e910893a31fe41e5497392e64414180919a9393193453e849317c9039e9b8920501cd26ee875902f034a3f0a4c8c5cb23c5098e79082631f99255e12e826322011afe2fa83a10d7e111a367c73712ad0636a30860d031a1b3a4c2cad3017a2f6a353c7330d4d25ee4bd831705fe41624bdd08105fa464a4b1c2770de9150e053854284571534929822a92bf044c221491f93a236b21d3c3a7123d01be8fc936723e601ba36fce5b23921b7c8e0494d977629bc2488bb4928f2e9405e8a889267080c09544f98bca292a23fc4f908fd241601e941e918f00f42f2941e8ea707c4499465d975a0de45d0423b815e25e20ecc23b07d60fb40ec924d0cba1d4a3f3c6d513922d241be8b748ea70fb492682c9288a22a232ec6450c4211ac32e80ad0a05) (ReplayFast.packedGroup 6 0x647c0874183de46748688ddd232e0d9c24087690f4e03ac3b143678fb63fda00cc3251fee1efc86881ef233a161c0309331008a410c9de8ddd0b7e4b5407582c901f603e400c8391139606442d79189232a097c50e40198a8e00641b34325864a0d0c1f48340864b0bdc7fb87bf03de467486883251f024b5407587db01a50c9617b81ef233a43443a080eb06491d0617b81ef233a43443a087a70ec721cc3b1432584420c923edce1721a11d8e0f7919d21a209842c38ddd232e1f6c16543259bba465a0f7cff722a23e040da919f0b6e09241c290d105ee490c3d688090b1a0d042678ba7232906d6868919f0b1a0a6c0f7932b036a012c8c4825d01e249720f7d19f05460acc9509148836b0fa42db891d036a43448cf829b0b1a085401a919303de452406382cb0f5207dc9218325038203c41db8aa283df43448cf829b265601942db891d0c1243441f783f1140202ac32093bf143e46540f786bb09d618d2357c641179106d6868919f006a03ac30490d1053616343df807301861d7c90a876326560fa403282090d5e13ac04d81b500311d8e15182b30ec51efe04c80972332196c8a4476384f64522370c63b18211876078861c8d5f3fdc8c9829d23361b840d4855708d24524103877c8cf30144962413b80460bdc275813b0975031e04b87bf0ec621fca1b80c7077a1072327c069298518be01e8fb88be3162c31d882a881f25ec20792ed20e116d6102808d01160af22bec1b90df515d646681be80df008c0374557a79e4d0420e44ef964a13bc64489bf092a123c54b8c7f1902155c2e58c008aaf037434782010e66488c20086af00e2106c452855727922174234864f190913be1648a97092232046438b250e6628f41648a970b864f1460044dda26a428418491188033006425d42f195d20bc2004c2c9001111a657d8bbf176e2e6c1c08bbb0e66137423482c9177a172c24784ee88d329bc2348bba89df10045da841b072113765dd84ef177a189426e8bb489df524c5db853d0c1e18943178bbd17620f9c5dd8735092a2ecc53780dd15f62efc5cd868f0b960e04a5e89590802229444e841b1082218c9e4939709de2ee226ec2c9092229ba234c495177a2bec5db82c9129a2eec5378b9b0e762efc39993c50b8649321d2c52f0a5a08941d2867109862bec1008e5d176d0e962978523177e32ec4ca8855108a0cce914844122ed0896399872f1991044648581108287082407e4111803215f40a282c509ba151c0888847041212ec06e8291136904ee30f822482730fa409c84cb0032082409d857d097504ee06e82c909ea521209cc33300460e1426580190272082409d84cf0aea19ac23487d5011602b40a141398666008c1c28019041204ec2ba813901fa10d43ea808b091619e42434195832a1cd474d419598e21cc46394165840206540b2404788960e9405585f11b0500664ed801707e201140238015002600641049285085612f43898c0680330fa402282c5002a004c1049285003210aa2b0c5f5016d00662b482850521005e1f48045058a276c6ee801711ba08242da4017858a276c00c80150026005c3d182850ae215842b48a03085500be1049284802f011416289db1bba00bc00c8017002a004c1048433250a4f0c43a856b0286082c13a80eb070e204c1798389138244fa4edc04504124a140228047087e0b1400a82c90b520a141f48291008e005416485a912f226d2476d0d511da3fea4dac2c91fc512c69b184b092db135c238496b9f5e3edc1478fac923326c448c4963a09241bc7d8873f20cd255e10081630f0621642a4812b0e6a31e2496c2f70622404426e852f2765249e65d8cc924522efa121c24320e11dd61f180cd0ee9248601d822c8ab714b42ad405d80ba03a2052c1ed014924761ac8248923727d4603446fa55e11ba487c4190091242e2678470907b132c267846e8beb17d4142477da3f24ac42254137840a070c09b813d107916e68f785b921360a6c81e45b98efa40948118fdf0c3a3cca0d6c1ad21f1120e10293250379055e2dc848280d701ac0ab461d8c7618720f2c1e5089607940f748e986a6194c04d48d99aa618046a74843905e281c42182849157036406e890b08bd21961648a2c90c30c549a7483d837625b40dc47078e0e1aa2414c1ed26ca511a410cf19107a112a409d3a1085519e62f786788dd3097c12e8f9e8a0b02b42828e0a815702ac70585f50dd11e4e30b86bc8b43237c0b4825904be1682379c8ab23d11b463c98c4f18122e6a365c48f18691b2614e8f4e8ccb255c49045058a0a1182316c84b0c59194e055839f28ae27e2305cc81190e123c64446078e2e1c7448793448b0716243059237245d0c16182830106363e0229ac9ed21c9149e675882119c9136e4cb882913c107ce18481f2894f0a04141801d1215115638b871d171a4d121b8c59124b90dbe17391070b124422173c5870b0616048854287a74e4abc14386cb0a0d09f614e8fcc838f0a4415588dc82d323a48bd413985925212052c1f1023e194a03dc1f90c0d00260048063099601ec39b81c10de501ee00480a500c60e1c39d83e9038e175c2ec864100f6257c1aa86c880f700242658471014a002426583e907de071c32085d90bae10f403183870e7604841b6891b02724ac40b486c90a2e0d6403d8cf91932))) (q (q (ReplayFast.packedGroup 6 0x2fa415e814718ea1444090895682c70b1407d808b011a0b245d48c7118360f645f4851106cd0356019838106da0354a47816307720ef460a4163859200cc1c0836d01aa523c0ca82c501f603e4045808d07120de41c0836d02c6261c63c8c3f18ea319c61081530d1e185c0168c590d7a31bc0c3869708ae148c47c850c82c70f8c1c086b902c630445ff8c0b181e185c13941638d7205c41c0816318e230740b0921f265d058e1c0885b0c02306c63186170a7a1a3c0ed40d580660e041bf82c910fa26fc615885b0fce4c8c470403381f603e404682c901aa0644019838902c626fc05d84a910fa12ec368812903ba088447041dd8da618041f0907e82c700cc06a8191058a0db4164948f02c631dc60f8c1318f6185c300872d16da07720b1c36d291e03540198389058a03ec07c808b011a0b24014837502c60b4c68a81531af6354c117848f1ac50b4e164808d011603e407d836d058a0354019948f00520dd40b1838905a6247c0a9847b058a247c019838906da022c046822f06e332c42478cc085a70dd4014836d0c020b4c666826d122e3442169c3710712054c16943718e5a06449ad836719a90b4e3008389045e0b4c363848f19b10b4e66b826d122e356a0b1c389198a336c6be8d13273609b40a987f30fa24cf46a7822f1abd00ce164803310fa31dc1ba83a8806703541b680fb01f2022c04682d3017612a44c18c490312026c0a38163006623820b1c12903f201c40b1878310b2265463942d386da03ec07c808b011a0b4c1ba8983189206241e683f318e61c5438c83ab18ae123c08a89c918bd0b4e1b6948f01aa0b14045843d06e60b4c123891f187a340c30083c5079a477c12c913285a7022c04682df1a3203e407d836d058a523c16f8153142208bc68f848f06e108be3b5822e82a7009417081530af615bc38b899e845f00b43da84530ea619b206ac2c901aa08bc254837505a60ea669382df1a250b4e06a80f901f60db411784a906ea00a4045808d07522f3c1ec8089057a1c5438c80d105a60dc21d4c0d5045e12a401482df04822f4a1b9cd2b05be34521b8cd1105be3492169c02d091e0b4c15387b5285a3462169cd0b05be347a117cc49175a09fc2978c5681ab0b141b6808b059203544c18c77183e304c5d68da918f61cb41b38511126a31cc1ec85130daa0b4c63640d581f6022c046802909520354117846881ab0db4254948f00520b1407d822f01a90d9e30b860103b903561c482c917f22f1406a8be3134e09b435c860106ab123412f825905421c3c32f4241811a022c07d822f8c3e0f649ba4221a646315a0edc6b90e624eec44388ad0c7e1a9437141c9905e150a0cfc71d0e2e04cc48e41358e2e0d5438d408387ba04d203fc5191925005e3a9889306d1000685c801700023dca00bc01708724592000c00122d6005c21691648003067c000807f22220984041419f833e00041f4813922b60c64827419f800201fc88880eb0442020a000c01722ca000421b916e8003453c0cf904f002e4594075843900023dca0cfc017099e459200bc07f22220b2420385931fd22e9c40587af002e3dcc0e4916f06ce2c548a7825d033e08bca42904f12da45ca0e4c0171ee63fa413081c8802f3fa42c98ba710161ebc03f9111042a018407d80f903b6453c1f4915b058a0a5c4ec824727e2413c1ab8385002e15020edcfe9087a45bc12f81c98f3e45c2041c36722dd000613083a902be000203fc08300fe10f48b78255087245941f48fe922b60a5c9f8408380fe10e48b28043087a45bc2c3914f0392202c3d781db010645ca0e4cba71fd1020e03f843d22de161c12a843922ca381c0e482f7061a0bec82780f901f617148ad9147008a03445e58219265a1d4c2a0407f9ee6094c028837322de01fc120808322e50906075840306e1020e01a805101d6094c041874f0f620b24938859b04820d1c2e7838680ff00d402880eb04a608cc1b9916f01061d3c3d882c9229e01fc8b985950bb6166c1208347044e173e17b927322e10dce129803500a203ac2d185872836020c17b874f0eb21ec443b89eb0ba20d1c1b98387229d15f60d1846888073fa414d917086cf16dc164927122e642e41b382c5217216dc93891730c12092c1f492b5003a007c032915b07e20fbc1c28a1f013645c48b286dd05323854646904f0afa18b203fd14f01d608bc3d6875722220c5403f904f099e100c8b2422f8b2200d418a825d045d0d9e18d83e922b5000692c8000836b1f8c9c140199fee43440da919d0032447412a85a30b0e0d9c2e788770f5e32f48cf4367836a467431d919e864b03c448041b58032447421e8f8100a2434412981b5232a164c1929400836b133c0da432581e23fda0dac1b5086e46520dac1b5233d0726128819e836b43440da829b1fed06d68688019223a4fc431a825109d60fa48c440199fee07248ce80190566452415190d1036a3e0421d9195233e07be13d94b30f8106d68cf81c9233a006415991490546434444b82f7036907268cf8019056645241518ff704f6485443d815c817f161c3eb81c88033006419290d11fee00ec0f7919d0b0e0d9c4df9189017e0fa48a4919309d6467c6c780c70f5102fe3a08f8100c24cc42df90430032418c7fb87bf21a207bc8ce8587146651248c984eb1316068c07580be8033) (ReplayFast.packedGroup 6 0x1a3c8a99127238a22749dd85e504724912056c0d501f2023404580fb006602fc21e80d3011a086404580f901f60454016887905ee02b417582c9058a0fb431840ad85ee10e423884cb043203e4046808b01f600cc08a802d10f2237c4fc8389079e11a40a9896280170e2417b88df01d6301c5948565079e11a425d8129001641244e0906e802f086417680ad1ba6158c00b40d385ee237c10c81151426034c0f581890a822d3418840d385ee0eb45a6892d0622301c64d8145126e0edca558caa817f00cc46f821901aa03ec07c808b011a10f40758115005a024406980bf09ea0b240758c07194e159431d80e681a7471480280d321c102fe05f900301cf01cc86f40bf8c76039c05f8ffc81cf002c06980c321621d9c441815c817f15947e080bf1f61035607d808b01aa039c159896f2892150c15583f326620d741b087150ad2360c36c40e781aa022c07d803301f2023407388e5021a10e4238846b0326132c26481868327085408a835d0eb600b20c3c40f067e058e05d8c8709de320a086c0d50066239411980710592301c6538ca9129609a2073c08b048e03e427b80e701aa00cc07d88e5021a26d206ac0fb01aa022c12382ab01ce03e427b810d0066237c4da410d882645dc255897881ab085401980f90116023416283ed266204cc2af856b0b7e109c1ce88df01aa523c1e6856f133e1a5c4da40d5811a0b14998855f07da04cc16480f9042a15ac21380fb0066043425d80d4821b0e7446f931d1fc503561629331011603eca2783ed0b7e157c07c82150ad6109c099839d011a15a40868753030e0d7401988df01aa11a40b183e0830f4c8c36189c482c700cc46f93310abe03e410a856b084e15a46ee808b011a0b241c482e90826258c305815382522192086c3a3119d035610a8da9079e1ad4280899e816343847e090d721b218ec2104033858a0db407d80f90116023421e8071059200cc058948f1b524aec4df822709760ec41e886e701aa2c4458f8b1315f22c5c0b8826d021a1f3432f933d04662c6c4eb822f163104363e287ef071e0bec17e82a10c7640e206ac2c5059203541be8b3716a22d1c30b87310b9609b4086865f0f9e1f2c3dc888704ce18fc14d8fed11323f6a086c251217e1e8c3b584a7035a2d2a06ac3b105922e545a180bb16d6086c13680d504b242fc3d1876b16fe129c0d640d584da086c32f87cf0f9a1ee43e282670c760a82058c033058a0db407d808b011a0b2406a802902a62e545a18b331732058c5b581890162089c1e683f317221c5438c83ad0f460a9c2478b7e816303ec07c802905922e541628b4316662e640b18b6b0312026c0a3861707ce1cb4300836d087a0b7c05d81d304360f040028221079e2c2c25d8b750162096431f834f1f9a40e444882a5033a064c0f040b1816209ac150870f055902c667b80b10d2e2dfc2208b8b254a043491441638e5a18041dd86b904da0d520a9c0d500660b141b680fb01f2022c04682c906fa0ddc0b18b9716c62d5416f8153172600a42478b77045e2e020b1c0d5005200cc162836d01f603e4045808d02c626fc48f82df03b5058e07d836d03ba0fcc38c87150e5603541bb802900660b14045808d0592061c59c8b5d16be185c29c86010b96058c31f8b57110e06241d687cb04d61e8c99e82a716b5061e0ee80d5032a0f141dd80fb06fa00a401980f9011602340c3818905be026c57f8be703a5061e0148033058a03ec045808d030e24a4580419583ba03540148033058a0db407d80f90116023421e8221030e09040ca422187e61c540c483ad0756128449b41dd8e5603541be8033058a0b240ee83cd079e26fc59b8b5107fe2bfc30b85cb0c7e224442e8995169d077606a802900660b141b680fb01f2022c046818707b2065448f81db82a611ec1178864832b0ddc01482c506da03ec07c808b011a0b240ca8b4116122da45af86c702a62df41178b72832b1cac16286010b96065459d8b010c2e18fc448885d132a2d9a0cac0050c020b140b18afd071a2cfa0c3c37d059226fc59b8b51032a2d1a06ac033058a03ec045808d05922c445908b1f161e2c8c0c380d5162e0656002816281ab2c8c59082c516220b2458f8b0f01aa2c4c33883b10c020f3c57c8b1d03fa1464287418785922c7c5888b0f11fe0db41f98b1d0e2a1c6429c8163162e06241d687a3054e123c58d41638c021cc430b83bb0d72076c350848c81ab18041ec83cd15f22c5c1368917163900ce1b680fb01160234164803307020dfc1bc80d502c6061c0ca83d9079a2e8c6238c051896216c6224195858a0db407d80f90592008c1f987150e3206546238c33188a054c620848f045e310a0cac0230592062416f83ad187630e43d182a70d95061e07d803307020dfc06a80f9011602341138969184a062404d81d3030e0f3c5f3418780660b2443e838101f60db41bf80d502c623844df8b9f10b630aa0b1d48f14164aea06ac03306fe0e041b680d502c6523c6d48b9e82c70354019837f07020b1407d80f90116023403882c9030e1ae4395819502c626fc43e8c170c02185c24680050441058e39586b907020b1416481dd12562eac2348b9d0c02058c30b848d0a72088635081da83bb03ec045808d07b227920cac3b10bce0eec4df89291735061e164898711c22ebc30f83d90136)) (q (ReplayFast.packedGroup 6 0x20607880310eb21d9c040800724950b8e01e880925210b5e23289aa85a70d5c43441e583ce079215ec2bd058a0b243d1917729090b0e296822e857b0fa414882c91c890ac63e587df11810ab69408a32854f0a6c79442a59e421b247ac42a1822200ca139c291048109ae30b82b084d31bfc38342678e7e198470d93ea84ab025c2c585fa848721ac45e42419fc60b244c4423b8cb605a2056c1ed0159008634c82e28027008400941358e4604d211cc0650e8d08be1e88704844b101c48c407b83fa01ea110c0010fed037e31580de842f286ca0c4215a7fe1a8a107c72f0a75004e009891482170dec08541dd9f824fc47fd418b89f6062c9cb41db91724c820eac543050906b64a38c0681531184054845a833b254ca4f41959846263480081a320d5061e13683b919bd05b6396836682a705b4235414f899604420a6c51108da145a0a3c52f0fb9021e84d814f2136021c84885e3030e422c0a6858b0bd2051c84c414d830e18bc8454147810e424484d81872116162c21e8f45111e202c3b393d91f71021e81e81531e8a426c0c3908b028e42640a6825304ba411c04390708313393c3a6888e828f426c0c3908b04c2051c9f8828f0cb641520c3c437030e054c7a24187a1363ee484c903d021f0a6c13084810f4e21cc0b34087887a3d1404382a30566415484d92a11f71021e84d818707d242042db932b003e00740098ddd211a247410a863303ee1abc7dc843d1e8a0a7407880870842425c8488501021e118a0c3d03d0e5210f47a280350b6e09241a8836d25b2165c845818710161ebc121829908b22faa087c10f0b51061e208908a82cf161c31d921d0861054e0a984392115054e84d8153029f053c81e4153a07a10f484c816704be054c8384167829a40f20a9c36d000240f421e90991246090c0a980131f721e7c00582550c6a006482382f717c9054e000903d087a426404793f100c20954823414f85363ee20a6c79f1f71051e82380510b8601c47dc80f10b720d220a2c2fb003104ee0788dd4824b168c510410d88d249d465240fb8d6e144c25740f9838a11a2007d217101a014c23a800f084503be2908d6e81cf4b2c1b240d5892a330a069c0d3164630fc1bc8c7a81a7034c4e68b9881a70e041bb8b6281871b7c8d491a30db6469a060c8cb037902fe24282bf090d02b60f5839a811b1ce4019408b9f220c247bd405b8b1e19ea019c20907e5000600082c507d200cc14880fb01f2022c04680ad070a016a058c255002d02b600083e900660b2421a82c505221e8c98a843908d6521407d80f9011602343bb821b00b623a409d84d1099216d462889a0806710e400083e901f603e4045808d015a0e1c019846b08e2008c26484cb0686045449840ad815a00ce01980710592329c4cd8ca9194a2ca439a820124463282056c001070a10e4019807108d611c422093230a464c7423480ad165e321c6608cb710de330a056c5230a2207f4112854910b221543c18845124e02b45968167190502b628882250a9221643c184ef264e0e9459a409588d6323c63e8235180d024e0fa82f0802f005c14d82991fad016e01188e7039206243118846802f44cc14b8fdc80170a5c1808634800700ec14693ea800310e406a8033087a000480190051faa3fec31d8016800300cc00088df000200cc00580d50116023421e8217000602b4478803d0822202c3d7805b0536024631d90de80b710f447880fb01f203ac8e2912921c2095470382f71092034425d802d032202442d740038066000406a843d11da00f400191c522520b5c411400380020a6c0018011858a1e8a001c033087a437c075843501610006019800b01aa03ec07c808b011a10f4000800301220234045800b042e004402d8189058a211a008c01100b70b141404011a6c60354005808d042e022c016931901f603e40c4809b058a0fb44214003859203ac02d91b1235e02b400180c30ec21d9c4128883093628946ab84732356177411d89b48007085c01c906701a20b0c653400181d6000402d80ad0021000600282c901d6000c0488099012a024c04b9153221a39a4000914d22aa16142d18411029a18ec2f4879b1006242432b85dd0bc2177c014887303fa11cc481802d0b9a026c98c8733028e343c931400b886a002a056d1b10c7646ba02dc8f116a50046444801120063f547fd8017920e3f02008cb531226005a005c00b01aa00cc07d80f90116023421e80eb017e03e407d80e7087a03ac0089127236e47148dd80ef015a075486f401181f203ec0739315087a03ac06991b9225246f41fc820f00b602640778475015a02c440a8811101a2c6c626803b0ece1ebc008882710e216b423680c110a6049424c83f50a220592069c0f901f6039c21e80eb015a034a073c219015e273a069c581016200ec14d8cbd029e4f748da40bf8432400c7fe90051faa18ec08a8449005a02bc7ff40ad8432159408a802d012202bc1a680ad0162437a056c03b0536030c3af8767101a220c0569127236e03bc8dd40ad84aa137c8914017a35e43549fa914c801710f4046808b01f203ec01980d5017e034c17b8219022a00b400b87d501f603e4019808d01aa02fc17b843d0116034c08a88df000a0b240568c07194e26644ce8ca10872002c44482f31936191c1628c7d1952185c2e58731297a) (ReplayFast.packedGroup 6 0x40b4833828f008606f416693c7101620143b3887f09da1b6c1338fb080d30bbc176806888af00f401b80431e4110ae21582bf149110ae7a6881f1e6907fe078858d124249743d68007281106560ca80b481cf10ac2de80e682f710dc0ec414f800219aa082c17104da0412084c4c9001103de3c087850f1e1dbc97d40b588d22c0c5ef8bd7091a0b2453b8ba500fa121c0ff93270efe20ec9cb849f0f0621643c2876f101e106c0a5868f128625145ed814f292e499c2a28511019607b45e080f707ce02d422b873326ba04249e284f10c9213fc2e385c917b220e441a874902f615745f0861b08b512365ef8ba517ba2f5c2468a771b262c0a246c20900024a144d044879606121c5ef42698e5a123444f82690d5222d438693d6891b1cb444588b30959121e1c08ba489033cc479082991e510df63d585590e890d4e01a8f3e8037006c3c3883305e729dc6188ad2857f0c4c15f428986fa110c01284750229037626683ef058a0bcc1a9824b01ba1324949822f0d820a2414840dd8d060fbc39c832b0cb203749a889b481bb08642ff80dd01250bce195838684971bbc12582c90dda232412580010dde1bb43cc84bd07d621d2125c24b0de20cbc26684710fcd092e378832f07e60f4432c82f3004a32cc19884cd08e2092c957828109120b1c4d7424b88e20fa446f8469165231fc08688a0826704cc12543f387ba0fca23ac2b5050109361af85bf049a007c22343f38a621964103873907e608bc195934705e50b3e1648063059d0df615b9280800b00141be423d800a08f2231c0050ee911860028c8a88b700149dd4459800a4f4a22bc0050ee51126002878a83c300140f04431800a218a211c6ef0dda02da0d0c1a11481103e8e190dd0612460a201c35112790ffe04984ea87fb16541fe809c845b00d4129822c85d70a6c240426f8b1e09bc92f88030aa6483a09bc13705d50ede4b386ef076d0ed67c293f11e990eaea549254872f10cc21b83a9087a07621adc0010ced01a603488508617005c7dd425992d60a5414d9028837b0c2c0de8087060e00620dec3090e0506d62c6858921c505f61df812902cd0256312851e80bf159402f825104be3f6a02fcfcd04b23eea02ec001087210d44c5805f070a0fc41f7843d02fa017404a82cb26e2290c54c40958c4e191449d860f012a2ca46548c8f153231f40da889a80bb262c491835b249a189c322862100ba06f21adc2cb26e2027a0bec001087210d44c5892300be0e141f883ef07d210f41488a07017e191416582b502fa26cc0dec5030fa905f61f4800105220fc421e898b140e191421a80bf135d03a67e68a4f21d9017e000805e81cb4d1496184850d86270a02fc05f086a10f41f8924d13ed017e21c898b01ca0fbc1f4843d02fa06f41ad871f06c2017c15b862b05220eb41cb846880bf0d6c1b0871f07de05f402f80e507d206f421e898b087203a404d838706a60eac9798291059611a4310839793e625e45948c7f193604a41da830e86b70fc421e83e907fe0fbc0be84e5087a262c21c839701360fc4322838706b626bc38980b6872f0ad41cb417d8872262c1f883e9087a05f4281846b0bde17dc1ffc64507eb0a4404f43618576410a0bec9af0c4e1914953817c829f29dc5ea849117b503961f48435008a0ffc1fa814f06c24b4c21c84d100124c7431480e5135d0ffe022800106c2132c19b8439087a16640f68329086a00a425c8009135211c44d743f580024c021f0c4b9274d0ef617d831320bd0afe18a80868513150c144413583f239c2089c329022604d41f782bf07e20ef215fc35311d2150c96f82b5057e190c2d443bda40220743208778876f2324376896685d30c7436e82e8817f4dc43d180be875318949b88a28873b263c6294167861e41cc0b3843720f9059e2e1839d185240bc83f8fb302ce4ce465e439d861e10e4839430fa0fe0ea483e8fb306ee201443f815d2096202c3d7863b061e3cf41ce8061205e0a6c3cf92430a9a097c17b82b30da6419412593bd0abe15ac1a8868909d50e76820907f205e0e741d4c30f087a3cf21ced07d071f18ec483430fa05e0c3c0388c29071d0c3e01b807120fe162c948880510fe0c3c31986410c860e3c12e894f20ca0e7482583a5851e50821cec837056600740cf8560871f0e3c83f430fa0fe00dc9488801242a0e749f8828f2096162c18782cb24320a8c8208189086641d21cec071061e41fc4a782cb05460acc825827b1f650e3e3cf8fb2861f41fc817858d00023cf416480eb1f664c9414d867520820c3c839800120fe0b2421b907d18521b82187d07f205e0a6c2c68f3d0f3e17ec6148097071e412a056c2b3073a0fac1f680ad14810be618682f9061e40aa1d1c03b0b1a155a1cdcbab017a3042134c2690dc50e3e2db82b312c20824165437d87ce219a15fc2bf0ac10dee348852485a31dc4168872086ef16145d342e38b26010c11682e30f590dd6030837380024b4a1b3c6f3086e0dba1a6c34d20fe3edc0d4909486c30fbc272435585922c7a11ec171276e1e5c54f88b7047a01340f0434f9f2e11947ca434d869a069c0d1901c869b403c0d291da86930d240d381a520190d2651391d885e3068c178433f88260022178d01d0dba407a175c20703790ba617485590b05023e000808e85d3162433d92e90819)))) (q (q (q (ReplayFast.packedGroup 6 0x36a401381c5022226e20d8cb29169202840e883ef0e722c6410d821d053e1b1414881b1051213ac2988546853f2ca439c86f5043b2c640138b730dd623245ba85cb054e43b20e8c02716e602345b8849514b906fe0e28c51016906c639c884b26ae1bd20b5c001250a1c42050cb4916522c641e883dd07d20fac5b280b5014202f452e82c5167a09b40b5816f8502112c00a801d011e4f0a0b5c21b0fce42c2050c3e916522d2458c821b0fce3f02013c2c914ba009c5a480a102d60ec41e883dd16ca02d459480bd058e2cf458c80cd04da086c08287c3053d05ae0b5802716922c64594821b058e2cf405082c914ba05bc24d8b6504da42cc103828303ca11540bb416f836202d20b5cb290142009c5a483b3077e2d9424d80b48143009c5a482c914ba2ddc050816b16322ca41e0821b142905ae0508b77004e2d241648a5d163205ac1638b290782086c7e180bd016a081c4fd844d03ca0ebc3be416b81422c645bb802716922ca41e0821b1e9d02865b883b116ee009c5a4816b079e2ca45b281d10a2202840c1816f1632086c0df87e707d2438a0dfc4d1040e06fa0b7c02702de2d220e8c6b9059229741018027169249fc0b7c67116e905ae1d88b7726ee0b2452e8203004e2d245ba87e71e81009e1648a5d16e2009c1d883db07b20f345948b77016a206c5b2402796e20b2452e8b750e6605bc0418687016a2ca40b580bd004e2dbc9c283b911ae2d920b7c2c902de2dd452e8b7116320e145ac869106da2ddc3998203058e0fbc59e8b29046a07445b2821d0282056c28882cc843b2ca45bb873314ba080c05a9377017a0f1416684cb201505be5bb8b7105ee1cec1648a5d01da022459480b526ee02f41e28555201640240b784cb043a0c3a24dc8d707e64db2240c15911be057c08042a5957e341c24a8d08824b04947eb429789020a9414d82971f3505ee21e817a89330c4c186830e891b0c5c18a903a88af4074146917888930bfc7df443b8bae257220cc43b08d5105e22b89751ea200c47e2403993623f1401c9030820b1f2c3f68104881f000494242dd85ba103a201c1d91f0a18cc7c784031eda1794793803d11c6507a201c65b05b23e247c3851d1e4d0d2e99594510c890b36348812b10b21f8444f834b059a4e4435543599bba16ec245435780460704949404785560acc1ba895106ae0d641a883f107de150c023884681f3048428881a501f10ffe0b3917f06260bf486342af93ce0a9e13e89e9220d09f614c827c84df1a94137415d88921f44157409d92a609741b6895107fe16dc01184030b2a0a9c18982fb02ce3df432c833123f60d7c04e86cd03ee0572201c25d07fe3e7418a82a79f263e6c153863487ff104c2638f9b1f2e0db41ff8f9d0df60c5436d88db19d50ffe26c838b838a3c7c05a42dd86da05146c642db8062160430e4259903219520dbc1b721aa436c86282db082106de11886350f4a460427991ac8117022c7a641a1836606dc04d404180862d8201fc041007e36ca080c25912d640ec146905281db03b426384b5085a10dc20c810124ce33c407081a10e761a7a0d0cd590592018ca548754820303b4164842d099a12d426784c7087210dc0808989059210dc21c88a90b3a05361f482908203105c080860d03420b1ca5483ab0592018c0a6873b115219143328f650806169a0a6c2c9029a071445483e9015a51120d0d4a90a0d0406678854505b903b621680ed13ee26ba076c4c7099e12d42168439086e106435881a107222684076948500524c9410483e9048219ac10b83ff038d03b638886b108320b141049485048203f401494450cca036406b810101da51241c088de834310e421b842d091a4c540d0871927860824019948504820e2c2ce41a1898e133c21c86b1085a123498a89a10e3e1c643919325278610dca42820907d2068410b448d898e12d421c93250e3e142c38c8723005e2712243c3610b410ffe1a88672873302dc1cc844287270bdc1ff831086ef354424a8d4c864b3184621816d18310bbe7b28dcf0cc90bb618c831b010d0b7616e91f0850f02bc14391f085bb4e9c9f488290a1109c614784f8828b0c540a2414d96f20532133d125238243743408f8a83c305c40f087f5072508b61388212833711ac05a416585ba5082026d23f0ae609ea003cfb1009a3cec003843920cd01360039067009a10dc836404d85da41ba003d06f009a001c31d906d0c6640b42c58f3b111e202c3d7840704ce419414c851b045a021c81f815d8b2a4b62026c0070c760132003cfb102ba3cec0039049132641ba005c0970b260a342fd400782ba3cec078800720da101c8168901278e099c81f880b20ca16dc3b382970016146c3939057010e1f64834415d800e013621e906c800f101c1bb880510fe001c837815d064a0bbc824906500c20a745129069015e512a003cdff1e76001c130902c800f1614078890906ee200c439880b0eb2152ca638751000e01340278165040216bc0cd8460864b0ddc402887f02ba412420380ad05df419c81f838f20590bb6087902c84cf0bbc82482ed20ce00dc8379291051e202c3d7826717d50bbe056903f04a641bc833879f1f610bb6833803700e20bb431982c903b2190c320806320de16dc1fe85dd283e0a3c056904885db165483392d9207e0c947d84267810e) (ReplayFast.packedGroup 6 0x1f4452885d0035015605284330b2a170c96c85a90a7e4bdc01380a900aa285c095936b134626bc15288c326e222c411a8146825749c42d985950b624b64052843d08660e44202948507023da40ca82c5079a0ab412085eb051e2912054c02709a214fc2ca85b124e2029421986670b8602a41c88405290a0e040c540a9a6d6268c4d7814911860e040f1868f0d564f143ee88a515b22b4c05a885d02c1029621e8433086e165426886e5025649c42d883b7015212dc97b856707e208340b789af014a078a0b7c39107de0b141c2816f04e502a609592710b660edc26487790b5216542d886e5086602a41c8822f058a090414182908257132432085d70dca190c1fe81770656134421e8433086e16542e184b702560294245412b8592134407988a90cce0db435688a510ba0cd416484b7025e009c00d807d0715006e5678ad302561a3c00d895882572b645698787040204aa054c9af090a1b0c05441778c82190c453817707d2181a0cac437135e08240ca80fc84ef19847b6426384c609dc264930c84ef03b420142639f1e16542e18437099210cc96c8f851f0e3d7c2c5847104c602cc4618409004e4a1c400820124461e22131c437099211c42ca92710b6616c421184d107150916264846684073e3c33a912883834cac131801d0e2506fe1c281be824b3f0c092900c832f104c076416f839217d203dc07b08f2234a032c24700ca0d620a4cd3d159e125469d414799a2334c24a8aa6826b0fbc049408382921182022cb1f18e2020c63c8147132a215c3c78859113e1e0c04a872f008a2a44101898112fa4c2c61682d3188e0b7c1e68c3b0d2230bc1bc841f0269051e0cb8bab012a31c40418c790e5e0114548820307b22c7c0a38385187611144d1816f10b231ac2898932828f01140cb8bab07b2081c0a087ff01121c6416589a300b2004c297814726e252ec65781e31819065e04a8c2d032e0dfc58f416f808a05ba0cbc0c9010631e461683c1012a01145488c710406065c4688c6a832f01144d1816f85fa0162093c7fd0665020e02289a30106042e2968d7081071ffc022808315220e6c0648bab185a0efc63887ff008a020c5d58095032e31ac548931f09223172041c4130a5a0b2c1038739010636a41ee838705864d1c96194ab2526110c341827708de0912022c0451756042c63c835501d60324638872f012a0b149858161183a30b442c88550f061f8444f87ed2736311c16f8c3b0d2204d451a93831cc60de42928127127104e61f488de808b315409c83cf058a08240b780c902160f6463c87ff18e20b0429780450a5631ac28982bc8273042c63c820906aa04e406482c5183a31540e08c4702de0eec136914b24a221f209cc0010272120a085c10b17560f7417a410b821630b40648355077e04a413f808d0272059a13fc355021630b40948c7107d20aa4022827e85530fa4085835510fa001a13fc09510fa319400384cf2755042e1ed82f481ef01f41df810b025203da131cddd07510116022808f17961aea08dc6fd0536046a0e8c58d23d5065600082c91156117c2d4843e82db31d460d816d1889062e0e2819482a3098c12f825d1e5d03266539323198e32fc6628733196a1a3c5988201135a1f1c288852f0a46525c2348cb910b2215498586b702e6062c3c1883f0fc2227c4228c8909ce48a40648c9705be327425f838d08b616941fd40c982e61adc399868f04020f941bc8151146a4e0c064820f08fa096c154847e838314bc13f41bd86f22e8209ac3790269029602480a4829f06f40e0831503a1009601280150412053a0c7cadb141d04ce0c7813285ff0dfc04a42fd8826148c88942f5811a05ae104816a85a7146434a80bd0ed90b3623b845a828b15a41d34111828a044437e82ff0e010af63468457051e0a6c7f542b18ae228c2153c4cd099e0d0a150c29d0af909f613e93fe849b1c5c12642258b1a0e920f5c1eb05a50876426850483c7157c10e4039844a00e2053c0a708e9015612580548087010c1a9401f83da078a009c01f00250a4e2c285e8818315d406040c78526031a14fc8210135099614a89c080ff07f403f421d8ad6109a0f1c1e30ca507d638d835f0731074617f831720550706043801905fa06f20dfc2f5068506c622688de82231c940a284491fa1041605e8ad50c022b62059c8d919510256639809518f604445d680b318ee0b245498c13017a0f145b682c7183e03340d88c491cfa04143c641b1836202cc63b82c91526124462f873b037e02fc219924c837f02cc63b809518f604445d682c91526304c05e83c50e5e22144b241b1816631dc1648a930922317c39d8c57058e18944c181f503621894926843b0d9a17e20d8c7a3017e28e492641878d0e212a0b5c40f0579025604a8c77016727bc2478209081e317a04acc5705922a4c33e8c13058e307c39b862505922a4c0888bad017a260c0e080b7012a31b40c38c4907a202ca04ac5290129044698e8c56804f009c4dc8209004e05aa050cb19004e2dcc05085cb16e902865ba80a1004e2dcc39881b1037e0db439c838516b21a4408882c516522cf430b82b1046a1edc443889d04ca18fc354828f0cce116435986f4837f07440d8c3db0141044601389b881432d245948b190436028439c81b1037e044405a83bf1f8602f41508a5c8223)) (q (ReplayFast.packedGroup 6 0x4dc23482c9019203ac17b819d0352068c133800703f200c40f190e10122006c0da90e30dba0204a0890d9002242c20f1c1e30d0218d4267912083f33d3431a84d51f09078e8948f69045106767938fc11faa1a048024153801e08540008153033a00be1648001005e39120ccc42d26e1054e007821500024c949e182c900460a444778953008a0824162928501fa0a7c225854328e60364172802d082a054a007c00f05220b240118199058a078a0ccc00f00020e140e3816a801f003c065c001005d003e120800f0592008c2d480af804a020e2098978801f085400093c3264a04dc0578001001e44fc0b5400f88d20b24064836d000218ec007821f03f208240b580fd04ea032c15081990105087e000802f10c9020e1f28082815f0e1416480c9000200bc05742158002085499285c1043d0856164821525b200040b6421f84120b144b042158abe000411c814282db065c21f40f9a13e04ec86a40f181d619e2062c2c91c8a0114192848f02d902be64a848f1921028e00e89788103510c2f1934280e73f0c8778081086e002c21c8f4f05b642842678167014643a423290eb0cb601ca051c437001610e47a7863b142a108421690e68103133c26381c5137602d2039c29101f1011e0238073052e329a039c297007a507c2f185e51f2a3dbc029c0af02ed011e00588bb13262004405880d0f5e0bac85982d921ce50e4239860d0f9100d600580351176264c40587af05d642cc16c8407087d00d614b803d080e11aca0f85e50cb63dba005d0ed001610e48e6900d23be0abc3cf8635006a469449b8375093100d68ef800b08724734876900d00ba1e7a007c00b0872473487682af0c6a002c21c91cd001e0abc8768499234a01749f8400f855e002c21c91cd21da014c31a82f72601002e8ef800f2832002c7cc90ed0b1a00d4806827d01e201cc65e93dd23a9003e7cc800f21da403413e81fe801f002c0078f9900a62544157804702ce403407880f923b202048af85fd05950206159818b09b60b5c10a4047899e002e023915f21da47347cc800b2019011e8e682732832003c0299218801f43b47cc863323be163400791cd111e09cc4058803100a027415787670f5e209443f8beb0a9a40340788081018a0dac24e400fa3be3e64051800f0bc6475432d900d04fa50640788072801f477c051800f0c660abc8768f99006a37dc5259419008e136a051c00f23be18cc8768f99006a457c13884cf09b5003e15791df0c663e64876800f23aa403407880732832196c8af888d26820892007d0ed23be16343198f990bc649046fb887b12a2506410f927d22be4744051800e80e743b48ef858d00a608b45448e2308ca4e02029d00d04c610e47cc90ed055e477c0ff805322be43b413191df055e10e4075895128320acc039816704ca490c3d68765018a131c1a442658316136a039c4cf04c5014e876826323be163415784391f3200c407580971c32179413292a100e62544a0c838905460bdc6ee8b4523a2463c1fc805305a1098e13180011f31098e8e6803700e203ac8ef929110161d9c87688fb2262098c16c843e84e743b413e93f084c7457c446900c845b43b48ef858d055e4034116915f170a0b8c7cc8439239908b680690ed23be32f42c682af00764f748ea84cf09964abc2fb80af07c24b8a10fc3510555033e45f814e817310f448684390592087c39d82c713f6033c51e864513160ab431083610b4202e4454421f887a10e4164821f0e7628f4322898b0c4202e210fc43d147a0902109c3610e761912102c1690c661304411806a83d710dc00440e1a4ae03843d58559048502ae0f580ab013505761f3815c840710d421692cb03b1075e55e8ab70a262ad20e8c3ff05f2001c18c8303218906e62c881d080cb4dc403240e185321b7407041b384a23daa0d0c20321c105fe607860118e905167c78f8504ee3c9a071c027025202d2044c6f300362222035c213045a075a033c089040a0b146ee806b03da019c06b80e307d24d9a071c433086a51141e1931d12e10226265808907d247cc035408980c6022416580e300d502262678435141a0762035c20700d60fb439c83f10fa606e40a084cf09a211c43f388ef018632aa035c207086a03f403180d102fe13f404480cf037606cc0d084d1099e14dc219806b0786051403184710b3225543f3884f059627744af836505b2237c1e9417f886a081c07e806309a20fa43e9809b037205fc26783c308e2002421489ae841b163411841e38b52065616580250509062e1a883ef07e224ba0bbc73b140e19120b7c21f21c1058618982fb20c105460a88a2e8293010c1184147a9162812095c07d180d023e047812b010e0c6c79a412b86320c747ad408f82ce15b418f8f4e802b007400a808e81cb135c00340e18b1a1812054c46d09a611aa052cadf137a193412c812906fe001a01fc03f206102362f9864303ee0d7c158401b899a19fc00d4055899213440e2401b8036029404680a9099201541ab83db0fcd02a6a4787e6811b006c052859501520b2493885b10b66108c04640a98992006c052843d086e01541cb81d906ae090405688de80ab1ce403184330b2a49c42d889af0b66078c21180e101c9006e26484b7014a10f402a86330592175c1cb897f01e622a401385950cce170c1c082630d5a) (ReplayFast.packedGroup 6 0x8f20b2c29502c907861f181e0834f069c17842e986ee0202045ca4701150a3e14783a2853b0a7417442eb8b1a490c1be930e85cb02d465480bd02ad0b8e1f48002824f049c45b42e1a6e201620f5ca3d072e06de00d81ea8257237c0db40a7814e10f426784cb072e04842388027055203cc1c0840305ae01f49d58142814f006c26780088087009c09580a68083002c1308002807f0104021803e83af0c0482d40018002075a052c001014901ee000807a85b300041fa410580020412026c00100990b5e000839c835b00040d642d380021d72168c0010df10b2e00082f2801f003c1e142c9800229ca162c00f0f690b0600089b684b3000412c42b1800211e2157c00113090ab600088a281e7000407942a9800222a2152c0010f750a7e00089ae853300044de428380021932140c001134509fe00788f484fb003c47e40598002016213bc0012431027e000809e84e70004a60427180023aaa133c00126dd074e00781d284cb000416542638002299a12bc00111d5093e0008aac845b000455e422b80022aca114c001156d08960008a5884430004542421f80022a2210cc00114d908560008aa2841b000454b420980022a72101c00114ad07fe0008aa083f3000456441f780022b1a0f1c001159507760008a5a836b000453841b380022a920d5c001155506a60008ac283430004570419f80022b720cec00114d506560008aee82df0004571416d80022b920b5c00115d905860008acc82af000456b415580022ae20a9c001151d051e0008a5482870004567413780022aba099c00114c9048e0008a6082370004534411780022a52089c00115ed04360008a7e81fb000453a40f98002294a078c001150103ae0008a7c81bb000457940db80022bd206cc0011551035e0008ad48197000453d40c5800229e2058c001150502be0008ac0814f000454c409d80022bc2044c00115cd02060008ad880c70004575403380022ad2016c001151900a60008a62804b0004562402380022b42007c063000300b40b5800f059200a42d480cb0002008c05782408003003c00082c90b52036c0a14023829a00b2007c00f099a008a007c02301020004016803307d2003c4ea820910e9008e016802307d2003a011c09d000200b410480fd01b24a140448023004a05ac1c383f111ba26d42099177010600cc2cc869b109901ce001800b04c201ca040c001011202040538209250a0a449918240814f0004053814281130fa4016408190960004992802d01ba06aa019c001087d00b6065802d0002022400d84370de610cc16480eb0066521423582c50f461a4c2608da302b100ce058802d80024c9416480890b5214fc016843704120b140ca8a01010100b616480c9005a00cc1b88e4507022192016c001058a0824044802d264a2802016c20900020224219801b018a26fc1a08219123e0b840aa847b04420d6c01640c5937e00041968941123d00ce04480330e32048a058c001264a4f0c04482c904120b1450088f70b520752055d323016902260cb8089059200049e193250412198ca42809b01ae0364162843f08d611c4389811702ae1e8c28880b707da1ce41d680c4813b00041628ddd02d9022600082c5032e256a040c081000203ac79390051f824fec7ea4081800203ac0448081013a29142f6893e813b00041da81dd03fe03e2040c00101d60682023d4450036011c7c881b31eb5011ea468146806b02c4157400d909205840b740039e9e00d40068f9300363e7414b80031efa0c2431a4003806a00347c98f9b008e3e0c00d8f9d052e38540b38f290b260204400880b100a48543b3887f02263dbc00180eb009902060068f931f3610347944047806a020404e800d10c23e4a006cf9b006a006c7ce800d099e131c1c5400d9e520a6c2c6803b099e059c42f831f0f5a4f74006834e806b065c7cd8f9300160e3c7b0863b1e5200d402340a187ee337420640998566067c1c283ef07e2093c2dd80aa801b0a5c0068f288103006c7ce402f805e020400d8910805f020400d890d0e6e020437686f10592018c0174081810202641f48816813302042e187370592018c6d480f1013226fc1ea8619264607dc0868ca9194a1a2c05040f187b6252437d40999b520204163884b0e6e0b24031817b2656007414082910c320f541f5813281231bf408d874281030b1c42587370592020436783e9249a080c48684e9087e4c8c4548241055a121a040c4c7075500c6183822a805f167c05b4011a6da0f5c1f986fa801f003c10a82f702a600440178031099a0d12018c2f7042a003c0a98011099e00be0448001052e03ac017941b002d00be4778001052e03ac0178f69010242aa017c001052e0a741858fc504ae03c2008c00f042a000407582f7012200c4017801b068a133c04481371ea23c845a985ed01323d240088f52826f000409b8f6927e23e82017c001288a00ba09bc001082e08343d68809252200047b18251005d00c6048803104ba00ba018c215001e054c00093c3264a04dc23480eb00623da485589f11f9e06a488184d5011202066ea90f48063024410a800f0592032431d80311f9a3eec00d8257068a03c49054031812208540a980310102095c01740818592032431d80eb2152006c85685890dba0204a0890a500224272048c215001e054c00093c3264a))) (q (q (ReplayFast.packedGroup 6 0x1fc106408b80c2022c116408580c208b4042808b8c020832042c21303e60bf40308001045a08ac3478033082608a48f28ecd002a14bc265822505623e84844820f02be18dc1694061892a33cc5a78d93185501760f8823906d1014611f8051010900863de840c802b09fc21e805d002a10e413b8435037e4dc42358977013e00842d0401580c20dcc0df82b900ba022c1b0843526e209dc21c801508e21c4c264931d12f213dc12a83ed016e0d7c1a080a480bb017413fc435001206fa132c265283d09de0fc87e5037d070e1ee94ab09920b541ee934525861ce4103821d038509ce24481be84d72c34300813684cf067430081bc844b2d3c112849502c909962a887b284c701145d48495043109669bc837b186d002600482e0814b0024052404580120112059c0090165032600480c884ab002416c410580120412124c00911b1091e00482e881df002407742358012246a119c0090591087e0048b7a84270024160421180120962102c009150d07ee00482a483f3002414f41f380120a620f5c0090505077e004828080b3002402c41d9801209da04fc009013d0756004887c839b00242d441c18012099a0dfc00904c906f60048262836f00240fc41af80122f420d6c00916d106960048d26833f0024691418f801233ba0c6c009033d05ee0048bf282ef00245c74175801234820b6c00902d905ae004816a82ab00240aa410d801204320b2c00916a1058e0048cf482c3002467d413780122c2206ec00901b9036e00480da81b3002406c40d78012035a095c0091ad904960048bc2821300245c440f3801235da076c00917dd03960048bfa817f002466940b9801234f2051c0091a2d02360048b96810700246a84079801235e2038c0091a5101960048bf080bf00246b34053852a0952025c413004d010e0e9836280330c0400c4021817e2de2004c0210012104c08484708043002401082c700860084004873b0c8a18840f580150105010e2098a228043006c004833f001210dc238804b058e1cec00d85d9099605ec25983450682010c0e08021079a093416780b680970024163873b0036175c2ec81eb0c8206dc21b846b08e21bcc3d1843d099605ec259841700860d2c1a3827f00960234179812b05a2058c25484c1012204040ac93b102c900be017913e80870024124824700ca15a40514039857e1234885401784a6005a017c6dd0047283c558818e801300bc05a802307d203b402a8008805f09cc013802300be11cc01783e9058e010c01c838500a632ac63e8ca9180e323c395805d037a1a4411a80030dae2492029c02307d2014c14b8291002a05da01cc053004603b4084800909a222fc4ea80391e3e0054998805d050a0814120404380a60b1c01183ef07d200bc0c8802700e2010c03c80ed0212002426888bf13aa0a440be81d5184e149c177407980e2008c1f4802f0322014c31982f7070a0a440e382ab043e06b462c8079078a049202fc027004600bc1f481eb02c234dc6268c9f00ba01f41e2800280a706dc011c1eb0552008c0798381004d008e07681eb058e0ab415480f30046288c0ec80310b8608cc01382d700fa1ccc0b08143254a1754a5e402383d603cc21e805301da02e40cd81eb058e0ab4154802f0e761914307824100be0f9c05e82af02c2050c04081fd0d8e1a3c261820f015e04dc01183cd0319014e0f580530481029e182800280a7029c02980a7147a029c072814d0b3a0aa2053c175029a029a0bac2c70f45029e07280a703d618320b2d2f91061029e05381458902009a072c43d03d6183414883e903d60aa410985a0818f23540df4073a83201cc601409785ce237c04881590d261a9495c405f80be054446f808b80c20acc00a9448807b10e4018403b863e001a018c0e5007a3e1404b8007006227f40a24031818e00ec0458f4d1f1e3e3431d80a102ca178c7c494551ef623cc0184165818e00ec0458f4d007a3e147c78f8d0c7602842c0860311061ebc39e8145899a3e42050c0ad0641022e7a6809700363e444fe803b018e3e3c79382eb01160e54957801b1e4e00f47c288f3012e3e444fe8f8f0b1202847c4403b9e4e3e3c7a6858d1eda025c7c5803b01ca001c0d2828f02ca27f431d8f9100363e32063c0c7000e039601e84cf1f09031e001809702423e3c79381c50541025e01e8f8509a600f47c284d5012d0286906842f0399025e793803d1f0a3e3c7a6842b02ea3e2423280ec807b3e3c203803d1e4e025c2c58f4d11e6039405089fd092e07cc31a88051ef60c6c43f8003112a0e549578f88812f132c04b40a19e4e3d34023879e812f101c4798f4d000e3e1479380e50f3e3854023403d9f0a3c9c7b682950bca00f404b8f9100360a4c7c6409783be3db47c28f27098a025c2f28295042200f42c5840d120a1cfc0a2882d100220140fd8171242a21fc06381af04f610743c680cd0c2e1cb491287cb08b6192c13585ab0141077e7938f6d0bca0a547c2922f120a2004319921505f209ea072cf851e4e0a6c072863303be006c7c882f51eda07bc17cc2a304c90bd6056851b0005077e31d8f8c81cb3c9c4798f851e9a231c7b680ad00060bd437b81df1f163e4431a831901c90bd67c294b311010bce00d814e85e3098489b41d981da0762084c4c7021101969028064849b1c8c126423d87c6) (ReplayFast.packedGroup 6 0x3e00780f300a200540358077001e2e44007801500f2065403e829680f3003c02881bf032a03dc00083cd016e03dc00083db03f501ae04a800f80a201ac00780850089003e0358051001e00540098077878a18040158f6907d22f32035c00f037e009c5c9852d045e02dc108400f80a2010c00a807b00d601dc398800f02a6318c63a80bd0d1e052c39c8079000204a41df808d1dae39ac333817307aa31a203cc10b03bd003e398807b0b960e04007816f013a49dca5e8129114a00043ca810b0d0e0f6c09782af1096144473d81f6801f0e042e5873101ee01f46c98001001e3a3c1c28d0c80ef01e40b5804501ee01f400083db052d01ae1e2806b02d6011403e8381009d01ae39583c50c0202142e58381009e09a403e80770cde19a412b806b02dd02160df81530d0a124c6298c692636316a035c401118a185430886130c71019e009807d021901460218b07008603ac0bd8bed1752364c5fa404f85c6003a021c043040e013c0f69366809f010c02a8043052206fc15b804f0282007a027c4e3009d007e021829100a20adc15a8207003e0fc4049805100860a44000820726ce01540c084eb016e4abc41e81f8803f010c1488207005623bc1138577003e4d9a028c0430522081c04281e480870f641e7805107da081c144800107d202ec03380cf07da014401581bf00ce037c25885710ad20f641e7820705120fa409f80430d39019e1e781bf016e0f6402883ed040e0fa403381bb099e11bc0fc4067851200040a784c9018101460df8015054601441ec800107d20ec401588f7036201ac0488159062e0c54080836700ce133c3498189098101460df801b0cce0fa401582a3002a011c0b484d1005601ac0ac91ef0902014205dc1bf0386122416a81f8816f00aca5a40a98026125400840a5808a18040bf8495022d025e26684cf00b5022e19e901100010216265877c80db0c4c0b340398072438401d91c880570214015806d086e11aa036c09703b2022c0b486a5012213340ec808b012e05a4352806d0121025e05283e903b202140158097012a00542ce84371d95025e0ec80970202022c05482f7018e02dc1c187eb0fd21dec3d580bb002a47b205dc131020602ea063c1d9012e040405283e901520bdc0638831020600542ce801b086e1204048947d0981031e0ec808b010a00ac12f825d02d210640ac40bb906250548ba828d203102de042802b016e11aa036c06d010902de05283e9012e076421c848081670ae408c40a98002025c0ec80850056022c080831701520242052c1d90521012e0be804b0025025e042802b107902160158b1503f101b6015824480af0cec0e88000809f016c1f883ef00930e4c06380008057196c04b808b06da005424081bf00564dc4108402b8cb6021404b808b06da005424081bf014a13041fb84710a22012415c82bb05220fb41f580110026056407a91ef076201b42e092050326039c227845308a20b1402b85d303a6233c07f811f086615fc2cc818502d21674447802b0de22c5c31d863d15f22004027823d164502960cc8210812f025c2128084812f104c042c0850cb60a42042c0850cb6005426883e90289023600084a905fd021632d808d010a0a441f683eb0122022c0b486a5037e0aec15c80d1012e0f641ed82e50166025412f8fce812f022c1b68291000207d4088408d837e0aec2db82390866122c0fc40858cb6022c1b680910522040418b8001068202142db81bf04720fac1f683cd05760454223824d043a07a2042c0150cb605a4048810101160c5c1b691ef0b3a1204042842d012d022e09c8290810b47bc32d823b012209bc260407f856a06fa030c0130096018489f8af880c3012c135405b86220d14000404b802212545c98685170d00ce5fb849501c900a606a80c88027009c0648013021200a498e8136805305dc00880bd004e012c014808d0e5e0f149c24029802202f428a852d005208bc6eb845d035a11040ed4029877e0ee4000818703590046013820302660044991819c8023004407c8013005206f41e2812726e5004e10882fd004d0046013801100520bf410840118236048c3478013000200440ce8671026606f435b8513006622dc42e94970406072c1e0874a806704cc008819d0a261adc0098001023613841014011823606f400885cb028d00461ee94ab003614c400881dd0026000400583b30405004e01380130406099c0ce83d9040e04cc0a0852f0f22056c0c181dd271e00a2009c3d907be14cc6d48337038900060df80010066063c000801309220552019c001008a004c0aa93710836058c05d87f102c9004e0008160801f005401840018176018410981f305fa00cc20982290002375c0078515038608ca007c213082600046eb84410a5a1b4c030822b0d1e07cc17e803304521cc4007863b0026216442a889f108a1a9c99086670ab6093a009c213020e0b54119400f8d1e084c20981f308e6479400a82251f4e052c10080370a92102c42c8801100e20fc44f880d10d6139c096943900b61a9a000c06104561a3c10981f305fa00cc114822d00021adc042808b00fe183c30b801303664dc4244841b0882114c25284a3001e08cc11b8994801f0644297800f0516425203fc21303e60bf4000822d006608a403f852f1e12083c100822480ff08b435b82290466)) (q (ReplayFast.packedGroup 6 0x984018402d800e00b44cb8b2b00050086003814f00360112001c007002a000c18c83011e710066003831b0031001e01084cd007e009c0108437000e00fc00082ed0082007a003c03f000200841f48027086e00542158039057e001c18f9007021e471a01fc03f05ee008421b8015037e025c194832b07de0fc48f781b9003e00d402082310f561fe402582bb057201241c483c70792131c029404b837200548f78035009500f60df82a305ee10dc00a944502a225bc01e404b84620104025802f04ea1eac0d189d080a70d340d386dd010d00fe17b8021086e005419381bf054600fc056801f02a200f6027803b0079013e00a825f04ba3ddc44b8fa8807f0054190801e807700540a88261238a225c8a94021800a00cc0028020806b00ac01a4021837e00ec00a804f007e00041f783f1003e0104010805323f6207415d8aba80a7000418c82ed0166012a010c03f000200ec00f804106320c6c02783ef037e0a8c00a835100c244fc02f804b0046082c19885e504ea0e24010827880830054020404b802a012a01fc04f111206fc151801505ee0cac19481490f4a48541c2801f007e026431a8009802a01641308008809f00ec0298027009d018615a88e880bf017c12982f080bf005451b404b80960984545405d802a3e84129913880b7005452f403f802a1bcc0a487ab0ff221ac01f803b283244fc017802307920e2408e863501c2153ca128990809f0054000804f000e0c644a88a3e80a7007c007c00f05ee18d201dc03b065a009a01dc3e900760cbc32c8dd30496199c00a801f008e0fac1f6806906ba0d7c04d89d500b900ee1f4803b00b6014c002863480a7005421582bf0072094c003831f200e014c895405b800a4fc201dc03b003e1bcc00289df0f4a1ea490a887f00a100ee15f803b1705014e056805322ad01667958fa104f63dc2028c05104ba4a0c7fd91b1015a01348a64051802a00c47958fa104a201347b180ad1ee1003e00a800e809f0c340364045877a271a004d1e70012404a016c02d063214d2016c1d702cd007e027801f005a08640218220805b1254022401f803e00b40028c14805b01440ef805b02a609c402282210c020f140df8059263603ec016405b808a00144d2401f83be042c00f804f800a303a00fc2c3008a013c00f84950441013e04a804f004e016c368816680b70004028812904c5013e02883e9009e00142344051800a2c3a027c00102520dfc0138006809740e482282531e8500be0179418804f001400a80010242133c27a8027195232846d88ca4806710cc014c1bf26e2027a012c2ed1411003e3748a4c801b00a410a4009912e459a002c005001e010c0068009004a134426484b7099a08bc9d380330096013c0288000804b0024006800f000a010c4258025099e132c01980a9009e0234028c2df01a5013e1e2851923b6402c2388104806702a404682df0cba0e04964402580120db4006805a8013065c006800f000a010c00a80090cce006c26884c9096e4e9c1178205056200ac23880270f3a152442c80b5113e05f41a680010492041416f827504b100260068005109600242658025018611c412340258012132c25c814d004a11c4143827280130034004834309d60002004c005001a0a4400a83a1073e00cc00082df0e1623bc1f883ef039206fc03f890f140e1afc04d827d1432071c004403385220bdc0df807f056e23bc009c3f10269003600283e9079a00040068033072a004c0488101062e237a009c00500660e541e8800f0086133c26584b9274e004c15e4033801a00141e6800107a20fa400780430066133c26584b9274e004c16e4033801a00141e6800107d2053a009c4710f39003600283cd00020f441f48043002a134426484b7274e004c00d802b001a51140524013803600ac1ca848100c100160028013037e02dc02f4013801e010c00280130002005424a81972646004407181431b62055a012c47103f1004e0128005008600ac00a8013008a017c00081d50066199c02883e9008d00ce00780130e72010c00a83d500c60ec41f4804f00ce01f401980dc80c71bec37a86510996131c3d0817d0335017e08581f880a3004c268817d03d500ce1bf8733002a04a40e780070a2a133c9d5805e804b004c007802503fa02dc002803300c604ac06e81a5029603341dc817104da0142031c3e70e66018c0ba81b70296033474e80a3263e067a031c1fd077205c4136932301ae02e4066814b00a30784384815c80674c8c05f4025800a010c0554005801e010c1588205006600140098025016e01440d7810d01da049435c83bb0296118c05a817905fa0192028c3c5132a146442a88570fda1e3c02880bd13fe39ec05182fd033d01460db939b01b100960f5899510b2215442b883f0f1e00940b680dd036e063434782cd09cd009628c80bd1cf6087a002c00f092a003c02182b1006618042478205002a004402880b7004a03f407880cb036a1ae44e980050595009630083c5071a03ec05782fd004901460d4838d018900ce007820500860144019806b022602243478063091e0682031c20503c6020405b82fd03561e4c031406b801e010c102849500a3039406d8071017a0ee40b88075010603bc17e81fa8067010c01980b0800b1a3c30b83e7000a10c4420888709ce18fc20d85c310d9) (ReplayFast.packedGroup 5 0x5000600cc0004003800a00cc00180110012001a001c0070192007c00481ff0b960e040014009892a0322003cb2f0412303c03e801500620e0466040038006437a000c0150002002417b802707d201542758007001a007a004c00105ee009c1f4800b0012132400f8005042e11a2004c19700020bdc01383e9000a002c004800d80065064012808f0046096c18e90268017000417b802707d2001c26d801f005603242e581c0800f062c15c82bb0025000600784c9000200541f883ef07d2001c00784cb26b2079c0058043003e00bc02492310019003e00a800700860644000801f07de0fa4005913f283236d41e587fb1012000c0e28275027a1034037842d2855002e0038001070a48140218028800f0054000801f070a0fa4039800b0996001a005c0150002003c19b80050015003e00180050002005400f838507d2065c21f9205227e36d47b280232856003c2f88f568017007c1c283e9000611a400389ba8013000c1b780090015003e01b85790db61564191400b80063f3c7ac800f2155002620b800b001218ec132400b80063f3481c910900160a74879400f827643d2004c0031ea2428c87982db1f89001e00181c7019211a407485cb166607fc03e8f3503463c82001c01f000e0bdc001801c800f00240008003002e001c00d808b079a0f6c1ec80050032005400484370006001c00d808b12ea1bcc002803e8013007c000800900420ce401a800309b2003a010c0010006005c0038057037e0a8c01683cd07b60f640028019846a22ba004c003000e022c0df82a3005a007a001c01f07d2000c0df8017001210cc00293710481000e17b80270005002600083e9000e0a9c1f481bf0546002200bc007002a06fc15180170032015c04580270cce006c17b801f008e0acc01d40198042005400b81bf054625d400f803900320bdc002802d00360102016c015014200ea010c017003e00f400ec0390033000401380208007001c6e28003003609844cb401787de0fa40df82a3003e104c00c82f7070a002400d81cd002e530c3279205003a4dc42814017802a25d40168017052d00b63798007002a18d41188a3b00ba016c4b987ab0c96090a004c2f7002a25d44448035046218d43d2805f242a02640044019802a104c4ba801f07d206fc15180070002088c016801b0032278c0538ff50822094c400880509ba485443f82b3008a0c248b1804d23c10116003919103de4512016c01f08260fa4000821b004e00b2020c6f3007f08c43d287a9242a21fc31a8050807700540a8804f007600c201cc01504be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30344 : (runProg 6 (evenMask 217) (s30344,get4 s30344 0) p30344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h70 h82 h84 h86 h88 h96 h100 h104 h106 h108 h118
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z6978 u70 70),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),Z4466,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5194 u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2768,Z6123,Z2768,Z2768⟩⟩,⟨⟨(R Z163 u36 36),Z3816,Z7127,(R Z163 u36 36)⟩,⟨(R Z1070 u86 86),(R Z4766 u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2003,(R Z5332 u86 86),Z2003,Z2003⟩,⟨Z2998,Z6408,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4056 u76 76) u84 84),(R Z7287 u82 82),(R u1 Z414 1)⟩,⟨Z1293,(R Z4909 u76 76),Z1293,Z1293⟩,⟨Z2329,(R Z5586 u124 124),Z2329,Z2329⟩,⟨(R u63 Z3233 63),(R Z6668 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4243 u84 84),Z7568,(R u79 Z647 79)⟩,⟨Z1414,(R Z5035 u76 76),Z1414,Z1414⟩,⟨(R u49 Z2542 49),(R Z5886 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,Z6817,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3686,(R (R Z7034 u70 70) u118 118),(R u65 Z26 65)⟩,⟨Z878,(R Z4610 u38 38),Z878,Z878⟩,⟨(R Z1787 u36 36),(R Z5221 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2834 127),Z6168,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3861,(R Z7177 u82 82),(R u1 Z212 1)⟩,⟨(R Z1098 u24 24),(R (R Z4797 u86 86) u124 124),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2095,(R (R (R Z5384 u38 38) u86 86) u107 107),Z2095,Z2095⟩,⟨Z3080,Z6479,Z3080,Z3080⟩⟩,⟨⟨Z459,(R (R Z4116 u76 76) u124 124),Z7333,Z459⟩,⟨Z1311,(R (R (R Z4935 u76 76) u84 84) u124 124),Z1311,Z1311⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5695 u107 107),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3255 127),(R (R Z6714 u70 70) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z686,(R Z4284 u86 86),Z7633,Z686⟩,⟨Z1491,(R Z5060 u84 84),Z1491,Z1491⟩,⟨(R u49 Z2597 49),Z5972,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R Z6846 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,Z7057,(R u1 Z44 1)⟩,⟨Z941,(R Z4710 u112 112),Z941,Z941⟩,⟨Z1871,(R (R Z5249 u38 38) u84 84),Z1871,Z1871⟩,⟨(R u88 Z2892 88),(R Z6219 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z269 u38 38),Z3883,(R (R Z7200 u82 82) u118 118),(R Z269 u38 38)⟩,⟨Z1174,(R Z4840 u38 38),Z1174,Z1174⟩,⟨(R u106 Z2170 106),(R (R (R Z5413 u86 86) u112 112) u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3152 127),Z6540,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4144,Z7396,(R u106 Z504 106)⟩,⟨(R Z1338 u82 82),(R Z4963 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5807 u38 38) u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z6744,Z3320,Z3320⟩⟩,⟨⟨Z720,Z4320,(R Z7683 u118 118),Z720⟩,⟨Z1518,(R Z5093 u38 38),Z1518,Z1518⟩,⟨(R u113 Z2636 113),Z6027,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R (R Z6905 u70 70) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R Z7105 u118 118),(R u65 Z117 65)⟩,⟨Z986,(R (R Z4745 u76 76) u107 107),Z986,Z986⟩,⟨Z1922,(R Z5291 u84 84),Z1922,Z1922⟩,⟨(R u113 Z2956 113),Z6283,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3996,(R (R Z7236 u82 82) u118 118),(R u79 Z341 79)⟩,⟨Z1264,Z4882,Z1264,Z1264⟩,⟨(R Z2210 u44 44),(R Z5551 u38 38),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3197,Z6592,Z3197,Z3197⟩⟩,⟨⟨Z586,(R (R Z4190 u84 84) u86 86),(R Z7442 u118 118),Z586⟩,⟨Z1387,(R (R Z4989 u76 76) u124 124),Z1387,Z1387⟩,⟨(R u113 Z2526 113),Z5836,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3373,Z6768,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z741 15),Z4376,(R Z7732 u118 118),(R u15 Z741 15)⟩,⟨(R Z1551 u86 86),(R Z5164 u38 38),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2705 49),(R Z6080 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3575,(R Z6934 u70 70),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z6982 u70 70),(R u1 Z9 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4492 u107 107),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5200 u84 84) u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2777 u38 38),Z6128,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z167 u36 36),Z3827,(R Z7135 u118 118),(R Z167 u36 36)⟩,⟨Z1075,(R (R Z4775 u38 38) u84 84),Z1075,Z1075⟩,⟨(R Z2027 u104 104),(R Z5337 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3013 u124 124),Z6420,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4064 u76 76),(R Z7291 u82 82),(R u1 Z424 1)⟩,⟨Z1297,(R Z4918 u76 76),Z1297,Z1297⟩,⟨Z2343,(R Z5622 u38 38),Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z6693 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4252 u84 84),Z7577,(R u79 Z658 79)⟩,⟨Z1447,(R Z5048 u76 76),Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z5922,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,Z6821,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R Z7038 u82 82),(R u65 Z31 65)⟩,⟨Z885,(R Z4634 u112 112),Z885,Z885⟩,⟨(R u100 Z1798 100),(R Z5227 u84 84),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2846 127),(R Z6183 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R Z7185 u82 82),(R u65 Z233 65)⟩,⟨Z1148,Z4810,Z1148,Z1148⟩,⟨(R Z2107 u42 42),(R (R (R Z5388 u38 38) u86 86) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3093,Z6495,Z3093,Z3093⟩⟩,⟨⟨Z471,(R Z4120 u76 76),(R Z7341 u118 118),Z471⟩,⟨Z1317,(R (R (R Z4943 u38 38) u76 76) u86 86),Z1317,Z1317⟩,⟨Z2382,Z5706,Z2382,Z2382⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6720 u70 70),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z691,(R (R Z4298 u86 86) u112 112),Z7642,Z691⟩,⟨(R Z1495 u95 95),(R (R Z5069 u84 84) u112 112),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2608 49),Z5991,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3491,(R Z6881 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3737,Z7070,(R (R Z87 u70 70) u82 82)⟩,⟨(R Z965 u84 84),(R Z4720 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1893 u38 38),(R (R Z5256 u84 84) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z273 u38 38),(R Z3911 u86 86),(R Z7217 u82 82),(R Z273 u38 38)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4846,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5417 u86 86) u124 124),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3163 127),Z6559,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4160,Z7422,(R u15 Z518 15)⟩,⟨Z1356,(R (R Z4970 u38 38) u76 76),Z1356,Z1356⟩,⟨(R Z2477 u44 44),(R (R Z5811 u38 38) u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3326,(R Z6749 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z727 15),Z4338,(R Z7687 u118 118),(R u15 Z727 15)⟩,⟨(R Z1522 u32 32),(R Z5111 u112 112),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2662,(R (R Z6035 u70 70) u82 82),Z2662,Z2662⟩,⟨Z3534,(R (R Z6911 u70 70) u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,Z7110,(R u65 Z128 65)⟩,⟨(R Z995 u24 24),(R (R Z4749 u76 76) u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5303 u84 84) u112 112),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2966,Z6301,Z2966,Z2966⟩⟩,⟨⟨Z349,Z4020,(R Z7240 u82 82),Z349⟩,⟨Z1273,(R Z4896 u124 124),Z1273,Z1273⟩,⟨Z2215,(R (R Z5557 u38 38) u124 124),Z2215,Z2215⟩,⟨Z3203,Z6600,Z3203,Z3203⟩⟩,⟨⟨(R Z590 u44 44),(R Z4198 u84 84),(R Z7451 u118 118),(R Z590 u44 44)⟩,⟨(R Z1392 u95 95),(R Z4999 u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2530 113),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R Z6777 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z746 79),(R Z4413 u124 124),(R Z7768 u118 118),(R u79 Z746 79)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5170 u124 124),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2717 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3585,(R Z6938 u70 70),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R Z6991 u70 70),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4506 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5205 u84 84) u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2808 63),Z6136,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z194,Z3831,Z7151,Z194⟩,⟨Z1084,(R Z4781 u84 84),Z1084,Z1084⟩,⟨(R u40 Z2039 40),(R Z5344 u86 86),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z3025 63),(R Z6443 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4074 u76 76),Z7299,(R u65 Z437 65)⟩,⟨Z1301,(R (R Z4922 u76 76) u84 84),Z1301,Z1301⟩,⟨Z2348,(R (R Z5648 u112 112) u124 124),Z2348,Z2348⟩,⟨(R u63 Z3244 63),Z6700,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,(R Z4260 u86 86),(R Z7586 u118 118),Z671⟩,⟨Z1470,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1470,Z1470⟩,⟨(R u49 Z2550 49),(R Z5946 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,Z6828,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3699,(R Z7043 u82 82),(R u1 Z36 1)⟩,⟨Z889,Z4648,Z889,Z889⟩,⟨(R u100 Z1848 100),(R Z5234 u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2855,(R Z6192 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R Z244 u70 70),Z3875,(R Z7190 u82 82),(R Z244 u70 70)⟩,⟨(R Z1154 u24 24),Z4818,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2135 u107 107),(R (R Z5395 u86 86) u124 124),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R Z3097 u44 44),Z6519,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4128 u86 86),Z7350,(R Z483 u42 42)⟩,⟨Z1324,(R (R Z4949 u76 76) u86 86),Z1324,Z1324⟩,⟨(R u106 Z2393 106),(R (R Z5792 u38 38) u112 112),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3269 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z695,(R Z4304 u86 86),(R Z7650 u118 118),Z695⟩,⟨Z1500,(R Z5073 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2621 113),Z6007,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,(R Z6889 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,Z7078,(R u1 Z91 1)⟩,⟨Z972,(R Z4732 u124 124),Z972,Z972⟩,⟨Z1900,(R (R Z5280 u38 38) u84 84),Z1900,Z1900⟩,⟨(R u49 Z2930 49),Z6244,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3978,(R Z7226 u82 82),(R u15 Z315 15)⟩,⟨Z1241,(R Z4871 u38 38),Z1241,Z1241⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5477 u38 38) u112 112),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3175,(R Z6564 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),(R Z4176 u112 112),Z7430,(R u15 Z531 15)⟩,⟨Z1369,(R Z4976 u76 76),Z1369,Z1369⟩,⟨(R u49 Z2514 49),(R Z5815 u38 38),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R Z6754 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),(R Z4354 u112 112),Z7702,(R u15 Z732 15)⟩,⟨(R u96 Z1530 96),Z5135,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2671 u36 36),(R Z6052 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3540,(R (R Z6916 u70 70) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z7117,Z141⟩,⟨Z1027,Z4753,Z1027,Z1027⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z5307 u84 84) u112 112),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2978,Z6316,Z2978,Z2978⟩⟩,⟨⟨(R u40 Z366 40),Z4038,(R Z7247 u82 82),(R u40 Z366 40)⟩,⟨Z1285,(R Z4900 u112 112),Z1285,Z1285⟩,⟨Z2302,(R Z5564 u124 124),Z2302,Z2302⟩,⟨Z3222,Z6620,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4218 u38 38) u84 84),(R Z7466 u118 118),(R u15 Z621 15)⟩,⟨Z1397,(R (R (R Z5025 u38 38) u76 76) u112 112),Z1397,Z1397⟩,⟨(R u113 Z2534 113),(R (R Z5864 u112 112) u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,Z6783,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z751 79),Z4418,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5184,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2739 113),(R Z6103 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3593,(R Z6945 u70 70),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R (R Z7025 u70 70) u118 118),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4592 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5214 u84 84),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u63 Z2820 63),Z6160,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3848,Z7171,(R u1 Z201 1)⟩,⟨Z1094,(R (R Z4790 u38 38) u86 86),Z1094,Z1094⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5350 u86 86) u124 124),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u127 Z3057 127),Z6456,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4104 u76 76),Z7321,(R u65 Z449 65)⟩,⟨Z1305,(R (R (R Z4928 u38 38) u76 76) u84 84),Z1305,Z1305⟩,⟨Z2364,(R (R Z5678 u38 38) u124 124),Z2364,Z2364⟩,⟨(R u127 Z3250 127),Z6708,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z679,(R (R Z4277 u38 38) u86 86),Z7611,Z679⟩,⟨Z1480,(R (R Z5056 u76 76) u124 124),Z1480,Z1480⟩,⟨(R (R Z2593 u82 82) u118 118),Z5960,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3460,Z6836,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R Z7050 u82 82),(R u1 Z40 1)⟩,⟨Z924,(R Z4692 u107 107),Z924,Z924⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5243 u84 84) u112 112),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2870,(R Z6203 u82 82),Z2870,Z2870⟩⟩,⟨⟨Z258,Z3879,(R Z7194 u82 82),Z258⟩,⟨(R u88 Z1161 88),Z4823,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5409 u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3128 63),Z6532,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4136,(R Z7360 u118 118),(R u106 Z492 106)⟩,⟨Z1333,(R Z4953 u76 76),Z1333,Z1333⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5802 u38 38) u107 107),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6735,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z710,(R Z4312 u86 86),(R Z7658 u118 118),Z710⟩,⟨Z1508,(R Z5083 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2632 113),Z6019,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,(R Z6900 u70 70),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,Z7096,(R u1 Z103 1)⟩,⟨Z979,(R Z4737 u76 76),Z979,Z979⟩,⟨Z1913,(R (R Z5284 u38 38) u84 84),Z1913,Z1913⟩,⟨(R u113 Z2947 113),Z6260,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3986 u86 86),(R Z7230 u82 82),(R u79 Z331 79)⟩,⟨Z1257,(R Z4875 u38 38),Z1257,Z1257⟩,⟨(R u106 Z2182 106),(R (R Z5504 u112 112) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3188,Z6579,Z3188,Z3188⟩⟩,⟨⟨Z567,Z4185,Z7434,Z567⟩,⟨Z1376,(R (R Z4982 u38 38) u76 76),Z1376,Z1376⟩,⟨(R u49 Z2518 49),(R Z5830 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,(R (R Z6762 u82 82) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z736 15),(R Z4364 u124 124),Z7727,(R u15 Z736 15)⟩,⟨(R u96 Z1538 96),(R Z5160 u38 38),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u100 Z2685 100),(R Z6064 u70 70),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3560,(R Z6922 u70 70),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z152,Z3803,Z7122,Z152⟩,⟨Z1045,Z4760,Z1045,Z1045⟩,⟨(R u40 Z1984 40),(R Z5311 u84 84),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R Z2989 u42 42),(R Z6343 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u88 Z385 88),Z4048,(R Z7262 u82 82),(R u88 Z385 88)⟩,⟨Z1289,(R (R Z4904 u76 76) u84 84),Z1289,Z1289⟩,⟨Z2316,(R Z5579 u124 124),Z2316,Z2316⟩,⟨(R Z3227 u118 118),Z6660,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4236 u84 84),(R Z7484 u118 118),(R u15 Z634 15)⟩,⟨Z1404,(R (R Z5030 u76 76) u107 107),Z1404,Z1404⟩,⟨(R u113 Z2538 113),(R Z5870 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R Z6791 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z759 15),(R Z4448 u107 107),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5190 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2750 u118 118),Z6112,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3602,(R Z6971 u70 70),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z6979 u70 70),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R Z4478 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5195 u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2774 u38 38),Z6124,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z164 u36 36),Z3817,Z7129,(R Z164 u36 36)⟩,⟨(R Z1071 u86 86),Z4767,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2015,(R (R Z5334 u86 86) u107 107),Z2015,Z2015⟩,⟨(R u106 Z3008 106),Z6411,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4058 u76 76) u86 86),(R (R Z7288 u82 82) u118 118),(R u1 Z415 1)⟩,⟨Z1294,(R (R Z4912 u38 38) u76 76),Z1294,Z1294⟩,⟨Z2330,(R Z5596 u124 124),Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z6671,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4246 u84 84) u124 124),Z7574,(R u79 Z648 79)⟩,⟨(R Z1420 u32 32),(R (R (R Z5043 u76 76) u107 107) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u49 Z2543 49),Z5890,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,Z6818,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R Z7035 u70 70),(R u65 Z27 65)⟩,⟨Z879,(R (R Z4616 u38 38) u124 124),Z879,Z879⟩,⟨(R Z1788 u36 36),(R Z5222 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6172 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3862,(R Z7178 u82 82),(R u1 Z213 1)⟩,⟨Z1129,(R Z4798 u86 86),Z1129,Z1129⟩,⟨Z2096,(R (R Z5385 u38 38) u86 86),Z2096,Z2096⟩,⟨Z3082,(R Z6487 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z460,(R Z4117 u76 76),Z7335,Z460⟩,⟨Z1312,(R (R Z4936 u76 76) u84 84),Z1312,Z1312⟩,⟨(R u106 Z2379 106),Z5699,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3257 127),(R Z6715 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z688,(R (R Z4290 u86 86) u107 107),Z7639,Z688⟩,⟨Z1492,(R Z5061 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2598 49),Z5980,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,Z6847,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,Z7058,(R u1 Z45 1)⟩,⟨Z943,(R Z4712 u112 112),Z943,Z943⟩,⟨Z1885,(R Z5250 u84 84),Z1885,Z1885⟩,⟨(R u88 Z2903 88),(R Z6220 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z270 u38 38),Z3885,(R Z7201 u82 82),(R Z270 u38 38)⟩,⟨(R Z1181 u95 95),Z4841,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2171 106),(R (R Z5414 u86 86) u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3153 127),Z6548,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4153 u38 38),Z7411,(R u106 Z505 106)⟩,⟨(R Z1339 u82 82),(R (R Z4964 u76 76) u124 124),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5808 u38 38),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,Z6745,Z3321,Z3321⟩⟩,⟨⟨(R Z721 u70 70),Z4322,Z7684,(R Z721 u70 70)⟩,⟨Z1519,Z5099,Z1519,Z1519⟩,⟨Z2647,Z6028,Z2647,Z2647⟩,⟨Z3527,(R (R Z6906 u70 70) u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,Z7106,(R u65 Z118 65)⟩,⟨Z990,(R Z4746 u76 76),Z990,Z990⟩,⟨Z1923,(R (R (R Z5299 u84 84) u107 107) u112 112),Z1923,Z1923⟩,⟨(R u113 Z2958 113),Z6284,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4002,(R Z7237 u82 82),(R u79 Z343 79)⟩,⟨Z1265,(R (R Z4890 u107 107) u112 112),Z1265,Z1265⟩,⟨(R Z2211 u44 44),(R Z5554 u38 38),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3199,(R Z6595 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4191 u84 84) u86 86),Z7443,(R Z587 u44 44)⟩,⟨(R Z1388 u95 95),(R Z4990 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2527 113),(R Z5837 u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,Z6769,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z742 79),(R Z4388 u38 38),Z7756,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5166 u107 107),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6087 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3577,(R Z6935 u70 70),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3641,(R Z6988 u70 70),(R u1 Z10 1)⟩,⟨Z811,Z4496,Z811,Z811⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z5202 u84 84) u86 86) u107 107),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2778 u38 38),Z6131,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u100 Z174 100),Z3828,Z7136,(R u100 Z174 100)⟩,⟨Z1081,(R Z4776 u84 84),Z1081,Z1081⟩,⟨(R Z2028 u104 104),(R (R Z5338 u86 86) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),(R Z4066 u76 76),(R (R Z7292 u82 82) u118 118),(R u1 Z426 1)⟩,⟨Z1298,(R (R Z4919 u76 76) u124 124),Z1298,Z1298⟩,⟨Z2344,(R Z5630 u124 124),Z2344,Z2344⟩,⟨(R u63 Z3239 63),(R Z6695 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4254 u86 86),Z7578,(R u79 Z659 79)⟩,⟨Z1452,(R (R Z5049 u76 76) u124 124),Z1452,Z1452⟩,⟨(R u49 Z2547 49),Z5930,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3449,Z6825,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R Z7040 u82 82),(R u65 Z32 65)⟩,⟨Z886,(R Z4636 u112 112),Z886,Z886⟩,⟨(R Z1817 u107 107),(R (R Z5231 u84 84) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2847 127),(R Z6184 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R (R Z7186 u82 82) u118 118),(R u65 Z237 65)⟩,⟨(R Z1150 u24 24),Z4812,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2108 u42 42),(R (R Z5389 u38 38) u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3094 u44 44),Z6496,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z473,(R Z4122 u84 84),Z7342,Z473⟩,⟨Z1318,(R (R Z4944 u76 76) u86 86),Z1318,Z1318⟩,⟨Z2383,(R Z5707 u124 124),Z2383,Z2383⟩,⟨(R u63 Z3265 63),(R Z6721 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z692,(R (R Z4300 u86 86) u112 112),Z7644,Z692⟩,⟨(R Z1496 u95 95),(R Z5070 u84 84),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2609 49),Z5992,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3493,Z6882,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z7071,Z88⟩,⟨(R Z966 u84 84),(R Z4724 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5257 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6231 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,Z3915,(R Z7223 u82 82),Z300⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4848,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5429 u124 124),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3164 127),Z6560,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4168 u107 107),Z7423,(R u15 Z519 15)⟩,⟨Z1363,(R Z4971 u76 76),Z1363,Z1363⟩,⟨(R u49 Z2509 49),(R (R (R Z5812 u38 38) u112 112) u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R Z6751 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z729 15),(R Z4346 u107 107),Z7693,(R u15 Z729 15)⟩,⟨(R Z1526 u32 32),Z5112,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2665,(R (R Z6036 u70 70) u82 82),Z2665,Z2665⟩,⟨Z3536,(R (R Z6913 u70 70) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3787,Z7114,(R u65 Z129 65)⟩,⟨Z1023,(R Z4750 u76 76),Z1023,Z1023⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5304 u84 84),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2969,Z6304,Z2969,Z2969⟩⟩,⟨⟨Z353,(R Z4033 u112 112),(R Z7244 u82 82),Z353⟩,⟨Z1274,Z4897,Z1274,Z1274⟩,⟨Z2295,(R Z5558 u38 38),Z2295,Z2295⟩,⟨Z3209,Z6608,Z3209,Z3209⟩⟩,⟨⟨(R Z591 u44 44),(R Z4200 u84 84),Z7453,(R Z591 u44 44)⟩,⟨(R Z1393 u95 95),(R (R Z5000 u76 76) u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2531 113),(R (R Z5859 u107 107) u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,Z6778,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z747 79),(R Z4414 u124 124),(R Z7852 u118 118),(R u79 Z747 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5171,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2719 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3586,(R Z6942 u70 70),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z6998 u70 70),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4508 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R (R (R Z5206 u84 84) u86 86) u124 124),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u63 Z2811 63),Z6140,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3832,Z7159,(R u1 Z195 1)⟩,⟨Z1085,(R (R Z4782 u84 84) u124 124),Z1085,Z1085⟩,⟨(R u40 Z2040 40),(R (R Z5346 u86 86) u107 107),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3030 63),(R Z6444 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4076 u76 76),Z7303,(R u65 Z440 65)⟩,⟨Z1302,(R (R Z4923 u76 76) u84 84),Z1302,Z1302⟩,⟨Z2351,(R Z5650 u124 124),Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z6703 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z676,(R Z4262 u86 86),Z7587,Z676⟩,⟨Z1471,(R (R Z5053 u76 76) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2551 49),(R Z5955 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3455,Z6829,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,(R Z7045 u82 82),(R u1 Z37 1)⟩,⟨Z917,(R Z4676 u107 107),Z917,Z917⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5235 u84 84),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2859,(R Z6195 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z249,Z3876,(R Z7191 u82 82),Z249⟩,⟨(R u88 Z1156 88),(R Z4820 u107 107),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5403 u86 86) u107 107),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3124,Z6520,Z3124,Z3124⟩⟩,⟨⟨(R Z484 u42 42),Z4130,(R Z7351 u118 118),(R Z484 u42 42)⟩,⟨Z1326,(R (R (R Z4950 u76 76) u86 86) u124 124),Z1326,Z1326⟩,⟨Z2394,(R Z5793 u38 38),Z2394,Z2394⟩,⟨(R u63 Z3270 63),(R Z6730 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z703,(R (R Z4306 u86 86) u124 124),Z7651,Z703⟩,⟨Z1505,(R (R Z5079 u38 38) u86 86),Z1505,Z1505⟩,⟨(R u113 Z2622 113),Z6008,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,(R Z6890 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R Z7080 u118 118),(R u1 Z92 1)⟩,⟨Z973,(R Z4733 u76 76),Z973,Z973⟩,⟨Z1901,(R (R (R Z5281 u38 38) u84 84) u112 112),Z1901,Z1901⟩,⟨(R u49 Z2932 49),Z6248,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3980,(R Z7227 u82 82),(R u15 Z318 15)⟩,⟨Z1242,(R (R Z4872 u38 38) u112 112),Z1242,Z1242⟩,⟨(R u106 Z2179 106),(R Z5478 u38 38),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3177,Z6567,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),Z4178,Z7431,(R u79 Z550 79)⟩,⟨Z1370,(R (R Z4977 u76 76) u124 124),Z1370,Z1370⟩,⟨(R u49 Z2515 49),(R (R Z5816 u38 38) u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,(R Z6756 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z733 15),(R Z4356 u112 112),Z7708,(R u15 Z733 15)⟩,⟨Z1532,(R Z5136 u124 124),Z1532,Z1532⟩,⟨(R Z2672 u36 36),(R Z6056 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3542,(R Z6917 u70 70),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z146,Z3794,Z7118,Z146⟩,⟨Z1031,Z4754,Z1031,Z1031⟩,⟨Z1977,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1977,Z1977⟩,⟨Z2980,Z6328,Z2980,Z2980⟩⟩,⟨⟨(R u40 Z368 40),Z4040,(R Z7254 u82 82),(R u40 Z368 40)⟩,⟨Z1286,(R Z4901 u124 124),Z1286,Z1286⟩,⟨Z2303,(R (R Z5573 u107 107) u112 112),Z2303,Z2303⟩,⟨(R Z3224 u118 118),(R Z6623 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4230 u84 84) u107 107),Z7467,(R u15 Z622 15)⟩,⟨Z1398,(R (R Z5026 u38 38) u76 76),Z1398,Z1398⟩,⟨(R u113 Z2535 113),(R Z5865 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3401,Z6785,Z3401,Z3401⟩⟩,⟨⟨(R u79 Z753 79),Z4420,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5187 u112 112),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2743 113),(R Z6104 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3594,(R Z6959 u70 70),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z7031 u70 70),(R u65 Z23 65)⟩,⟨Z875,(R (R Z4600 u38 38) u107 107),Z875,Z875⟩,⟨Z1765,(R (R Z5218 u84 84) u112 112),Z1765,Z1765⟩,⟨(R u63 Z2821 63),(R Z6163 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R Z7172 u118 118),(R u1 Z206 1)⟩,⟨Z1095,(R Z4791 u86 86),Z1095,Z1095⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5354 u38 38) u86 86),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 Z3062 127),Z6460,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4108 u76 76) u112 112),Z7322,(R u65 Z450 65)⟩,⟨Z1306,(R (R Z4929 u76 76) u84 84),Z1306,Z1306⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5683 u112 112),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),(R Z6711 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z680,(R (R Z4278 u38 38) u86 86),Z7629,Z680⟩,⟨Z1481,(R (R Z5057 u84 84) u86 86),Z1481,Z1481⟩,⟨Z2594,(R Z5963 u82 82),Z2594,Z2594⟩,⟨Z3462,(R Z6837 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R (R Z7051 u82 82) u118 118),(R u1 Z41 1)⟩,⟨Z925,(R Z4696 u112 112),Z925,Z925⟩,⟨(R u100 Z1860 100),(R Z5244 u84 84),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u40 Z2871 40),(R Z6204 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z259,Z3880,(R Z7196 u82 82),Z259⟩,⟨(R u88 Z1162 88),(R Z4824 u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2167 106),(R (R Z5410 u86 86) u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3138 63),Z6535,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4138,Z7361,(R u106 Z495 106)⟩,⟨(R Z1335 u82 82),(R Z4954 u76 76),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5803 u38 38) u107 107) u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z6736,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z716,Z4314,Z7664,Z716⟩,⟨Z1509,(R (R Z5084 u86 86) u112 112),Z1509,Z1509⟩,⟨(R u113 Z2633 113),Z6020,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3512,(R (R Z6901 u70 70) u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,Z7097,(R u1 Z104 1)⟩,⟨Z980,(R Z4739 u76 76),Z980,Z980⟩,⟨Z1918,(R (R Z5288 u84 84) u112 112),Z1918,Z1918⟩,⟨(R u113 Z2952 113),Z6264,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3988 u86 86),(R Z7232 u82 82),(R u79 Z334 79)⟩,⟨Z1259,Z4878,Z1259,Z1259⟩,⟨(R u106 Z2187 106),(R Z5506 u124 124),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3194,Z6580,Z3194,Z3194⟩⟩,⟨⟨Z568,Z4186,Z7436,Z568⟩,⟨Z1377,(R Z4983 u76 76),Z1377,Z1377⟩,⟨(R u49 Z2520 49),(R (R Z5833 u112 112) u124 124),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3361,(R Z6763 u82 82),Z3361,Z3361⟩⟩,⟨⟨(R u15 Z737 15),Z4366,(R Z7728 u118 118),(R u15 Z737 15)⟩,⟨(R u96 Z1539 96),(R (R Z5161 u38 38) u112 112),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6068 u70 70),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3561,(R Z6929 u70 70),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z155,Z3810,Z7124,Z155⟩,⟨Z1046,(R Z4762 u107 107),Z1046,Z1046⟩,⟨Z1989,(R (R Z5312 u84 84) u124 124),Z1989,Z1989⟩,⟨(R Z2990 u42 42),(R Z6344 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4050 u76 76),(R (R Z7263 u82 82) u118 118),(R u88 Z396 88)⟩,⟨Z1290,(R (R Z4905 u76 76) u86 86),Z1290,Z1290⟩,⟨Z2318,(R Z5581 u112 112),Z2318,Z2318⟩,⟨(R Z3228 u118 118),Z6663,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z643,(R (R Z4240 u84 84) u112 112),(R Z7486 u118 118),Z643⟩,⟨Z1408,(R (R Z5032 u76 76) u112 112),Z1408,Z1408⟩,⟨(R u113 Z2539 113),(R (R Z5871 u112 112) u124 124),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,Z6806,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z760 15),Z4450,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5191,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,Z6119,Z2755,Z2755⟩,⟨Z3603,(R Z6972 u70 70),Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R (R Z6980 u70 70) u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R Z4480 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5196 u84 84) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2775,Z6125,Z2775,Z2775⟩⟩,⟨⟨(R Z165 u36 36),Z3823,Z7133,(R Z165 u36 36)⟩,⟨(R Z1072 u86 86),(R (R Z4768 u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2024 u104 104),(R Z5335 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3009,Z6412,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4060 u76 76) u86 86),(R Z7289 u82 82),(R u1 Z420 1)⟩,⟨Z1295,(R Z4916 u76 76),Z1295,Z1295⟩,⟨Z2341,(R (R Z5619 u38 38) u107 107),Z2341,Z2341⟩,⟨(R u63 Z3235 63),Z6672,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4248 u84 84) u124 124),Z7575,(R u79 Z656 79)⟩,⟨(R u96 Z1421 96),(R (R Z5044 u76 76) u107 107),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2544 49),Z5906,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3436,Z6819,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R (R Z7036 u70 70) u118 118),(R u65 Z28 65)⟩,⟨Z881,(R Z4617 u38 38),Z881,Z881⟩,⟨(R Z1789 u36 36),(R Z5223 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2840 127),(R Z6175 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z218,Z3863,(R Z7180 u82 82),Z218⟩,⟨Z1141,Z4799,Z1141,Z1141⟩,⟨(R Z2104 u42 42),(R (R (R Z5386 u38 38) u86 86) u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3086,(R Z6488 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z465,(R Z4118 u76 76),Z7339,Z465⟩,⟨Z1314,(R (R Z4938 u76 76) u86 86),Z1314,Z1314⟩,⟨(R u106 Z2380 106),(R (R Z5703 u112 112) u124 124),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3258 127),(R Z6716 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z689,(R (R Z4292 u86 86) u107 107),Z7640,Z689⟩,⟨Z1493,(R (R Z5064 u38 38) u84 84),Z1493,Z1493⟩,⟨(R u49 Z2606 49),Z5984,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3488,Z6878,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7065,(R u65 Z63 65)⟩,⟨Z961,(R (R Z4716 u112 112) u124 124),Z961,Z961⟩,⟨Z1886,(R (R Z5254 u84 84) u112 112),Z1886,Z1886⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6224 u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z271 u38 38),Z3886,(R Z7215 u82 82),(R Z271 u38 38)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4844,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2172 106),(R (R Z5415 u86 86) u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3154 127),Z6555,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4155 u38 38),Z7412,(R Z506 u76 76)⟩,⟨(R Z1340 u82 82),(R Z4966 u76 76),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u40 Z2468 40),(R (R Z5809 u38 38) u124 124),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3324,Z6747,Z3324,Z3324⟩⟩,⟨⟨(R Z722 u70 70),Z4324,(R Z7685 u118 118),(R Z722 u70 70)⟩,⟨Z1520,(R Z5100 u124 124),Z1520,Z1520⟩,⟨Z2654,(R Z6031 u70 70),Z2654,Z2654⟩,⟨Z3528,(R (R Z6907 u70 70) u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,Z7107,(R u65 Z126 65)⟩,⟨(R Z992 u24 24),(R (R Z4747 u76 76) u112 112),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1955,(R (R Z5300 u84 84) u107 107),Z1955,Z1955⟩,⟨Z2961,(R Z6288 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),Z4017,(R Z7238 u82 82),(R u79 Z344 79)⟩,⟨Z1267,(R Z4891 u107 107),Z1267,Z1267⟩,⟨(R Z2212 u44 44),(R (R Z5555 u38 38) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3200,(R Z6596 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R Z588 u44 44),(R Z4194 u84 84),Z7445,(R Z588 u44 44)⟩,⟨(R Z1389 u95 95),(R (R Z4993 u38 38) u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2528 113),(R (R Z5853 u107 107) u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z6775,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z743 79),Z4404,(R Z7764 u118 118),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5168 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),(R Z6088 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3578,(R Z6936 u70 70),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R Z6989 u70 70),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4498 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5203 u84 84) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2779 u38 38),Z6132,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u100 Z180 100),Z3829,Z7144,(R u100 Z180 100)⟩,⟨Z1082,(R Z4779 u84 84),Z1082,Z1082⟩,⟨Z2029,(R Z5339 u86 86),Z2029,Z2029⟩,⟨(R u63 Z3023 63),Z6436,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z429,(R Z4068 u76 76),Z7295,Z429⟩,⟨Z1299,(R Z4920 u76 76),Z1299,Z1299⟩,⟨Z2345,(R (R Z5639 u107 107) u112 112),Z2345,Z2345⟩,⟨(R u63 Z3241 63),(R Z6696 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4256 u86 86),Z7584,(R u79 Z660 79)⟩,⟨Z1456,(R Z5050 u76 76),Z1456,Z1456⟩,⟨(R u49 Z2548 49),Z5938,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,Z6826,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R Z7041 u82 82),(R u65 Z34 65)⟩,⟨Z887,Z4638,Z887,Z887⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5232 u84 84),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2849 127),(R Z6188 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3873,(R Z7187 u82 82),(R u65 Z238 65)⟩,⟨(R Z1151 u24 24),Z4814,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2115 106),(R (R Z5393 u86 86) u112 112),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3095 u44 44),Z6500,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4124 u84 84),Z7343,(R Z481 u42 42)⟩,⟨Z1320,(R (R (R Z4946 u76 76) u86 86) u107 107),Z1320,Z1320⟩,⟨(R u106 Z2391 106),(R (R Z5790 u38 38) u107 107),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3266 63),(R Z6727 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z693,(R Z4301 u86 86),Z7646,Z693⟩,⟨(R Z1497 u95 95),(R (R Z5071 u84 84) u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2610 49),Z5996,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,(R (R Z6884 u70 70) u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3741,Z7072,(R u1 Z89 1)⟩,⟨(R Z967 u84 84),Z4726,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1896 u38 38),(R (R Z5277 u38 38) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2926 49),(R Z6232 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3938 u38 38),(R Z7224 u82 82),(R u15 Z308 15)⟩,⟨Z1235,(R Z4868 u38 38),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5441 u124 124),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3165 127),(R Z6561 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4172,Z7424,(R u15 Z524 15)⟩,⟨Z1364,(R Z4974 u76 76),Z1364,Z1364⟩,⟨(R u49 Z2510 49),(R (R Z5813 u38 38) u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R Z6752 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z730 15),Z4350,Z7694,(R u15 Z730 15)⟩,⟨(R u96 Z1527 96),(R Z5113 u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2668 u36 36),(R Z6040 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3538,(R (R Z6914 u70 70) u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3791,Z7115,(R u65 Z130 65)⟩,⟨Z1025,(R Z4751 u84 84),Z1025,Z1025⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z5305 u84 84) u124 124),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2972,Z6311,Z2972,Z2972⟩⟩,⟨⟨Z354,(R Z4034 u112 112),(R Z7245 u82 82),Z354⟩,⟨Z1282,(R Z4898 u112 112),Z1282,Z1282⟩,⟨Z2300,(R Z5562 u112 112),Z2300,Z2300⟩,⟨Z3210,Z6616,Z3210,Z3210⟩⟩,⟨⟨Z618,(R Z4202 u84 84),(R Z7459 u118 118),Z618⟩,⟨Z1394,(R (R Z5021 u38 38) u76 76),Z1394,Z1394⟩,⟨(R u113 Z2532 113),(R (R Z5860 u107 107) u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,Z6781,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z748 79),(R Z4415 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z5179 u107 107) u112 112),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2724,(R Z6099 u70 70),Z2724,Z2724⟩,⟨Z3589,(R Z6943 u70 70),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R (R Z6999 u70 70) u118 118),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4510,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1751 100),(R (R Z5207 u84 84) u86 86),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u63 Z2814 63),Z6148,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3843,(R Z7168 u118 118),(R u1 Z199 1)⟩,⟨Z1086,(R Z4783 u84 84),Z1086,Z1086⟩,⟨(R u40 Z2050 40),(R (R Z5348 u86 86) u112 112),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3036 63),Z6448,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4086 u38 38) u76 76),Z7304,(R u65 Z446 65)⟩,⟨Z1303,(R (R Z4924 u76 76) u84 84),Z1303,Z1303⟩,⟨Z2352,(R Z5652 u124 124),Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R Z6704 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z677,(R Z4266 u86 86),Z7596,Z677⟩,⟨Z1478,(R (R Z5054 u76 76) u124 124),Z1478,Z1478⟩,⟨(R u113 Z2569 113),(R Z5956 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3456,Z6831,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R Z7047 u82 82),(R u1 Z38 1)⟩,⟨Z922,(R (R Z4678 u107 107) u112 112),Z922,Z922⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5239 u84 84),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2860,(R Z6196 u82 82),Z2860,Z2860⟩⟩,⟨⟨Z250,Z3877,(R Z7192 u82 82),Z250⟩,⟨(R u88 Z1158 88),Z4821,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5405 u86 86) u107 107),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3125 63),Z6524,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4132,Z7352,(R Z485 u42 42)⟩,⟨Z1327,(R (R Z4951 u76 76) u86 86),Z1327,Z1327⟩,⟨(R Z2398 u112 112),(R (R Z5794 u38 38) u124 124),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3272 63),(R Z6731 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z704,(R (R Z4308 u86 86) u124 124),Z7652,Z704⟩,⟨Z1506,(R Z5080 u86 86),Z1506,Z1506⟩,⟨(R u113 Z2623 113),Z6015,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,(R Z6891 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,Z7081,(R u1 Z100 1)⟩,⟨Z974,(R (R Z4734 u76 76) u84 84),Z974,Z974⟩,⟨Z1905,(R (R Z5282 u38 38) u84 84),Z1905,Z1905⟩,⟨(R u113 Z2940 113),Z6252,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3982 u84 84),(R Z7228 u82 82),(R u15 Z320 15)⟩,⟨Z1247,(R Z4873 u38 38),Z1247,Z1247⟩,⟨(R u106 Z2180 106),(R (R Z5479 u38 38) u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3182,Z6568,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z555 79),Z4180,(R Z7432 u118 118),(R u79 Z555 79)⟩,⟨Z1371,(R Z4978 u76 76),Z1371,Z1371⟩,⟨(R u49 Z2516 49),(R (R Z5824 u107 107) u112 112),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3355,(R Z6760 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z734 15),Z4358,Z7709,(R u15 Z734 15)⟩,⟨Z1533,(R Z5157 u38 38),Z1533,Z1533⟩,⟨(R Z2673 u36 36),(R Z6060 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3543,(R Z6920 u70 70),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z147,Z3799,Z7119,Z147⟩,⟨Z1032,Z4756,Z1032,Z1032⟩,⟨(R u40 Z1978 40),(R (R Z5309 u84 84) u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2986 u42 42),Z6336,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4044 u124 124),(R (R Z7255 u82 82) u118 118),(R u40 Z371 40)⟩,⟨Z1287,Z4902,Z1287,Z1287⟩,⟨Z2304,(R Z5574 u107 107),Z2304,Z2304⟩,⟨(R Z3225 u118 118),(R Z6624 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4231 u84 84) u107 107),(R Z7477 u118 118),(R u15 Z630 15)⟩,⟨Z1402,(R (R (R Z5027 u38 38) u76 76) u124 124),Z1402,Z1402⟩,⟨(R u113 Z2536 113),Z5867,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3408,Z6789,Z3408,Z3408⟩⟩,⟨⟨(R u79 Z755 79),Z4422,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1659,(R (R Z5188 u112 112) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2744 113),Z6107,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,(R Z6960 u70 70),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,(R (R Z7032 u70 70) u118 118),(R u65 Z24 65)⟩,⟨Z876,(R Z4604 u38 38),Z876,Z876⟩,⟨Z1783,(R Z5219 u84 84),Z1783,Z1783⟩,⟨(R u63 Z2824 63),(R Z6164 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3858,(R Z7173 u82 82),(R u1 Z207 1)⟩,⟨Z1096,(R (R Z4795 u86 86) u112 112),Z1096,Z1096⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z5360 u86 86),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6464,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4112 u76 76),Z7331,(R u65 Z452 65)⟩,⟨Z1307,(R (R (R Z4933 u76 76) u84 84) u112 112),Z1307,Z1307⟩,⟨(R (R Z2370 u38 38) u42 42),Z5684,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3253 127),(R Z6712 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z682,(R (R Z4279 u38 38) u86 86),Z7631,Z682⟩,⟨Z1482,(R Z5058 u84 84),Z1482,Z1482⟩,⟨(R u49 Z2595 49),(R Z5964 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,Z6838,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R Z7052 u82 82),(R u1 Z42 1)⟩,⟨Z926,(R Z4704 u124 124),Z926,Z926⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5245 u84 84) u124 124),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u40 Z2876 40),(R Z6211 u82 82),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z261,Z3881,(R Z7198 u82 82),Z261⟩,⟨Z1167,Z4825,Z1167,Z1167⟩,⟨(R u106 Z2168 106),(R Z5411 u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3140 63),Z6536,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z502,Z4140,Z7392,Z502⟩,⟨(R Z1336 u82 82),(R (R Z4957 u38 38) u76 76),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5804 u38 38) u107 107),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,Z6737,Z3317,Z3317⟩⟩,⟨⟨(R Z718 u70 70),Z4316,(R Z7665 u118 118),(R Z718 u70 70)⟩,⟨Z1510,(R Z5085 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2634 113),(R Z6023 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R (R Z6902 u70 70) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z7103,(R u65 Z115 65)⟩,⟨Z984,(R (R Z4742 u38 38) u76 76),Z984,Z984⟩,⟨Z1919,(R Z5289 u84 84),Z1919,Z1919⟩,⟨(R u113 Z2953 113),Z6272,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3990,(R Z7234 u82 82),(R u79 Z335 79)⟩,⟨Z1260,Z4880,Z1260,Z1260⟩,⟨Z2203,(R Z5519 u124 124),Z2203,Z2203⟩,⟨Z3195,Z6587,Z3195,Z3195⟩⟩,⟨⟨Z576,Z4188,Z7440,Z576⟩,⟨Z1381,(R (R Z4987 u76 76) u112 112),Z1381,Z1381⟩,⟨(R u49 Z2524 49),(R Z5834 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3365,Z6764,Z3365,Z3365⟩⟩,⟨⟨(R u15 Z738 15),Z4368,Z7729,(R u15 Z738 15)⟩,⟨(R u96 Z1542 96),(R Z5162 u38 38),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2700,(R Z6072 u70 70),Z2700,Z2700⟩,⟨Z3564,(R (R Z6930 u70 70) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z158,Z3811,Z7125,Z158⟩,⟨Z1048,(R Z4764 u112 112),Z1048,Z1048⟩,⟨Z1990,(R (R Z5318 u38 38) u86 86),Z1990,Z1990⟩,⟨(R Z2991 u42 42),Z6348,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4052 u76 76),(R Z7269 u82 82),(R (R Z401 u70 70) u104 104)⟩,⟨Z1291,(R Z4906 u76 76),Z1291,Z1291⟩,⟨Z2319,(R (R Z5582 u112 112) u124 124),Z2319,Z2319⟩,⟨(R Z3229 u118 118),Z6664,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4241 u84 84),(R Z7488 u118 118),(R u79 Z645 79)⟩,⟨Z1409,(R Z5033 u76 76),Z1409,Z1409⟩,⟨(R u113 Z2540 113),(R Z5872 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,Z6807,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z762 15),Z4452,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5192 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2757,Z6120,Z2757,Z2757⟩,⟨Z3613,(R Z6973 u70 70),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R Z6981 u70 70),(R u1 Z8 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4484,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1712,(R (R (R Z5199 u38 38) u84 84) u86 86),Z1712,Z1712⟩,⟨(R Z2776 u38 38),Z6127,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z166 u36 36),Z3826,Z7134,(R Z166 u36 36)⟩,⟨(R Z1074 u86 86),(R Z4770 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2025 u104 104),(R (R Z5336 u86 86) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3010 106),Z6416,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4062 u76 76),(R (R Z7290 u82 82) u118 118),(R u1 Z421 1)⟩,⟨Z1296,(R (R Z4917 u76 76) u112 112),Z1296,Z1296⟩,⟨Z2342,(R (R Z5621 u38 38) u112 112),Z2342,Z2342⟩,⟨(R u63 Z3237 63),Z6692,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4250 u84 84),(R Z7576 u118 118),(R u79 Z657 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5047 u76 76) u112 112),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2545 49),Z5918,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,Z6820,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R Z7037 u82 82),(R u65 Z30 65)⟩,⟨Z882,(R Z4620 u38 38),Z882,Z882⟩,⟨(R u100 Z1797 100),(R (R Z5226 u38 38) u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2841 127),(R Z6176 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,(R Z7184 u82 82),(R u65 Z232 65)⟩,⟨Z1145,(R Z4804 u38 38),Z1145,Z1145⟩,⟨(R Z2105 u42 42),(R (R Z5387 u38 38) u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3092 u44 44),Z6492,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z470,(R Z4119 u76 76),Z7340,Z470⟩,⟨Z1315,(R (R Z4939 u76 76) u86 86),Z1315,Z1315⟩,⟨(R u106 Z2381 106),(R Z5705 u124 124),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3260 127),(R Z6719 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z690,(R Z4296 u86 86),(R Z7641 u118 118),Z690⟩,⟨(R Z1494 u95 95),(R Z5065 u84 84),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2607 49),Z5988,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3489,(R Z6879 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,Z7067,(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R Z4718 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1892 u38 38),(R Z5255 u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2912,(R (R Z6227 u82 82) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R Z272 u38 38),Z3894,(R Z7216 u82 82),(R Z272 u38 38)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4845 u112 112),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5416 u86 86),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3162 127),Z6556,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,(R Z4156 u38 38),Z7415,Z512⟩,⟨Z1341,(R Z4967 u76 76),Z1341,Z1341⟩,⟨(R u40 Z2469 40),(R Z5810 u38 38),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3325,(R Z6748 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R Z723 u70 70),(R Z4336 u38 38),Z7686,(R Z723 u70 70)⟩,⟨(R Z1521 u32 32),(R Z5106 u38 38),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2656,(R Z6032 u70 70),Z2656,Z2656⟩,⟨Z3531,(R (R Z6908 u70 70) u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,Z7108,(R u65 Z127 65)⟩,⟨(R Z993 u24 24),(R Z4748 u76 76),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5302 u84 84) u107 107),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2965,Z6292,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),Z4018,(R Z7239 u82 82),(R u79 Z346 79)⟩,⟨Z1268,(R Z4893 u107 107),Z1268,Z1268⟩,⟨(R Z2214 u44 44),(R Z5556 u38 38),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3201,Z6599,Z3201,Z3201⟩⟩,⟨⟨(R Z589 u44 44),(R Z4196 u84 84),Z7450,(R Z589 u44 44)⟩,⟨(R Z1390 u95 95),(R (R Z4998 u76 76) u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2529 113),(R Z5854 u107 107),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z6776,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z744 79),Z4412,(R Z7766 u118 118),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5169,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2712 49),(R Z6092 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3579,(R Z6937 u70 70),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R (R Z6990 u70 70) u118 118),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4502,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5204 u84 84) u86 86) u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2806,Z6135,Z2806,Z2806⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3830,Z7148,(R (R Z188 u76 76) u84 84)⟩,⟨Z1083,(R (R Z4780 u84 84) u112 112),Z1083,Z1083⟩,⟨(R u40 Z2038 40),(R (R Z5343 u38 38) u86 86),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3024 63),Z6440,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4072 u76 76),Z7296,(R u65 Z434 65)⟩,⟨Z1300,(R (R (R Z4921 u76 76) u84 84) u86 86),Z1300,Z1300⟩,⟨Z2347,(R Z5640 u107 107),Z2347,Z2347⟩,⟨(R u63 Z3242 63),Z6699,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z669,(R Z4258 u86 86),Z7585,Z669⟩,⟨Z1468,(R (R Z5051 u76 76) u112 112),Z1468,Z1468⟩,⟨(R u49 Z2549 49),Z5942,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R Z6827 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3697,(R Z7042 u82 82),Z35⟩,⟨Z888,Z4640,Z888,Z888⟩,⟨(R u100 Z1847 100),(R (R Z5233 u84 84) u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2852 127),(R Z6191 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R Z7189 u82 82),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R Z4817 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2116 106),(R Z5394 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3096 u44 44),Z6512,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4126 u86 86),Z7349,(R Z482 u42 42)⟩,⟨Z1321,(R (R (R Z4948 u76 76) u86 86) u112 112),Z1321,Z1321⟩,⟨(R u106 Z2392 106),(R Z5791 u38 38),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3267 63),(R Z6728 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z694,(R Z4302 u86 86),Z7649,Z694⟩,⟨(R Z1499 u95 95),(R Z5072 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2619,Z6000,Z2619,Z2619⟩,⟨Z3496,(R Z6886 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3745,Z7074,(R u1 Z90 1)⟩,⟨Z969,Z4728,Z969,Z969⟩,⟨Z1899,(R (R (R Z5279 u38 38) u84 84) u107 107),Z1899,Z1899⟩,⟨(R u49 Z2929 49),Z6236,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3970,(R (R Z7225 u82 82) u118 118),(R u15 Z309 15)⟩,⟨Z1236,(R (R Z4870 u38 38) u107 107),Z1236,Z1236⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5473 u38 38),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3166 127),(R Z6563 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4174 u112 112),Z7426,(R u15 Z525 15)⟩,⟨Z1366,(R (R Z4975 u76 76) u112 112),Z1366,Z1366⟩,⟨(R u49 Z2511 49),(R (R Z5814 u38 38) u124 124),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R Z6753 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),Z4352,Z7696,(R u15 Z731 15)⟩,⟨(R u96 Z1529 96),(R Z5125 u124 124),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R Z2670 u36 36),(R Z6044 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3539,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z139,Z3792,(R Z7116 u118 118),Z139⟩,⟨Z1026,(R Z4752 u86 86),Z1026,Z1026⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5306 u84 84),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2976,Z6312,Z2976,Z2976⟩⟩,⟨⟨Z364,(R Z4036 u112 112),(R (R Z7246 u82 82) u118 118),Z364⟩,⟨Z1283,(R (R Z4899 u112 112) u124 124),Z1283,Z1283⟩,⟨Z2301,Z5563,Z2301,Z2301⟩,⟨Z3216,Z6619,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z619 15),(R Z4206 u84 84),Z7465,(R u15 Z619 15)⟩,⟨Z1396,(R (R Z5024 u38 38) u76 76),Z1396,Z1396⟩,⟨(R u113 Z2533 113),(R Z5863 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z6782,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z750 79),(R Z4416 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5180 u107 107),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2738 113),(R Z6100 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,(R (R Z6944 u70 70) u118 118),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R (R Z7007 u70 70) u118 118),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4512,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5208 u84 84),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u63 Z2815 63),Z6156,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,Z7169,(R u1 Z200 1)⟩,⟨Z1093,(R Z4785 u86 86),Z1093,Z1093⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5349 u86 86),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u63 Z3037 63),Z6452,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4088 u38 38) u76 76),(R Z7305 u118 118),(R u65 Z447 65)⟩,⟨Z1304,(R (R Z4925 u76 76) u84 84),Z1304,Z1304⟩,⟨Z2358,(R Z5677 u38 38),Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z6707,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z678,(R Z4268 u86 86),Z7604,Z678⟩,⟨Z1479,(R Z5055 u76 76),Z1479,Z1479⟩,⟨(R u113 Z2570 113),Z5959,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3458,Z6835,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,(R Z7049 u82 82),(R u1 Z39 1)⟩,⟨Z923,(R (R Z4680 u107 107) u112 112),Z923,Z923⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5241 u84 84) u107 107),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u40 Z2865 40),(R Z6200 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z255,Z3878,(R Z7193 u82 82),Z255⟩,⟨(R u88 Z1159 88),(R Z4822 u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5408 u86 86) u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3127 63),(R Z6527 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z491,Z4134,Z7359,Z491⟩,⟨Z1330,(R Z4952 u76 76),Z1330,Z1330⟩,⟨Z2401,(R Z5795 u38 38),Z2401,Z2401⟩,⟨(R u127 Z3292 127),Z6732,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z709,(R Z4310 u86 86),Z7657,Z709⟩,⟨Z1507,(R (R Z5082 u86 86) u107 107),Z1507,Z1507⟩,⟨(R u113 Z2624 113),Z6016,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3508,(R (R Z6899 u70 70) u118 118),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,Z7095,(R u1 Z101 1)⟩,⟨Z978,(R (R Z4735 u76 76) u86 86),Z978,Z978⟩,⟨Z1906,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1906,Z1906⟩,⟨(R u113 Z2943 113),Z6256,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3984 u84 84),(R Z7229 u82 82),(R u79 Z328 79)⟩,⟨Z1248,(R (R Z4874 u38 38) u124 124),Z1248,Z1248⟩,⟨(R u106 Z2181 106),(R Z5486 u124 124),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3184,Z6572,Z3184,Z3184⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4184 u124 124),Z7433,(R (R Z562 u76 76) u107 107)⟩,⟨Z1375,(R Z4979 u76 76),Z1375,Z1375⟩,⟨(R u49 Z2517 49),(R Z5828 u112 112),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3357,(R Z6761 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),(R Z4362 u124 124),Z7719,(R u15 Z735 15)⟩,⟨Z1536,(R (R Z5159 u38 38) u107 107),Z1536,Z1536⟩,⟨(R u100 Z2679 100),(R Z6063 u70 70),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3553,(R Z6921 u70 70),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z149,Z3800,Z7120,Z149⟩,⟨Z1038,(R Z4759 u38 38),Z1038,Z1038⟩,⟨(R u40 Z1983 40),(R (R Z5310 u84 84) u124 124),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z2988 u42 42),Z6340,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z374 u24 24),Z4046,(R Z7256 u82 82),(R Z374 u24 24)⟩,⟨Z1288,(R Z4903 u124 124),Z1288,Z1288⟩,⟨Z2313,(R (R Z5575 u107 107) u124 124),Z2313,Z2313⟩,⟨Z3226,Z6628,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z633 15),(R Z4234 u84 84),Z7483,(R u15 Z633 15)⟩,⟨Z1403,(R (R Z5028 u38 38) u76 76),Z1403,Z1403⟩,⟨(R u113 Z2537 113),(R (R Z5869 u112 112) u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,Z6790,Z3412,Z3412⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4440,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5189 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),Z6108,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3596,(R Z6970 u70 70),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R Z7033 u70 70),(R u65 Z25 65)⟩,⟨Z877,(R (R Z4608 u38 38) u112 112),Z877,Z877⟩,⟨(R Z1786 u36 36),(R (R Z5220 u84 84) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2826 63),Z6167,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3860,(R Z7176 u82 82),(R u1 Z211 1)⟩,⟨(R Z1097 u24 24),(R Z4796 u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2083,(R (R Z5382 u38 38) u86 86),Z2083,Z2083⟩,⟨Z3073,Z6472,Z3073,Z3073⟩⟩,⟨⟨Z455,(R (R Z4114 u76 76) u124 124),Z7332,Z455⟩,⟨Z1308,(R (R Z4934 u76 76) u84 84),Z1308,Z1308⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5685 u124 124),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3254 127),(R Z6713 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z684,(R (R Z4280 u38 38) u86 86),(R Z7632 u118 118),Z684⟩,⟨Z1490,(R Z5059 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2596 49),Z5968,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3464,Z6845,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,Z7056,(R u1 Z43 1)⟩,⟨Z940,Z4708,Z940,Z940⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5246 u84 84),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2881 u24 24),(R Z6212 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z268,Z3882,(R Z7199 u82 82),Z268⟩,⟨Z1171,(R Z4829 u38 38),Z1171,Z1171⟩,⟨(R u106 Z2169 106),(R (R Z5412 u86 86) u112 112),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3151 127),Z6537,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4142,(R Z7395 u118 118),(R u106 Z503 106)⟩,⟨Z1337,(R (R Z4962 u76 76) u112 112),Z1337,Z1337⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5806 u38 38) u107 107),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z6738,Z3318,Z3318⟩⟩,⟨⟨(R Z719 u70 70),Z4318,Z7682,(R Z719 u70 70)⟩,⟨Z1517,(R (R Z5086 u86 86) u124 124),Z1517,Z1517⟩,⟨(R u113 Z2635 113),(R Z6024 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,(R (R Z6904 u70 70) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7104,(R u65 Z116 65)⟩,⟨Z985,(R Z4743 u76 76),Z985,Z985⟩,⟨Z1920,(R (R Z5290 u84 84) u124 124),Z1920,Z1920⟩,⟨(R u113 Z2955 113),Z6280,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3992,(R Z7235 u82 82),(R u79 Z340 79)⟩,⟨Z1262,(R Z4881 u124 124),Z1262,Z1262⟩,⟨Z2204,(R Z5530 u124 124),Z2204,Z2204⟩,⟨Z3196,Z6588,Z3196,Z3196⟩⟩,⟨⟨Z579,(R (R Z4189 u84 84) u86 86),Z7441,Z579⟩,⟨Z1382,(R Z4988 u76 76),Z1382,Z1382⟩,⟨(R u113 Z2525 113),(R Z5835 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z6767,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z739 15),Z4374,(R Z7730 u118 118),(R u15 Z739 15)⟩,⟨Z1545,(R (R Z5163 u38 38) u124 124),Z1545,Z1545⟩,⟨(R u49 Z2701 49),(R Z6079 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3572,(R Z6931 u70 70),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z162,Z3813,(R Z7126 u118 118),Z162⟩,⟨Z1065,Z4765,Z1065,Z1065⟩,⟨Z1993,(R (R Z5331 u38 38) u86 86),Z1993,Z1993⟩,⟨(R u106 Z2997 106),Z6404,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z406,(R (R Z4054 u76 76) u84 84),(R (R Z7281 u82 82) u118 118),Z406⟩,⟨Z1292,(R Z4907 u76 76),Z1292,Z1292⟩,⟨Z2326,(R Z5584 u124 124),Z2326,Z2326⟩,⟨(R u63 Z3232 63),(R Z6667 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4242 u84 84),Z7567,(R u79 Z646 79)⟩,⟨Z1410,(R (R Z5034 u76 76) u124 124),Z1410,Z1410⟩,⟨Z2541,Z5882,Z2541,Z2541⟩,⟨Z3432,Z6808,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),Z4458,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5193 u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2762,Z6121,Z2762,Z2762⟩,⟨Z3620,(R Z6974 u70 70),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30344 ok30344)
