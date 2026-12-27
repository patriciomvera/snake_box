import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s32948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 846758097833033748) (lf 57349)) (node (lf 1008911880453062800) (lf 1080959575597105176) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630151012359) (lf 131949717749812) (lf 56630151012359) (lf 56630151012359)) (node (lf 7181262891) (lf 122607492284464) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885804043) (lf 3482023) (lf 7453331375972059414570) (lf 2885804043)) (node (lf 1351139265865973772) (lf 756690507627036700) (lf 1351139265865973772) (lf 1351139265865973772)) (node (lf 50033618231379) (lf 9150566958536455831630) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 1062952873400721468) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 819734300642705424) (lf 8707755016679445807160) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 7084387486198430908456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 1004413776705437704) (lf 135804116164759) (lf 135804116164759)) (node (lf 8255135803) (lf 1099008064269221996) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 9150422809263519252496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 7822347324439237607470) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 882786897200971796) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 6936723446222775697420) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 8707709960891962720276) (lf 4630585349)) (node (lf 100616656707719) (lf 1116992771199516696) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 7822284280641524072506) (lf 1663051) (lf 1663051)) (node (lf 925805) (lf 120952655151152) (lf 925805) (lf 925805))) (node (node (lf 1946296333) (lf 3473789) (lf 882806686598234160) (lf 1946296333)) (node (lf 8781505959233624260750) (lf 8855274910680699322396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8043744303020015894674) (lf 1008922873085821012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676543674628493180980) (lf 1062957271447494724) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371454885892) (lf 7600761199080276983824) (lf 8707773033276978577468) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 927833890537193512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967193) (lf 1004384090159480844) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672658288700) (lf 7231790284410349322248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572181645) (lf 9150539902853831098384) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311901) (lf 8855446057362144362542) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 1062930883168428052) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 909804095509233676) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 9003074038853966594068) (lf 2617319431)) (node (lf 57728185999369) (lf 963883575726948376) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315628107) (lf 8265069192104676802624) (lf 7315628107) (lf 7315628107)) (node (lf 16175194343) (lf 909824987639660594) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723143) (lf 1116999919636250640) (lf 990899676335603760) (lf 5301723143)) (node (lf 35737416572945) (lf 8265105201110486532124) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852499029) (lf 1080983765658763354) (lf 7852499029) (lf 7852499029)) (node (lf 16712130791) (lf 1062972120894373958) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 9150341744470226436112) (lf 1062957271447568452) (lf 14429642887)) (node (lf 66524279119913) (lf 1008898683830009896) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675162) (lf 1004406080392364044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 74773770403848) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 783712100156669976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516143) (lf 963872580610506804) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 1004418176765280294) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 7453331359479384997900) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9739988966106397196292) (lf 3539297) (lf 828755793683021866) (lf 9739988966106397196292)) (node (lf 128655344099466) (lf 1080983764853276696) (lf 128655344099466) (lf 128655344099466)) (node (lf 16040714439) (lf 981890280205271104) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323242032) (lf 1004418177973239864) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10035244966473436872716) (lf 1116999921246863400) (lf 1099008059235991600) (lf 10035244966473436872716)) (node (lf 33538930286643) (lf 8855220874082240544808) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510330671253) (lf 1004393985495842824) (lf 121510330671253) (lf 121510330671253)) (node (lf 8658034793) (lf 122609640210514) (lf 8658034793) (lf 8658034793))) (node (node (lf 10537361555) (lf 954842291477315600) (lf 10537361555) (lf 10537361555)) (node (lf 136352328261800) (lf 8855256906177794457646) (lf 136352328261800) (lf 136352328261800)) (node (lf 8389369941) (lf 122604942589964) (lf 8389369941) (lf 8389369941)) (node (lf 8658067553) (lf 1062924286098735112) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214830105) (lf 954855485616750616) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231151800) (lf 981901273039798324) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 1004410480452206634) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 990868890815528972) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 945837291111579668) (lf 77978150488493595035746308)) (node (lf 15369314437) (lf 105557411659800) (lf 15369314437) (lf 15369314437)) (node (lf 12027736550504384708614) (lf 8855301946572114755638) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 103360468844592) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3277173) (lf 882798992432857130) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 8264925057125391384604) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102157552558725185994768402) (lf 9150666037728258162766) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 891820484734795844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 954842291477086224) (lf 9002956965054864048184) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 837761897989619752) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951382) (lf 990896930509520904) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 6272523563778688778248) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186389) (lf 8043645186436697161744) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311931) (lf 8265096203806836424750) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 1004411578487455764) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 765688905688498188) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 8117450179329202356244) (lf 9463472261)) (node (lf 1035927981531660455) (lf 1080966172666970136) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7181393995) (lf 8855392020763685584954) (lf 7181393995) (lf 7181393995)) (node (lf 131957302051044) (lf 129755190755376) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 86321394720907) (lf 3383707) (lf 990893079265738800) (lf 86321394720907)) (node (lf 7583703087) (lf 8855301932278463594524) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 9150566962934502342742) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 909835982755938374) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 85771907383428) (lf 8855139796094808195088) (lf 1062952873401057340) (lf 85771907383428)) (node (lf 31339772813337) (lf 9150539916047970631720) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549304248956256280) (lf 765688908842614796) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1056891) (lf 6936723444023752441864) (lf 1056891) (lf 1056891))) (node (node (lf 8117288054694580748428) (lf 9150548910053085855760) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107741) (lf 1080959576402952238) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 860280998456541222) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 1098955282677366796) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 846767993437683750) (lf 9597689991)) (node (lf 12416524425) (lf 963886874261880856) (lf 12416524425) (lf 12416524425)) (node (lf 6241689613) (lf 8043735284817523802176) (lf 6241689613) (lf 6241689613)) (node (lf 16040943791) (lf 122607492726834) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 100059182293016) (lf 1062958370958917680) (lf 11745239183)) (node (lf 1466419) (lf 981870488995971100) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 1117015861212676192) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 1004418179181199434) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 6862972500923845558288) (lf 9003074068540780544074) (lf 31337759285257)) (node (lf 66524816023577) (lf 819750793317351470) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321755) (lf 891817738975625228) (lf 6510321755) (lf 6510321755)) (node (lf 2056431) (lf 8707664918298619166728) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 963856087935844376) (lf 1564833) (lf 1564833)) (node (lf 1564847) (lf 954868679756480564) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 1062972118746890278) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 9002857861673805905932) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061028098951421956) (lf 3309923) (lf 93465468076074) (lf 9740061028098951421956)) (node (lf 7315267627) (lf 1117015860944044056) (lf 7315267627) (lf 7315267627)) (node (lf 1843407) (lf 9150666030031676768320) (lf 1843407) (lf 1843407)) (node (lf 17248952557) (lf 1062972119954849848) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731940489) (lf 136352529055796) (lf 8707854092572713254962) (lf 9731940489)) (node (lf 64325524299827) (lf 927833887449972776) (lf 64325524299827) (lf 64325524299827)) (node (lf 990909030104334484) (lf 860285394489851912) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956283577) (lf 1099000918718709842) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627475) (lf 1116971880478572560) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 8264979110216524578862) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890978005) (lf 1062972117002059788) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034753) (lf 6272559594774731063308) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214797329) (lf 1080956277062172696) (lf 2214797329) (lf 2214797329)) (node (lf 565315) (lf 981902372551442484) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1004413778987139114) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 9003074034455920082956) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1098959680723877908) (lf 1597573)) (node (lf 1867908) (lf 123151745187864) (lf 1867908) (lf 1867908)) (node (lf 14430036103) (lf 9150539923744552026166) (lf 14430036103) (lf 14430036103)) (node (lf 16846250155) (lf 122608700391472) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3424633) (lf 9003074050948594499626) (lf 11476885643)) (node (lf 96218744414351) (lf 864776894657495068) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 8855401042256591503444) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 1004413780731969604) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944596496389) (lf 1080943082922508304) (lf 9003074058645175894072) (lf 15944596496389)) (node (lf 101717107859607) (lf 8265006128515753967656) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885333) (lf 74773770788872) (lf 8120885333) (lf 8120885333)) (node (lf 68727732084797) (lf 6936606350433440595976) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121508719730843) (lf 864770301614358544) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124061) (lf 8043744282121173909550) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450695200) (lf 945837291984273428) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178761) (lf 7453250294686092181516) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3490127) (lf 8707773011286746021908) (lf 1155205)) (node (lf 1384489) (lf 954868679756480536) (lf 1384489) (lf 1384489)) (node (lf 1053962173398212802) (lf 8855446063959214129210) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 134155384815664) (lf 1957999) (lf 1957999))) (node (node (lf 79174300680324) (lf 3539327) (lf 882808885621522480) (lf 79174300680324)) (node (lf 62126769446959) (lf 8265069172313467502620) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933397) (lf 1008923972597448790) (lf 5704933397) (lf 5704933397)) (node (lf 136355885383892) (lf 1004418178912763974) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 954848892909928580) (lf 756683905725431824) (lf 8707773037675025088580) (lf 954848892909928580)) (node (lf 66524816023607) (lf 9150548923247225389096) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 76972189679628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 6789167505832317108232) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615890572) (lf 981863891926204432) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105565801365660) (lf 963870381587218484) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990885) (lf 860285396503117862) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 6936804511016068513804) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3178845) (lf 1098969576328527910) (lf 11208351879)) (node (lf 3959775243) (lf 1117009263874179096) (lf 3959775243) (lf 3959775243)) (node (lf 1495254456089477132) (lf 954868682440998976) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 8855513644349823500462) (lf 860290895269298232) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 116553869975576) (lf 1062960569982206000) (lf 11745222791)) (node (lf 92487031319405306755432466) (lf 9150666010240467468316) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 122608834625599) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 122609103339594) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84626873552489231146975240) (lf 7895990169053459496976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184567) (lf 963865983540690990) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369947) (lf 1004413776973873164) (lf 8389369947) (lf 8389369947)) (node (lf 2023647) (lf 7453367386077380771848) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 1116978477548142616) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288241712) (lf 1080969471201902644) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941733) (lf 860285396771553322) (lf 1941733) (lf 1941733)) (node (lf 3408175) (lf 8707745985290935238668) (lf 3408175) (lf 3408175)))) (node (node (node (lf 92918464454789) (lf 3260777) (lf 8707664936990316838954) (lf 92918464454789)) (node (lf 4094042125) (lf 136347764326424) (lf 4094042125) (lf 4094042125)) (node (lf 15101190289) (lf 8855392031758801862734) (lf 15101190289) (lf 15101190289)) (node (lf 7852679219) (lf 1004410481660166204) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 1117010363385823267) (lf 8707709980683172020280) (lf 1543675923)) (node (lf 64325255864341) (lf 1080956277062271016) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 860290892048072712) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905708437688) (lf 1062970465587028060) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14698373275) (lf 8264961079325340647440) (lf 14698373275) (lf 14698373275)) (node (lf 103916399583387) (lf 7600923345159537033262) (lf 103916399583387) (lf 103916399583387)) (node (lf 123160135155924) (lf 1004393986301149204) (lf 123160135155924) (lf 123160135155924)) (node (lf 17249018097) (lf 7231790286609372577804) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830161) (lf 819750793317302296) (lf 6509830161) (lf 6509830161)) (node (lf 1614019) (lf 1008926169741606964) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044900) (lf 93465468461098) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440955) (lf 6789167512429386874900) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 873778601320824964) (lf 3260743) (lf 8707691946493453205524) (lf 873778601320824964)) (node (lf 88859811120682653817520134) (lf 864791188308672536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13356277897) (lf 9150666024534118629430) (lf 13356277897) (lf 13356277897)) (node (lf 68727060930667) (lf 122609103093808) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1155085) (lf 3375485) (lf 990889780730806320) (lf 1155085)) (node (lf 855780147877691534) (lf 85770228891676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 8855419056655101018196) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329169461) (lf 1004423676336767044) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004465157) (lf 6420169578360718196752) (lf 8707746011679214305340) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 7822347321140702724136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120885273) (lf 1098983321566609416) (lf 8120885273) (lf 8120885273)) (node (lf 68727329235005) (lf 630578721601978376) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638221) (lf 9150512881256066826256) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977629) (lf 8265123225404600696878) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564941984) (lf 1004423673115541524) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 801717702841729036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3277139) (lf 8707854076080038838292) (lf 1613957)) (node (lf 57728185999399) (lf 1080969471201902616) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 1080966173472718906) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 882810542271004722) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 1008913528579162128) (lf 1062952873400696880) (lf 1171471)) (node (lf 7583703081) (lf 8855392004271011168284) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158341) (lf 8855446081551400173658) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896951) (lf 108864469794886) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838921751) (lf 7895963147455695224848) (lf 9002956971651933814852) (lf 5838921751)) (node (lf 35737953542185) (lf 9150566937645734903848) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003407855819) (lf 860288693293219852) (lf 138003407855819) (lf 138003407855819)) (node (lf 909407) (lf 828737101985349640) (lf 909407) (lf 909407))) (node (node (lf 221207) (lf 9150666003643397701648) (lf 221207) (lf 221207)) (node (lf 1564735) (lf 1116992771199516724) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1004406082137194534) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 828739304229896204) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 8707709970787567370278) (lf 13356032135)) (node (lf 129205167055019) (lf 1080981565829988376) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339913230) (lf 963875881695756352) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084153393) (lf 1004411580903374904) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 26939175854093) (lf 131954482479128) (lf 1062970465587003440) (lf 26939175854093)) (node (lf 133053390700723) (lf 6862972514117985091624) (lf 133053390700723) (lf 133053390700723)) (node (lf 134704470319301) (lf 1004379691844468744) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926621122665) (lf 990907379560972370) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959660571) (lf 783705508321542160) (lf 3959660571) (lf 3959660571)) (node (lf 1116998273120780456) (lf 95665833541678) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057749) (lf 990868890211549196) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445859000902036996286) (lf 9002893888271801679880) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826967) (lf 819747494782369816) (lf 1826967) (lf 1826967)) (node (lf 106115557171361) (lf 963883575726948404) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 860290894329774122) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 909804097522712588) (lf 3162419) (lf 3162419)))) (node (node (node (lf 756683911430455428) (lf 3375473) (lf 828755796904312874) (lf 756683911430455428)) (node (lf 1351139265865973802) (lf 7600815248872875294748) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 1974417) (lf 8265105228598277226574) (lf 1974417) (lf 1974417)) (node (lf 16846332147) (lf 1004413780195098684) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 702640708586242064) (lf 8117450199120411656248) (lf 5570453523)) (node (lf 93091568025198314593337364) (lf 8264961092519480180776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7986667591) (lf 891817738707189768) (lf 7986667591) (lf 7986667591)) (node (lf 8389615731) (lf 129749620686943) (lf 8389615731) (lf 8389615731))) (node (node (lf 18143888187405) (lf 7084387473004291375120) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 8265006131814288850990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160135106716) (lf 860285395295158292) (lf 123160135106716) (lf 123160135106716)) (node (lf 17248952513) (lf 9002677717688710758412) (lf 17248952513) (lf 17248952513))) (node (node (lf 15100813469) (lf 954858784151683096) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 1080987063388209204) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028456) (lf 1098983323848310826) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3350935) (lf 8117333085738890510356) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 882786895388868628) (lf 155653)) (node (lf 319523) (lf 1116988373152940056) (lf 319523) (lf 319523)) (node (lf 12027736550504854511682) (lf 136347764326452) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 105015708942384) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3506545) (lf 8117414162626811232298) (lf 5033517067)) (node (lf 1433647) (lf 783712100559470620) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 981897976786665550) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 1062952873400983612) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 837748699420622864) (lf 8117477220718175928376) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 8264979106917989695528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 945860934235734024) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 1099008066416705644) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663780156267462668) (lf 837748703850086416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026805) (lf 8265069182209072152622) (lf 35738222026805) (lf 35738222026805)) (node (lf 778319) (lf 1004410478975811604) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 747674510937079820) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 9002857866071852417044) (lf 1409392645)) (node (lf 127005875314855) (lf 100063880069144) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107553867) (lf 864793391358541882) (lf 6107553867) (lf 6107553867)) (node (lf 1024109) (lf 122610311200816) (lf 1024109) (lf 1024109))) (node (node (lf 139277) (lf 3506557) (lf 891813885987192880) (lf 139277)) (node (lf 3288719401) (lf 837755300919853084) (lf 3288719401) (lf 3288719401)) (node (lf 8929188018558074372242) (lf 9150666041026793046100) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187076642734132) (lf 1062972120760156228) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980840616371656237060) (lf 7822122127965194256400) (lf 9002920938456868274236) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 7896161319033439420456) (lf 1515577) (lf 1515577)) (node (lf 1549304248956272724) (lf 860278797688422412) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 114852675792889672121417788) (lf 8117233999950018412552) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730837) (lf 954842294161932304) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094074909) (lf 9150593962542034059310) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 1062972117538930708) (lf 942183) (lf 942183)) (node (lf 3522833) (lf 990868890009862156) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3277145) (lf 765703199339659302) (lf 4764803079)) (node (lf 12416524455) (lf 1008919572671741976) (lf 12416524455) (lf 12416524455)) (node (lf 6241738765) (lf 8855365002464456196160) (lf 6241738765) (lf 6241738765)) (node (lf 16175194319) (lf 1004418177570586674) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 107213658325016) (lf 107759119401008) (lf 5301985295)) (node (lf 62126769446953) (lf 8265123215508996046876) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241820693) (lf 1117012562677792858) (lf 6241820693) (lf 6241820693)) (node (lf 16712130775) (lf 1098987173548294214) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 756683910557270032) (lf 9003074065242245660740) (lf 14429905047)) (node (lf 66524279119897) (lf 9150666016837537234984) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029609626) (lf 882810539720867852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 1062924286098276360) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 864776894657298456) (lf 1319067) (lf 1319067)) (node (lf 1581247) (lf 1080966172666970164) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 1004423674323501094) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 8117414146134136815628) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3162467) (lf 846770192460939306) (lf 9740061023700435124228)) (node (lf 1053944579064422538) (lf 1117012562409111576) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 13893165199) (lf 8855446067257749012544) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132323209264) (lf 990896933730746424) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10035244966473436872712) (lf 1008913530592428078) (lf 828760194950823986) (lf 10035244966473436872712)) (node (lf 31339638579221) (lf 9150368779262130241576) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206549) (lf 1004396184519131144) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121032761) (lf 1062964968028889170) (lf 8121032761) (lf 8121032761))) (node (node (lf 10537361547) (lf 981863889644191760) (lf 10537361547) (lf 10537361547)) (node (lf 33539064487979) (lf 9150404811357684154414) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820701) (lf 1062926485121654796) (lf 6241820701) (lf 6241820701)) (node (lf 8658067521) (lf 1098953083654569992) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830097) (lf 963862685005709336) (lf 2214830097) (lf 2214830097)) (node (lf 9445602264933595545760) (lf 1008922871206674484) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911047) (lf 891806191083634730) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 8707854071681992327180) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 990873288056373268) (lf 1106053)) (node (lf 1376388) (lf 116553870114840) (lf 1376388) (lf 1376388)) (node (lf 14430101703) (lf 9150449851752004452406) (lf 14430101703) (lf 14430101703)) (node (lf 16040943819) (lf 122608163455024) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3309941) (lf 8707746001783609655338) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 8855220867485170778140) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102158438002440724053245970) (lf 1080977168588996686) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 1004411581708681284) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 963849490866044944) (lf 8707854095871248138296) (lf 14161436819)) (node (lf 101717107957927) (lf 7822284270745919422504) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553853078) (lf 990866691188293640) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 630578717843881992) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230805) (lf 8265006115321614434320) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094124085) (lf 8855392014166615818286) (lf 4094124085) (lf 4094124085)) (node (lf 1827023) (lf 909808494965243924) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 6789167508031340363788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 882786897804951572) (lf 10000343173)) (node (lf 1035923583082487942) (lf 1116994970222805016) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 58829979639883) (lf 9150548933142830039098) (lf 58829979639883) (lf 58829979639883)) (node (lf 16108069098) (lf 129757338239024) (lf 16108069098) (lf 16108069098))) (node (node (lf 86321394720901) (lf 3408255) (lf 101162049536048) (lf 86321394720901)) (node (lf 35737416622121) (lf 9150449837458353291292) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820755) (lf 981902374833176662) (lf 6241820755) (lf 6241820755)) (node (lf 136355885498596) (lf 1004413780866187334) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 954848892909928580) (lf 9150287701274697891856) (lf 1098981670956892220) (lf 954848892909928580)) (node (lf 66524279136309) (lf 954855488301465640) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278219) (lf 1004396184787566604) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 7231871349203642138632) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615939732) (lf 8265123208911926280208) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187741) (lf 1116988373421981742) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 1004396186532397094) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 6789203536828359393292) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 882796790993518630) (lf 10134560903)) (node (lf 101166412513416) (lf 981901273039798296) (lf 101166412513416) (lf 101166412513416)) (node (lf 7315431437) (lf 8265096213702441074752) (lf 7315431437) (lf 7315431437)) (node (lf 16040911055) (lf 1062947375842844722) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 100060054863896) (lf 1098987168514752560) (lf 13892722831)) (node (lf 32439284441139) (lf 8855446047466539712540) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 1117024657305698416) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 990902975072010314) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893641) (lf 7084333429808762830864) (lf 9003002015344788996178) (lf 1677893641)) (node (lf 66524279021593) (lf 864786790262145070) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725987057755) (lf 891789698409218060) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056415) (lf 8707691939896383438856) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 981870486713761816) (lf 1826977) (lf 1826977)) (node (lf 1581121) (lf 963875879145439284) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1098983323579875366) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 7453367388276404027404) (lf 3457325) (lf 3457325)))) (node (node (node (lf 92918464454791) (lf 3342691) (lf 1062942977795948586) (lf 92918464454791)) (node (lf 4093992973) (lf 123153624596504) (lf 4093992973) (lf 4093992973)) (node (lf 1974479) (lf 1080969472007602240) (lf 1974479) (lf 1974479)) (node (lf 140753663541484) (lf 1098983324787834936) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10805715085) (lf 1008913531800387648) (lf 9003074055346641010738) (lf 10805715085)) (node (lf 64324987412501) (lf 954855485616848936) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 1004400582565707784) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140754200477940) (lf 120959097700444) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698111123) (lf 79173159125008) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 8855274920576303972398) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 1098983321835044876) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969249) (lf 666609713886167052) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346521) (lf 1116985074618007576) (lf 4362346521) (lf 4362346521)) (node (lf 581699) (lf 1008923970718318644) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1004418177033715754) (lf 15503777959) (lf 15503777959)) (node (lf 3326265) (lf 747678905225494548) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 7231952420594004721684) (lf 1138823)) (node (lf 1368103) (lf 131948911951896) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 8265123229802647207990) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 108864469516336) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 3449251) (lf 828760191729549360) (lf 13624369291)) (node (lf 131403384971431) (lf 954848888547082268) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 9150548947436481200212) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867061) (lf 945863680263340100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004497941) (lf 1116971880478343184) (lf 7453367414664683094076) (lf 29139004497941)) (node (lf 135802102669479) (lf 8855301938875533361192) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167513) (lf 122604674154504) (lf 5839167513) (lf 5839167513)) (node (lf 70926889558077) (lf 7231754255613330292744) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 88521223348365) (lf 7822347307946563190800) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389107771) (lf 8265105211006091182126) (lf 8389107771) (lf 8389107771)) (node (lf 17248821469) (lf 1004418175557320724) (lf 17248821469) (lf 17248821469)) (node (lf 3211529) (lf 765688909446594572) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 8117513229723985657876) (lf 13221601413)) (node (lf 31339370061863) (lf 963875879145439256) (lf 31339370061863) (lf 31339370061863)) (node (lf 981897982089117834) (lf 9150593969139103825978) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 860288695843356722) (lf 7584211051) (lf 7584211051))) (node (node (lf 85771571798154) (lf 107212047581200) (lf 909830483788398640) (lf 85771571798154)) (node (lf 62125695688721) (lf 8855364982673246896156) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995625029) (lf 9150666042126304673878) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 990900782491205702) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747780) (lf 6862945479326081286160) (lf 9002920942854914785348) (lf 116558702747780)) (node (lf 31339772715033) (lf 963862687556223016) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439179) (lf 122604942131212) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 6936741458422261956616) (lf 1007727) (lf 1007727))) (node (node (lf 270363) (lf 8855446040869469945872) (lf 270363) (lf 270363)) (node (lf 105565801365660) (lf 981884780365135924) (lf 105565801365660) (lf 105565801365660)) (node (lf 1876163) (lf 1004400584578973734) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 7231952416195958210572) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 6936804525309719674918) (lf 13355835527)) (node (lf 7181131819) (lf 116556554731544) (lf 7181131819) (lf 7181131819)) (node (lf 1695823) (lf 8265105220901695832128) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1004406083345154104) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 116553870237720) (lf 1098989367538040880) (lf 13892968591)) (node (lf 102816619585683) (lf 1080949680798302236) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785989) (lf 14966128703) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 1062960569982378058) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 8264925050528321617936) (lf 1269787) (lf 1269787)) (node (lf 136901614297257) (lf 1008901980485484590) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241869853) (lf 945860934504169484) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 8117450172732132589576) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 85770228695064) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 1116998268757737524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 1004400584847409194) (lf 16443547845) (lf 16443547845)) (node (lf 3440943) (lf 9002893890470824935436) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9731907717) (lf 3309929) (lf 6936804527508742930474) (lf 9731907717)) (node (lf 7315365937) (lf 6420223628153316507676) (lf 7315365937) (lf 7315365937)) (node (lf 16174932113) (lf 9150539936938691559502) (lf 16174932113) (lf 16174932113)) (node (lf 8255332403) (lf 891817742196850748) (lf 8255332403) (lf 8255332403))) (node (node (lf 1812111379) (lf 1080987068958376032) (lf 9002857885863061717048) (lf 1812111379)) (node (lf 64325524299797) (lf 1116985074618105896) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 1004406080123928584) (lf 1761367) (lf 1761367)) (node (lf 140754200477880) (lf 1062972122370768988) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1286173) (lf 8855256889685120040976) (lf 1286173) (lf 1286173)) (node (lf 138001394393259) (lf 7822284274044454305838) (lf 138001394393259) (lf 138001394393259)) (node (lf 1008927827197329564) (lf 765693306889125908) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249018081) (lf 7453151215494289850380) (lf 17249018081) (lf 17249018081))) (node (node (lf 6510092321) (lf 837765192095219736) (lf 6510092321) (lf 6510092321)) (node (lf 1630403) (lf 1080983764853276724) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040680) (lf 122606955855914) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473723) (lf 6936741465019331723284) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1089541) (lf 3293511) (lf 9002839851673342902292) (lf 1089541)) (node (lf 100617059377319) (lf 954863182198259736) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630345) (lf 1080963974449463350) (lf 1630345) (lf 1630345)) (node (lf 893035) (lf 115461539381296) (lf 893035) (lf 893035))) (node (node (lf 1946263563) (lf 3391869) (lf 1062947375842476080) (lf 1946263563)) (node (lf 1071961176664260774) (lf 8855256896282189807644) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361377491) (lf 9150566961834990714964) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389332) (lf 107759119622212) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46732801187861) (lf 702640710196887568) (lf 9002893916859104002108) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 8265069178910537269288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967253) (lf 1099000913752653832) (lf 8120967253) (lf 8120967253)) (node (lf 68726792364093) (lf 8707493781512778776584) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682637) (lf 927820696397660176) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311925) (lf 8855419035764380090414) (lf 68723839311925) (lf 68723839311925)) (node (lf 843877) (lf 105013293416468) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 828739301008605196) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3293523) (lf 9003001981259928535060) (lf 1105927)) (node (lf 57727112241161) (lf 1116998268757737496) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241738821) (lf 1116994970491748410) (lf 6241738821) (lf 6241738821)) (node (lf 7449960527) (lf 1004410480989077554) (lf 7449960527) (lf 7449960527))) (node (node (lf 3154255887) (lf 1080971122617221136) (lf 1098981670956531760) (lf 3154255887)) (node (lf 4362477585) (lf 9150539909450900865052) (lf 4362477585) (lf 4362477585)) (node (lf 46734814781461) (lf 9150593986731289870426) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 108858631249990) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 8043537100045640073232) (lf 990899677141106756) (lf 12282159251)) (node (lf 35737953542169) (lf 981877086065737768) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003407790235) (lf 1004403881369075724) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138689183988937637950) (lf 846751500763267080) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 1080943083728535568) (lf 221199) (lf 221199)) (node (lf 532543) (lf 100063880069172) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 1004410480183771174) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 8707691942095406694412) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 882796793409601574) (lf 7305658333200028598407)) (node (lf 102266259726474) (lf 1117010363385823256) (lf 102266259726474) (lf 102266259726474)) (node (lf 13893198023) (lf 8265123235300205346880) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132323242088) (lf 909832140437930040) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 26939175854089) (lf 136352529055768) (lf 1098999263142838320) (lf 26939175854089)) (node (lf 133053122240658) (lf 7084333443002902364200) (lf 133053122240658) (lf 133053122240658)) (node (lf 117112149942421) (lf 860268901815189512) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131113) (lf 1004423677276291154) (lf 8121131113) (lf 8121131113))) (node (node (lf 6107144219) (lf 819734300642934800) (lf 6107144219) (lf 6107144219)) (node (lf 136352328261814) (lf 7084369475098456277038) (lf 136352328261814) (lf 136352328261814)) (node (lf 8389402717) (lf 1004423672578670604) (lf 8389402717) (lf 8389402717)) (node (lf 2105473) (lf 909801898499457032) (lf 2105473) (lf 2105473))) (node (node (lf 1564815) (lf 837761893560287256) (lf 1564815) (lf 1564815)) (node (lf 141300197728441) (lf 981897974504865844) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986815079) (lf 1004406082405629994) (lf 7986815079) (lf 7986815079)) (node (lf 3309875) (lf 8707773006888699510796) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1138699) (lf 3408241) (lf 8707691958588081111082) (lf 1138699)) (node (lf 1351139265060618252) (lf 8264898035527627112476) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 16175079569) (lf 9150548944137946316878) (lf 16175079569) (lf 16175079569)) (node (lf 16443662547) (lf 1004418178241675324) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 756683904919994384) (lf 882806689014251576) (lf 10134659219)) (node (lf 11363716799950966136852) (lf 8855256902879259574312) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 103367511432038389123694614) (lf 891787499385962504) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389615723) (lf 129757338239080) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537050976269) (lf 7822257235954015617040) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 8855301942174068244526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 1004400583371014164) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 6272640659568023879692) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329809) (lf 963865983540641816) (lf 12953329809) (lf 12953329809)) (node (lf 11953940565910645915652) (lf 1117015860944044084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 1098971775352168490) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 8707628896098669903892) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155655) (lf 3522881) (lf 891794094777827348) (lf 155655)) (node (lf 352291) (lf 95665833492504) (lf 352291) (lf 352291)) (node (lf 12027664488512300269574) (lf 9150422830154240180278) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 122607894986800) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 3539313) (lf 846770195413827626) (lf 9597722763)) (node (lf 26941189349415) (lf 7084333436405832597532) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618214931) (lf 8855446074954330406990) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 1062972120223285308) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 864770297587499024) (lf 8707773031077955321912) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 8855274917277769089064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 945830694914506760) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 5460866824533992112136) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736230924) (lf 7822284257551779889168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4362575931) (lf 9150512897748741242926) (lf 4362575931) (lf 4362575931)) (node (lf 1843423) (lf 891817739512496148) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 8707610877302113878028) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 7453367392674450538516) (lf 4630618117)) (node (lf 100617059360903) (lf 954865381221548056) (lf 100617059360903) (lf 100617059360903)) (node (lf 7181295691) (lf 8265069188806141919290) (lf 7181295691) (lf 7181295691)) (node (lf 131957302051044) (lf 12818645040) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1946263557) (lf 3539325) (lf 909828284765110320) (lf 1946263557)) (node (lf 4362477615) (lf 7822284264148849655836) (lf 4362477615) (lf 4362477615)) (node (lf 8929206032956583854226) (lf 1080980467123880020) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320661) (lf 1098986074036666436) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108525670547) (lf 8043483056850111528976) (lf 990895279094595644) (lf 117108525670547)) (node (lf 35737953558581) (lf 8265096200508301541416) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054145634328) (lf 1004393985764278284) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 114852565098911132447113276) (lf 8707529810309797806088) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121508719730829) (lf 8265105194513416765456) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107765) (lf 1008901982364893230) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 1098983322371915796) (lf 843843) (lf 843843)) (node (lf 3195157) (lf 76972793659404) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3293529) (lf 6936741474914936373286) (lf 2617368583)) (node (lf 11342766217) (lf 1080977167783411736) (lf 11342766217) (lf 11342766217)) (node (lf 7315480589) (lf 927847084676726848) (lf 7315480589) (lf 7315480589)) (node (lf 16175194287) (lf 1004423675128807474) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 95660598911000) (lf 1062957271447273520) (lf 9731956875)) (node (lf 62125695639569) (lf 8855419025868775440412) (lf 62125695639569) (lf 62125695639569)) (node (lf 7852433477) (lf 9150666047623862812768) (lf 7852433477) (lf 7852433477)) (node (lf 16712130743) (lf 1099000917913403462) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 783705503489703952) (lf 8707854105766852788298) (lf 963870385950048390)) (node (lf 35737953443865) (lf 1080956277868068904) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956382669815962) (lf 882782499154460684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 1098953083654111240) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 927827290380009496) (lf 1319063) (lf 1319063)) (node (lf 1564859) (lf 1116994970222805044) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 122606687420454) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 846753702739410956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061028098481635332) (lf 3195235) (lf 882798990016774186) (lf 9740061028098481635332)) (node (lf 4094042155) (lf 119855089664024) (lf 4094042155) (lf 4094042155)) (node (lf 131405532717255) (lf 9150593972437638709312) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132188991536) (lf 1004423675531460664) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10035244966473436856328) (lf 136347495333923) (lf 8707691962986127622194) (lf 10035244966473436856328)) (node (lf 64325255864371) (lf 783718702461075496) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 105012487651336) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445950943288) (lf 1062972121699680338) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 1008885487811067920) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665770) (lf 7084387489496965791790) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369885) (lf 1062954524816015372) (lf 8389369885) (lf 8389369885)) (node (lf 8658034801) (lf 9003074032256896827400) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346525) (lf 981877083783626776) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151776) (lf 1080980466318344244) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911015) (lf 1004411579963850794) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 1062926485121990668) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 81370840170516) (lf 1138821)) (node (lf 1867944) (lf 117653515960344) (lf 1867944) (lf 1867944)) (node (lf 13893165191) (lf 864791192335286326) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 107764957872176) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3252619) (lf 8707773023381373927466) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 9150368772665060474908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438020455122562727954) (lf 8043744303011894837332) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306159669) (lf 909834889686761540) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1220629) (lf 981863889643962384) (lf 1062950674377801784) (lf 1220629)) (node (lf 101717107957911) (lf 7896071247040891846696) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1004423672310235144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1130536563082215610) (lf 6567671468958578475016) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 103914386186381) (lf 8855301925681393827856) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504349) (lf 9150539919346505515054) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 1004413777510744084) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 6936741460621285212172) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122437) (lf 3440975) (lf 8707745989688981749780) (lf 1122437)) (node (lf 1035927981128999046) (lf 102262903357464) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99740291233317385788735498) (lf 963872583160873018) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906717924) (lf 134153237332016) (lf 15906717924) (lf 15906717924))) (node (node (lf 702640716170477700) (lf 3473791) (lf 1062950674377408560) (lf 702640716170477700)) (node (lf 26941189333009) (lf 864776898684125212) (lf 26941189333009) (lf 26941189333009)) (node (lf 5704933445) (lf 8855446079352376918102) (lf 5704933445) (lf 5704933445)) (node (lf 136355885498580) (lf 945864786217418822) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 116558702747794) (lf 702640715028725776) (lf 9003074060844199149628) (lf 116558702747794)) (node (lf 35737953558569) (lf 8265105207707556298792) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626206978075) (lf 76970042195980) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056879) (lf 8707610875103090622472) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615939724) (lf 8855419019271705673744) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105565801365660) (lf 864791188308672564) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892581) (lf 105014500917286) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 6936777489418304241676) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 891803990382477350) (lf 11208302727)) (node (lf 1400875) (lf 1008922871206674456) (lf 1400875) (lf 1400875)) (node (lf 7315628045) (lf 8855392024062220468288) (lf 7315628045) (lf 7315628045)) (node (lf 16040911023) (lf 1062972119552196658) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 102259078152216) (lf 990902974870536240) (lf 11745222795)) (node (lf 30240126951443) (lf 9150593952646429409308) (lf 30240126951443) (lf 30240126951443)) (node (lf 51132995510293) (lf 122604673818632) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 1004423676739420234) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410069) (lf 7600842263873569800208) (lf 1099008059235991656) (lf 3825410069)) (node (lf 94300641436780481776779288) (lf 927837185984856110) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 53332555816989) (lf 1004411577950584844) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 8117414143935113560072) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 1008892084880637976) (lf 1269911) (lf 1269911)) (node (lf 35738222010417) (lf 981890277923356724) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 1099000915765919782) (lf 16443613413) (lf 16443613413)) (node (lf 3506477) (lf 8117450174931155845132) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9731907719) (lf 3178857) (lf 1098971775351783466) (lf 9731907719)) (node (lf 7315365931) (lf 1117024657037197336) (lf 7315365931) (lf 7315365931)) (node (lf 1695889) (lf 1116998269026631744) (lf 1695889) (lf 1695889)) (node (lf 1990771) (lf 1099000916973879352) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 1080971125838446656) (lf 8117414170323392626744) (lf 720655664502898824)) (node (lf 33538930286613) (lf 963862685005807656) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098995421161226388) (lf 860288693024784392) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058410315284664) (lf 120953259155548) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627467) (lf 7084369458605781860368) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 9150422825756193669166) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733455517) (lf 1099000914021089292) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657969217) (lf 6789068428839538032652) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830169) (lf 92367298560024) (lf 6509830169) (lf 6509830169)) (node (lf 614467) (lf 1117010363385823284) (lf 614467) (lf 614467)) (node (lf 66527500754985) (lf 990896932791222314) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359035) (lf 8707610881700160389140) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 7748461254658811691028) (lf 1204359)) (node (lf 30239724216359) (lf 136347495333912) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 8855446061760190873654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 122608834625584) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3187075) (lf 846774590507466800) (lf 13624500363)) (node (lf 131403384971407) (lf 1080949679992504348) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211795902611) (lf 963886876812034132) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528305913909) (lf 1004418178778546244) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190542357) (lf 79173158895632) (lf 8117450201319434911804) (lf 46731190542357)) (node (lf 100617327796375) (lf 9150449844055423057960) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967255) (lf 1062924286098661384) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366109) (lf 7453115184498247565320) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914654638229) (lf 7896134284241535614992) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 8855401021365870575662) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304993) (lf 990896931314827284) (lf 15101304993) (lf 15101304993)) (node (lf 3260681) (lf 8707628891700623392780) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3162451) (lf 8707809040083765051412) (lf 1220741)) (node (lf 26940786663433) (lf 981890277923356696) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576127045770) (lf 1008908579434659898) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211047) (lf 1004403883919212594) (lf 7584211047) (lf 7584211047))) (node (node (lf 85771370446980) (lf 878294295977984016) (lf 990895278289027120) (lf 85771370446980)) (node (lf 4362477609) (lf 927827293467426844) (lf 4362477609) (lf 4362477609)) (node (lf 64327672045651) (lf 1080981566635507798) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 990900776048754758) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 7084306408210998558736) (lf 8117513256112264724548) (lf 1237015)) (node (lf 66524279136297) (lf 8265123222106065813544) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 801717705861644300) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 8707628889501600137224) (lf 1007711) (lf 1007711))) (node (node (lf 270359) (lf 9150593946049359642640) (lf 270359) (lf 270359)) (node (lf 12685099164) (lf 1008906378532012084) (lf 12685099164) (lf 12685099164)) (node (lf 1925351) (lf 1004403883113906214) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 7453313345080875483148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 8707691956389057855526) (lf 11208417415)) (node (lf 32438747488267) (lf 981902372551442456) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339946054) (lf 8855401031261475225664) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856913457) (lf 1004410481391730744) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7600842263877932630150) (lf 116561319460888) (lf 1062964968028782640) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 1116978477817331740) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206611) (lf 860264503768612872) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393785) (lf 1062972121162809418) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1946378259) (lf 8855220860888101011472) (lf 1946378259) (lf 1946378259)) (node (lf 136902151184553) (lf 1080959575597154350) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718605853) (lf 945832893937762316) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 882780300735184904) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 783718697226534936) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288176160) (lf 105561438289972) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 2007269) (lf 860288695306485802) (lf 2007269) (lf 2007269)) (node (lf 3457327) (lf 891789699013197836) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11342520453) (lf 3342697) (lf 7231952432688632627242) (lf 11342520453)) (node (lf 7315267597) (lf 756690502795198492) (lf 7315267597) (lf 7315267597)) (node (lf 1974497) (lf 954876379022393422) (lf 1974497) (lf 1974497)) (node (lf 7718199347) (lf 1004411581171810364) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 1117015865977405536) (lf 7453367412465659838520) (lf 3422724115)) (node (lf 11363464596172608782356) (lf 92367298658344) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5839151175) (lf 882780300131205128) (lf 5839151175) (lf 5839151175)) (node (lf 140754200461496) (lf 1099000919389798492) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 15944730714125) (lf 9150404794865009737744) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 7896071250339426730030) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008927827197329564) (lf 105013292957716) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249018049) (lf 666609717644263436) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813393) (lf 864786790262095896) (lf 10805813393) (lf 10805813393)) (node (lf 1663171) (lf 1117012562409111604) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 1062954526829281322) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506491) (lf 7231889370199221420052) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 872488965) (lf 3342663) (lf 7231970434992514236436) (lf 872488965)) (node (lf 96218610196615) (lf 1008906378532012056) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613961) (lf 1116992771468492854) (lf 1613961) (lf 1613961)) (node (lf 8389533805) (lf 122609640030256) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140957189) (lf 3416479) (lf 1098976173398310960) (lf 1140957189)) (node (lf 1071961176664260750) (lf 9150404801462079504412) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953375891) (lf 8855446078252865290324) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582258228) (lf 122608700686404) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83418980732527781374738436) (lf 6715317483540607893520) (lf 8707755018878469062716) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 8855364989270316662824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256153) (lf 860268902083624972) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672658419804) (lf 9002641686692668473352) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719763613) (lf 8043735258429244735504) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362575901) (lf 9150566940944269787182) (lf 4362575901) (lf 4362575901)) (node (lf 942181) (lf 81370840555540) (lf 942181) (lf 942181)) (node (lf 3408145) (lf 846753699786522636) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 1062930883168501780) (lf 1006706695)) (node (lf 57728186064937) (lf 105561438289944) (lf 57728186064937) (lf 57728186064937)) (node (lf 7315480645) (lf 7822347334334842257472) (lf 7315480645) (lf 7315480645)) (node (lf 7449731119) (lf 891817741525762098) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 1116971880478433296) (lf 909834881834975280) (lf 5301739535)) (node (lf 7583834161) (lf 954848891231698972) (lf 7583834161) (lf 7583834161)) (node (lf 64327135158293) (lf 1008926171620704346) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 122608834904134) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 8264898028930557345808) (lf 8707854102468317904964) (lf 14429642899)) (node (lf 66524816023605) (lf 8855446054063609479208) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675210) (lf 860290892316508172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 882780298319101960) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 1116971880747565072) (lf 188431) (lf 188431)) (node (lf 516155) (lf 864793387331960884) (lf 516155) (lf 516155)) (node (lf 1089999768121016514) (lf 1004411579695415334) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3473695) (lf 9002839847275296391180) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1062940778773151782) (lf 1122313)) (node (lf 128655344124075) (lf 117656066375704) (lf 128655344124075) (lf 128655344124075)) (node (lf 16040714443) (lf 8855419045659984740416) (lf 16040714443) (lf 16040714443)) (node (lf 111225898279995991999184944) (lf 1004413779926663224) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 26939175837705) (lf 1008898681950502947) (lf 129749620686896) (lf 26939175837705)) (node (lf 133053390676114) (lf 7822203205952626606120) (lf 133053390676114) (lf 133053390676114)) (node (lf 134704470319253) (lf 666607518017028104) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306077753) (lf 115461539561554) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959644179) (lf 864770297587728400) (lf 3959644179) (lf 3959644179)) (node (lf 136351858475176) (lf 7822239238048180518958) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510321693) (lf 105012756545548) (lf 6510321693) (lf 6510321693)) (node (lf 8658067577) (lf 8707773004689676255240) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826959) (lf 864783491727163416) (lf 1826959) (lf 1826959)) (node (lf 141300197728417) (lf 1080977167783411764) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047274567) (lf 882810541734133802) (lf 7047274567) (lf 7047274567)) (node (lf 3375413) (lf 9002920912068589207564) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2885787659) (lf 3441009) (lf 9002839863767970807850) (lf 2885787659)) (node (lf 11068532865974057385996) (lf 8855193845887406506012) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 131956429406352) (lf 8265123242996786741326) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443662515) (lf 1004423675799896124) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 783705503086870544) (lf 8707746009480191049784) (lf 10403094675)) (node (lf 1499191) (lf 9150404808059149271080) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 1004411577682149384) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 134153237332072) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 8264979093723850162192) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 9150449847353957941294) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 860288693830090772) (lf 794719) (lf 794719)) (node (lf 1157561459784024256) (lf 747674507178983436) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15100813457) (lf 981880382318559256) (lf 15100813457) (lf 15100813457)) (node (lf 1026937276495052932) (lf 123153624596532) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 1099000916034355242) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 801722100888240148) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286739) (lf 3547567) (lf 909808493555744788) (lf 286739)) (node (lf 417827) (lf 100059182432280) (lf 417827) (lf 417827)) (node (lf 12027736546106338197510) (lf 8265006136212335362102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 105015977410608) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3178869) (lf 8707709972986590625834) (lf 10403029131)) (node (lf 26941189316623) (lf 7822203199355556839452) (lf 26941189316623) (lf 26941189316623)) (node (lf 102158438020456222141603906) (lf 9150593980134220103758) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 1099000917242314812) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 927820693310210064) (lf 8707809059874974351416) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 9150422822457658785832) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 1004418174752014344) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 6124949611188743929864) (lf 16846250203) (lf 16846250203))) (node (node (lf 86322065875085) (lf 7896071233846752313360) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026781) (lf 927837189072076846) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 891794096455729172) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 9002758782482003574796) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 7748515297854340235284) (lf 4630683653)) (node (lf 819750800968704134) (lf 963872580610506776) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5302214667) (lf 927843786141843514) (lf 5302214667) (lf 5302214667)) (node (lf 131957302051044) (lf 14966128688) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 237581) (lf 3359103) (lf 945857082320945200) (lf 237581)) (node (lf 3288719377) (lf 8265006121918684200988) (lf 3288719377) (lf 3288719377)) (node (lf 8929206034056095482002) (lf 8265123247394833252438) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205973) (lf 1099000917779185732) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108525670533) (lf 8264843985735028801552) (lf 8707854098070271393852) (lf 117108525670533)) (node (lf 31339772813353) (lf 8855392010868080934952) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549304248285167640) (lf 860280996711710732) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 114852675792886373586534460) (lf 9002677715489687502856) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6936696433977169445004) (lf 8855401004873196158992) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570810909) (lf 9150666020136072118318) (lf 68723570810909) (lf 68723570810909)) (node (lf 843811) (lf 1099000914557960212) (lf 843811) (lf 843811)) (node (lf 3277077) (lf 1062926485121531916) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 8707628905994274553894) (lf 4765048839)) (node (lf 101716168335497) (lf 1117005965339246616) (lf 101716168335497) (lf 101716168335497)) (node (lf 7315628101) (lf 7896161332227578953792) (lf 7315628101) (lf 7315628101)) (node (lf 16040943823) (lf 105015306682418) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 95662008287256) (lf 1098986069003108400) (lf 9731956871)) (node (lf 62126769446929) (lf 9150566931048665137180) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704818709) (lf 1080987064193646688) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 945866985240674378) (lf 16577880279) (lf 16577880279))) (node (node (lf 2214797333) (lf 6715398548333900709904) (lf 1062960569982451786) (lf 2214797333)) (node (lf 66524816023593) (lf 1116985074887098408) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 1004410478438940684) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 6936777487219280986120) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 954848888546885656) (lf 1319055) (lf 1319055)) (node (lf 1564855) (lf 102262903357492) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1062954526560845862) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 8707709956493916209164) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061028098951421958) (lf 3260771) (lf 990885382684278826) (lf 9740061028098951421958)) (node (lf 3288686605) (lf 1080987063388209176) (lf 3288686605) (lf 3288686605)) (node (lf 8781650092016033906830) (lf 1008911877969543232) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 105015709335608) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956877) (lf 136347495456820) (lf 8707709977384637136946) (lf 9731956877)) (node (lf 33538661834773) (lf 864783491727261736) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653364932) (lf 122604673695752) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775554745) (lf 1098993770618060882) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698127515) (lf 1080943082922737680) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 7822257252446690033710) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105181121531399715726983196) (lf 1062926485121916940) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658034785) (lf 6124985642184786214924) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830173) (lf 1008898681950502936) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620231119008) (lf 116556554731572) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 909820589593149482) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 1098955282677825548) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1062930883168043028) (lf 1204357)) (node (lf 15302197380) (lf 119852807651352) (lf 15302197380) (lf 15302197380)) (node (lf 15503909063) (lf 8855392018564662329398) (lf 15503909063) (lf 15503909063)) (node (lf 16846250187) (lf 107758515421232) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624270987) (lf 3408249) (lf 1062942977796407338) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 837755296490618908) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438020456222074355730) (lf 8265105231896812109908) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329415221) (lf 909834883244310596) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465171) (lf 1008885487810838544) (lf 1098979471933636664) (lf 29139004465171)) (node (lf 135802102669491) (lf 8043645199630836695080) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510272597) (lf 105012488110088) (lf 6510272597) (lf 6510272597)) (node (lf 68727732084829) (lf 6789032397843495747592) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506572230797) (lf 9150449830861283524624) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860085) (lf 954858786836348974) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321697) (lf 945860935041040404) (lf 6510321697) (lf 6510321697)) (node (lf 3350935) (lf 7231889365801174908940) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 9002893894868871446548) (lf 10000375941)) (node (lf 1035927981531652230) (lf 927847081589604376) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416439435) (lf 8265123232001670463546) (lf 120410416439435) (lf 120410416439435)) (node (lf 16108069092) (lf 134148203995184) (lf 16108069092) (lf 16108069092))) (node (node (lf 702640716170477700) (lf 3506559) (lf 1098979471933243440) (lf 702640716170477700)) (node (lf 35737416622097) (lf 7896134290838605381660) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852433491) (lf 9150593984532266614870) (lf 7852433491) (lf 7852433491)) (node (lf 134706416615636) (lf 945864779774967878) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 116558232961156) (lf 6420223621556246741008) (lf 8117477227315245695044) (lf 116558232961156)) (node (lf 35737953558553) (lf 8855401018067335692328) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357961242) (lf 105012756086796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 765686706665242632) (lf 1056863) (lf 1056863))) (node (node (lf 8117414155484147122316) (lf 9150566924451595370512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12886450362) (lf 954863182198259764) (lf 12886450362) (lf 12886450362)) (node (lf 1925349) (lf 122606686961702) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 801717706465624076) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 1062940778772693030) (lf 13355786375)) (node (lf 3959808043) (lf 1080980466318344216) (lf 3959808043) (lf 3959808043)) (node (lf 1495254456089526284) (lf 9150539929242110165056) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16040714415) (lf 1099000916571226162) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 105557411520536) (lf 111057654333488) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 1008892086760243228) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045589) (lf 122606687084582) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 111057654505546) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410057) (lf 7822203192758487072784) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719529) (lf 954858784151732270) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241869909) (lf 909804096918732812) (lf 6241869909) (lf 6241869909)) (node (lf 2023663) (lf 8707709954294892953608) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 1080949679992307736) (lf 1269903) (lf 1269903)) (node (lf 96716463925156082222497824) (lf 1008911876090232884) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906676933) (lf 105014769352746) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 882782499758440460) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11342520455) (lf 3211625) (lf 6936777505910978658346) (lf 11342520455)) (node (lf 7315218445) (lf 131949717749784) (lf 7315218445) (lf 7315218445)) (node (lf 16175079631) (lf 8265096221399022469198) (lf 16175079631) (lf 16175079631)) (node (lf 7852679251) (lf 882810542942093372) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 1117009263874179107) (lf 846777891995222072) (lf 1204243)) (node (lf 64325524332597) (lf 1008898681950601256) (lf 64325524332597) (lf 64325524332597)) (node (lf 9003002017000365523092) (lf 1004403881100640264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284664) (lf 122610311299164) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111115) (lf 7822239221555506102288) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393267) (lf 837765196524503086) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890928797) (lf 860278798225293332) (lf 123709890928797) (lf 123709890928797)) (node (lf 8657838145) (lf 6936642381429482881036) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346513) (lf 95661001654296) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 117656066375732) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 1004423674591936554) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 765693303735009300) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 828743702276407316) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 8321925144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630405) (lf 9150593966940080570422) (lf 1630405) (lf 1630405)) (node (lf 1941613) (lf 111057050353712) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 882803388063301680) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 1116978477548339228) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361361107) (lf 8265123246295321624660) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329300533) (lf 990899676537126980) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 46732801155093) (lf 6198808649475800924176) (lf 882808888037507132) (lf 46732801155093)) (node (lf 135801968418983) (lf 864783495753891880) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510272537) (lf 1062972116733624328) (lf 6510272537) (lf 6510272537)) (node (lf 68727329366077) (lf 8117197971152999383048) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682645) (lf 8265069165716397735952) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575925) (lf 9150548926545760272430) (lf 4362575925) (lf 4362575925)) (node (lf 17248821409) (lf 990873288258060308) (lf 17248821409) (lf 17248821409)) (node (lf 3293449) (lf 9002776796880513089548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3195219) (lf 9002956945263654748180) (lf 13221666949)) (node (lf 57727649128487) (lf 1008911876090232856) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173196812426) (lf 9150666026733141884986) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 1004406082942500914) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771571798148) (lf 878307490117713936) (lf 103361072824368) (lf 85771571798148)) (node (lf 3288670225) (lf 8265096193911231774748) (lf 3288670225) (lf 3288670225)) (node (lf 51132995624981) (lf 1117010363654537302) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1004423676470984774) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 7822176171160722800656) (lf 8707809066472044118084) (lf 3691192343)) (node (lf 66524279136281) (lf 8855419032465845207080) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139083) (lf 1004400582834143244) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 801715503818473480) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 1008885489690476560) (lf 270351) (lf 270351)) (node (lf 12886450332) (lf 1080963973643681844) (lf 12886450332) (lf 12886450332)) (node (lf 1990887) (lf 860290894061338662) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 8117396131735627300876) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 8117414160427787976742) (lf 13355901063)) (node (lf 102816082649227) (lf 1008923970718318616) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339945998) (lf 9150548936441364922432) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722695729) (lf 891817741928415288) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1187857) (lf 117653515821080) (lf 1098993765584617520) (lf 1187857)) (node (lf 102266796662930) (lf 783718697629237288) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510330785941) (lf 630578720997998600) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440295481) (lf 1099000918181838922) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1946378251) (lf 9150368766067990708240) (lf 1946378251) (lf 1946378251)) (node (lf 105565532897448) (lf 1116988373152989230) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321749) (lf 1004418175020449804) (lf 6510321749) (lf 6510321749)) (node (lf 1958079) (lf 8707745983091911983112) (lf 1958079) (lf 1958079))) (node (node (lf 1564823) (lf 92362466721816) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268019740704) (lf 954876376337989684) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876165) (lf 1004403883382341674) (lf 1876165) (lf 1876165)) (node (lf 3506479) (lf 8117477196528920117260) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11342585993) (lf 3285391) (lf 8117396148228301717546) (lf 11342585993)) (node (lf 7315365901) (lf 7084306414808068325404) (lf 7315365901) (lf 7315365901)) (node (lf 1843345) (lf 8043744299713359953998) (lf 1843345) (lf 1843345)) (node (lf 16577896691) (lf 909830485197799484) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 1117024662070427760) (lf 7748515317645549535288) (lf 5570207763)) (node (lf 11363716799950966136882) (lf 7084369471799921393704) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5839151127) (lf 1004410478170505224) (lf 5839151127) (lf 5839151127)) (node (lf 2056315) (lf 129749620686911) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 819734305340571664) (lf 51129237069845) (lf 51129237069845)) (node (lf 7010609527555859234970) (lf 8043645202929371578414) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123160135155868) (lf 81370236190740) (lf 123160135155868) (lf 123160135155868)) (node (lf 17248952545) (lf 8707529812508821061644) (lf 17248952545) (lf 17248952545))) (node (node (lf 12953329821) (lf 927837185984806936) (lf 12953329821) (lf 12953329821)) (node (lf 1728707) (lf 119855089664052) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044840) (lf 1062942977796333610) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522875) (lf 7453250299084138692628) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1409359877) (lf 3162443) (lf 846758100785922068) (lf 1409359877)) (node (lf 127005338443943) (lf 1080963973643681816) (lf 127005338443943) (lf 127005338443943)) (node (lf 13289160840) (lf 7600923351756606799930) (lf 13289160840) (lf 13289160840)) (node (lf 8389533805) (lf 120959097602096) (lf 8389533805) (lf 8389533805))) (node (node (lf 1946296333) (lf 3441021) (lf 846777889042399280) (lf 1946296333)) (node (lf 1071961176664227982) (lf 7084387479601361141788) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056162730178) (lf 9150593983432754987092) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434528969722038816768052) (lf 1062957277017636932) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840614172431630340) (lf 7084252365015470014480) (lf 8117477222917199183932) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 9150512894450206359592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120868889) (lf 666609717040283660) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672658419772) (lf 666607514862911496) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386137229) (lf 8855391997673941401616) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 981880384600621102) (lf 8389140541) (lf 8389140541)) (node (lf 827459) (lf 122605479460884) (lf 827459) (lf 827459)) (node (lf 3457297) (lf 882782497342357516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3178841) (lf 1098959680724336660) (lf 1543577607)) (node (lf 57727649128457) (lf 954876376337989656) (lf 57727649128457) (lf 57727649128457)) (node (lf 5033730061) (lf 7896134310629814681664) (lf 5033730061) (lf 5033730061)) (node (lf 16175194347) (lf 1004411580500721714) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723147) (lf 1116971880478695440) (lf 945863679390810160) (lf 5301723147)) (node (lf 7583703057) (lf 8043744272225569259548) (lf 7583703057) (lf 7583703057)) (node (lf 6241820741) (lf 9150666044325327929434) (lf 6241820741) (lf 6241820741)) (node (lf 16712130803) (lf 1062958370959122502) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 8855193839290336739344) (lf 9003002007648207601732) (lf 12282159239)) (node (lf 31339638497305) (lf 9150593959243499175976) (lf 31339638497305) (lf 31339638497305)) (node (lf 8191345281055680184474) (lf 846753702135431180) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 990866690986606600) (lf 2105591) (lf 2105591))) (node (node (lf 516111) (lf 756690501989793816) (lf 516111) (lf 516111)) (node (lf 516151) (lf 954865381221548084) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 1004413778718703654) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 7231970430594467725324) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 9003074048749571244070) (lf 22541666230281)) (node (lf 128654538793098) (lf 1008926169741606936) (lf 128654538793098) (lf 128654538793098)) (node (lf 13893197967) (lf 9150566950839874437184) (lf 13893197967) (lf 13893197967)) (node (lf 13577312605488510992432) (lf 945860937456959544) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10035172900632860393480) (lf 1008898681950724136) (lf 134148204068912) (lf 10035172900632860393480)) (node (lf 1089973376620322962) (lf 8264925063722461151272) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134705007206597) (lf 1004384089891045384) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131065) (lf 115455701016658) (lf 8121131065) (lf 8121131065))) (node (node (lf 6107389979) (lf 927820693310439440) (lf 6107389979) (lf 6107389979)) (node (lf 1116998273120780456) (lf 8264961095818015064110) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057693) (lf 76972794044428) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 8707854069482969071624) (lf 8658067569) (lf 8658067569))) (node (node (lf 8191210140627507527822) (lf 927833887449874456) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 869299194305118368) (lf 1117005965339246644) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274535) (lf 882798991828877354) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 945832894541742092) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033271307) (lf 3457393) (lf 7231970447087142141994) (lf 5033271307)) (node (lf 1351139265865924620) (lf 9150341751067296202780) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1728595) (lf 8855419053356566134862) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 105015977771068) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 79168327057424) (lf 9002893914660080746552) (lf 12013707411)) (node (lf 31339772796967) (lf 819747499480105000) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 909832137216704520) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 134155384815720) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 8855274904083629555728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 864786794288775214) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 1004406080929234964) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 6789149493632830849036) (lf 3162371) (lf 3162371))) (node (node (lf 15101075617) (lf 1008901980485435416) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 1117024657037197364) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 105015306240048) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 828743699055116308) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p32948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6218ec3c7063945ce1e29172882b0fcc20a443587ea10d221bc3f5086d12961fb84a48a0b162428245078b12141a1f0c3c307c10f8e1e183e287bf0f0c1ef45998b0a16622a2c5870a8915062c385408a7f161c29f45438b0e150a8b1c3f522c549861f99260a3d317448f0449f87ee127a8d4c5d523d1469e2c491a690370f1c8d447ad806e206a2f2c8930f590a76113822d0bca0a7293dd175083d49e608081308f771eec0e05277804e0fea93ac5b70d551f9644987e4a4e7464c16752718c8a19aa92ac2270452002c92a526f8d3e49b61fd880f111549ae07a923ca4d307dc1f252678f52222a932c5cf07f9498e0268059083d0a5e3ac829703bd498602c85eb0829497e06880cd00310fee1f483faa4bb0adc15c898ca4b712bc26484c5204d128e1fb84a2a4b30f240648132a4af00b491b92558b5a083a929c4bd22691ede40387b68a23146c2888b2ca4a3147c28d851114ad2bde320863f0b79224644988909433286457b89dd0662276257bc349066e2bda50cc34b066a0d1c50c524f989a31542408c5c9fbb10f42258fdca407175c901524da05e12c489c524ba07644fc25d914aa47b0fa4013811f240a0fea251c6870945302e605923ca4930fdc1f884eca48f369c77484bb1d4d435e86390110976435a251c10b094549165948a5100be2682921c41f08b610521bdc3c506f54906016804d00f1302e6058345065e2bf2605cb150666302a91fc03907f948f651089eb065a28ea91dc101094948e6015812b002a01e291bc04d0459127e2c38589093d17a62f485e50eb10b3e10382cea46b0fdc25152338bba010c2fa8065246321cc3cbc8530f2d0df61e2837ca45f184c04a8260a45b1d743498720853f0f2414f522b878607dc1ef52298baa08427c4cf89244e3e341348fc6a44f45441328f949f133e247ce826d1f4d45b6138916ca44b17142fa52238536488632686490b79149e27a8526a43f107c2308414a43b274490dc09f12253f360a7814b1ed90f9e3bd83e69f973f2c7eb8fcd087a3f8a7ebcfcb1fae10ec7e852198b8a0fea90bc243063a08ba7ebc4411f973f6c7eb84471f9548567ff814b1e713cc6798814b1fe12eb68b79215242e2eb41a48bb8a42f0cbc19b8bd2a42b45bc50a8a0706622822909c035025148463a3873d0de53e0e11f82351f053cb67968f43046e3d82825d04b0476430a907c3c50cf219f41bf513d888610fc89e480f90a6203a906c5d50d551ea642987a8a41700c4105520980620842903c5cd0d55481640887ab8ff21eaa901c039041d480622384491e351c362d785b10e1945d62f59174a3ff1dec0ff83e4a3fb18e41e082b301760a328fdc75f0dfa18742a887230cc247e644d889d10f547de31c861f0cc147d63b183d2a3e715f43b58590a3e307ec1f251ef87e6162c2c48414a3db052c264811e8fb322543ec51eb8296400a8f4c035041d479e08584a6860b0efc18251e58f26202a8e3c3bb238d478e1f9805301a610528f0c031041d477e0458432a3bb059c0b18432a3b71624317801902c2077a8ecc7fb0f9f22a43e751d790ae1ec644e87b0903f1dac2be863708b2198c40f8828816f182c32840b38166003405b51d5811610d28e9c3c30eea0d441f351d187860f9a8e7c1bb01c147360458436a3971c0c24b8540a39315f40f991c70b22200c42ec85f10b9471e0f983d6a38b00bc8cc8018a3871c040af8366a38316142b78598a37f161c1e2870b0eb146f601a84f0a37707fc1f351b98d0e042c16d41b1819207ec07641af835e070c0d851b785d6134407a8120a36b178402384088f27225c3c951b3805e04a237ac02f033e04a2378c6f50e7e1bc28d8c1a5016946be3c08808a35b0dc40ef51ab81d202c28d4c6cf02860c728d3c6cf028614223d3c8770f4d46960e381c5053e1d3c18f41338c8a0a7a096c133001e04b28d1c0890159468636f84c10a5146761fa919ca33f4664094519d8c26025421a519ba1e2090c82c519981fa03ec0ef51978486082a8cac5030da1464e3ec8895110d20e62fa87c390721f0a8c8c3c90539463e02b8018a31b18bc0ef5183a182110485e481f915221e2409c895103d1e063c088129073225443648279102209a40dc3f123051e2e40d85f50f1621ca3f5c44121811e3e3c787ea8f0f1e1c41c518b8bba101a437c5f50f0b1e1443748158f0a20528c4c6db1f51461e2eb82108f8b225c3e251858bae17448a051838ba613941fe429987920a628c0c8950f8545fe2ef85f4a2fb175c7e740e583da15f402f859101ca45ee42d879f91021e7a317c13d02820062315c62f0b5e18aa8bcc13f027600621f2c3c307c945de31180a3089d45d602c822ca2e70eac0fb83e4837f06fc0dd86ff06d21c8c8b8c7ed115222621eac3bb07a91ac607f82da80e301ac03880188d5b1ac42d886aca2df45bc8b88343065628628b8d16f18160ca451d516f867a0c9419d8a20a2db09d41339086a2d7147428d850f14b530861c58c20a2d303fc33e82daa2cf07140e681aca2cb459487c843f22054596221844921e9458e0b18167086d45868b09105089643d28b0c445087e43f28afc44b222545760e381cf0359456e26584b3221145662db82d5045d455e3a2873d02ca0dea8aac05100aa077a8a9c03307f9454613b827304da3e228a7c1f307a5) (ReplayFast.packedGroup 6 0x22243fe52d983de0aec96c528388ea4b1a088c96917f64a0c08892f985762f4a97bc21b063e075409952d981464b9a941c38103e204445e9876f258e028c235928325cd04460f8811107020eac96c8c02a5bb0af45e952c7a58e25a423b92dca5eb15ac2cc52c797fe0afc96e8bff0702300c3af861d25ea4b1c5e952f597fe300c30e811125ba07e43bd862b01463e9c0d28598a5bb300c5fd8bff0ab64bd4088838107564b7297acbd303e60e0415e92a8a5131dac94491f2a5e7108422b52c18eda4b02972c299053e192413052c5857e02ec12780e123fa1f3c3cd45318e02108c29848e7a2f20c7a472c2c70eda079405092e7017a4b123ddc15b0f7504466018a9725ca2fec9798bff142a044423c896888031c2c2a241118702027c2af876103ce239c472859110ae1ec44128889030a044431184510802172c39352f38702157c30f876103ce239c472859110ae216c3d88825111221fc39187270e66196c2e180a708a21004013818482ab05540bf52af83ce0afc04f91f3255e216c0dd879f01c14bc62a28543092215e2977c21b17594b9623a92e4a5db003c16d52eb855e02ec97352e9805e02ba973c3d525720382972cc0317fe18743158477152e029c4b480b3057e3e9a960d2c125c74a7c33052c38c3a1d7c2b2815b0dfa108c39192c30a614b860b885428f771ec43dd47b78f6e229296fc15f0a610c661698318a5bb2f1437f92bf25a910063b081e70abe164442b8889104a1ec442a8829014e188c96a84510302061422787270e661bec37e86f9037605540ab84d10d3e221c40988630efe10b42008458a5b7097c1bf52d9978a4b5e37f92d58ec2156c31192d3a51216428e7d1cf03014b460d98368a59f174410652cd82ce150a965c63708ad4b2637e8530a58f07bc1ea880110fe198431b92c588d22f7a961c7f911454abe0f392aea52f1bfc4548639049e21e43e787ed252e0a320dfc6ff0e4606fc44c87cf051919960b8870b0a85197e332872d0cbd4b060f292bca57f07b450a52bd8eda0f5295dc7230e66198295cc7a110054ade05e846b17bd4ad60649190a5671dbc1ea52b1805a083a957d1f323ae0602956c85d0fad4aae0649292a5531dbc93f83d4a54f02f422b4f3fa36e3cfa952c15903014a8e04580b4a543475c2c8529f900a221294ec77f10114a6e053862105014a660fc8598a52f06ec1b452958b22217444152938c8a4642948c64f23214a3e31e828ea1af496c86b528d8f0e2032945c88910d54a2639192879112215a942c3c307cd4a0e05e8bdea5030f4c93fc80310ba1642937c80f0f7d497685690a108963e6a926c16717e9490e0fb91d0a44f012402581dea4471e243df521981c219843d18884a42f172c93751f78816142a071c0bd01c547d67858f4304de3cba8f6cfa521ba09bc83451c9a34602b48ddc0cd053146de016820aa34b21fc330518b8c8a0a6a8a7c10b0d0e0b7214bc3c9052d44f61fa92429faf485c1154c0b8b9a189250cc3c9244522c62a38fd6915f496c92648ad84e2489a455c01f23d922a63af91f6913b0eec8e4489b856a497244bc44522792256010921891272864605488d877647d2440c1c92349217e3bb91ba90a70fac8c5484d804e46da1ebc3bb07ad0a361e0828c885b0fb421645918afa1642201c3eb080510261f58408860f0efc18342198406086210bc203042d0a3e1e0828e85130f041444309877e0c22181c3bf06050c061df830086cb0ef41b2428b87820a2a168c20705a1201e1dd914e87a70eec1e943d187760f421e7c3bb079d122e1f7848a880b0fac202440787d6101a243c3ef090d123e1f7848e89130fbc24445318afe14c222bc58308ad1ee640387b8900b201c40247f7900e1fda3f4c8070fd11e8e40387a28383217c0e047b590be1ed2418c85f10611fe642f884c8f43217c3d040098ff200223ccc7f90f311e264298788908b214c422483b90a620ea43fc88110fd20be440882e8fab22043ea47cb91021f2a3efc8930fbd222644e889a909322744244825913a20923f7c89d0fdd1f2644e87c890cf22a4433478d91521e32423c8a9108d20a645488288fdb22a43f647e191521f8243bc8771111210e43b8842904322344104841912e2102431c89510c51dfe44a877e906b225441a473b915a1cea453c8b10e7521ae455873a90d322bc39d4867914e1cea2d5c8670b55219643285aa90c7218c2d547c190d616aa3dfc8690b5507063df81c08f7b1ef40e047b98f8207023c6c7b9038100263c680088f131e2400447838f0600223bfc77f001149f601b84e107f90d9e1de836686d30ef41b4452f8afe14ba27dc58109f511562c1845488b3160c22c448d87de1232932c3f124c9495e1229256a483091492043e783fe0f9a8a9c3f122a548fe1f8923ea4770fdc91d51f383e247ca8e3c76f238d47761fa91dca3bf0fd48ef51e78d0e479a8e6c3f5239947060fc91c0a3870ef48e151d587ea47528dac3eb2369472e2c391ca82670f240995197806a465a14dc3c905350a861e482a088cf162c233453d8b0e14f21fec3f107f910e61fa843888670fd4219443187ea10c218dc3c706350c7e1e3831e86430f1c190437f878a0dfa1bcc3c506f10dde1e28376894f0fdc25344a187ee1282286c5890a19142e2c4850a8a1316242844319878e)) (q (ReplayFast.packedGroup 6 0x382052c4910a11017e052805f0df2187445e83e70a8e154462f816715561c2c2a1862b01463e9c0458acd806202c2555c0a500be1be445e861d0c560ebc85c48bf808208621f3c61d23e6319445f862b07cd22fe07290b50ade1ab495f8c4e917b0afc02f472b8c9e4c5a37cc6f90756187415f93128df30afc37c85470ab61544395875b8ef61662395c61d0c5630cc23e8cbb01464a5c0b38fa71746055491780890a861bee30882608df3187431590b907cf43640d28d6280bf02940728c6900be0eac8b991ff0eb633140f886230ab6164442b888925a61c9c37e8699197e328c2b6862b224d017e02f855b0ac2331465181518ef6470202fc0e5186e05448ff83c307ce18ac31180a300be306416583230ef61bfc53681370df21c8c392872b0d320c1465187e30ade1fbc87491c3180632fa37cc8990fda470c97a8cbe80bf0d3c5a18a6d056e017c0d28fa682a330dc37f8cc503e24b5206dc1b906d10296052898f18d20afc4c78aab18d2028430e8acc814b039406d875f249a24ac30e8565014a26d4059862b014e3f8c489811303c206147bb87b5025a228c2b492dd0e45029649585650c3a22f445f875f03ce4cdc969885910ae216c39887330df21bec2f287e50f62222443f86610cb61c9c34b933906464cf44ba8913021e044c09b818502a20c1c052809b25514cf6191834f12262504089823f267705fc0dc8150a67324ac059862b014e06141788fbaa66f079c980524d81b602cc31582bf24994cd637e8722a49b18746b1c0a31f4d2b36059924c8f1b156c2b28acc81b70f0c07289b915a2078c0508565266a33141f38323016618ac3118d671ac63e9c15b8b43069e29b460c8113026e06147bb87b30f5e04b42f2815101b61e347f1856902b632fa99ac9b915a2159405081e32602215c3d88185022629b2999c29904ae45e2998c2d324bd4cbe417885aa65b0b2c8e1532382724c8a995c0ff05ad4ca60a1850aa64f15649445325a50e1c82991c581077a1af41659321860a229e3f488a6a63f02f405d8b84837f093c0df52d38ec24b4a98ec29f043a08941ae531ba4be0a7a98cd2cf21354c5e069829e9e7f1af4182405f9686017c15b8f3ea62b05bc2a15311802a04a297ec7b910654be61a791d1244f1cfc3a09226a5c31edc0c052898c3e0afc8f9c76123e64a248d2c85b0e66469296ec6fd135d4afe34c90baa55301042ef9222a5231e1443251db84360a6c14c874f23b5489e10d829f23b7075418f4c0385b20b5c08391ca97ff12448d3415581a64a42087c10f02a92fee3c2880a806700cc9324079a44e01e25f6c1f325512f7e07f812e97a717541064bb984be096c30992e096af00b4579c5d104212a5e3da8802822302f407040e581ca11e40884a158ef247c2088c0e508ee2ffc5ef811125b923a603b80ec82232fec95f8bfb022203945ef8c030ab607ec1f2874107be0f0c5ff876b11d2164442c88570fca222415c82a917a62bcc5ab8a97069e032414f8bb9142a091c10e86bd01da2fb40548bc58156476a0acc15917892f7e5fd92bf17fe2f7c5fd4bf582c2058c00c4bdf81ca1dac601855b0c3a164442d887f0cc218dc2368bde97a704440fd83e50e82300c1ef82b905520ea430f8af316ae1c8c0648731142a0a7a5e2c39525f925a60b381ac8f7b0c5416d446f8f3e1ef213dc161024a06aa072c27b12d20394088846f260a4be2237c27b12d20afc5ff427b92d22f14072827b03f22f4c3bb846f17be028c05e80e10f3a20942cc85470ad62fd4601842322ed2f4e088827b23fe2f4c9888bfea62718ac85c5311980618ac310839f21714c3e7d18f9f08763e82986c82908ad09ee072811117f609ec9828bd3261a300c2ad839f21694c364b48111260a2f4c5e2854725520e7c601530b887e4312984c423260f18f422b46818d021d62982c1f723b31de41f248858c7a0a3213dcbfb12d22f145ff888523b211f432780d32322093413d855b180509ee31091f310ae1f2413d53038c4249363158fa6a3fb00d41084a158646084c10d8bb9142a04dc1834bc5822207bc0f88bd323fe2fea442c96916ae02ec5ff8111110a47fc5e9876d178a47660518968915322a42248443217922a6860843f219922165ff8969017603945fd876b11522f4c4428bc581c22394975879b0f9e09b48fe488591522f4c3b58639178a198443c88850f9e20148fe826b25652f1613b826f256647648fe48a98ed6300c45480990c3a2392454cc0303ee2f148f9885b10fe22a25e2c1110a8e152c92681ac91cb02ec31c921881cb25a454b80e511ca11d45ff48e591ca04448ff839d17a5239608891ff11ca2f4a072cbc515e62a5c5fd855d12d2028450a82b701ca1d846014bc5952e2fec2ae896926062f145e982bb03c60e7495452b781760abc0704bc5952e25a408883c30ef20f941f08a15038e072c191834f17724adc1538b570c8a04cc10992710c2e300c09b855d0142078c3b0930110b2215c3f28825111211ac183844f17be1acc39884230eb21c8c5fa870b072a2f1295bca9712d2028495b81e301c21e7c42d930118054c0e54b8bfb12d22ffc601855d23e6216c3cf88570f62028415f81e30752473a980c55f0ec2164297fc15925fb1bfc1b452c78c120972088d2c708f20442941c1ed25a904469418110a5f7) (ReplayFast.packedGroup 6 0x3b0c36d8a3b078a28ac2758a71078a0f0c1c483b31ce50ee691f841d09524ee43a68745039207443a987ad24fa136c37585410b3211bc1dc8eb91d863acc75685c30db619bc46586db2772222c42282431cae053c8d0854914c526a62e185f510e221dc465c69b0ab6154465d43b983921d142cc81d10e9a15043a986eb2772075c28589a91dd63b7427a88cb0e8a1d4c37583c707860ee24d4c0430e8a1d4c37582312772075c28583c7078617744d48ee709ea10243c0886d07721e2e1e483c30bee2e5c62b82b10f1526a62ee85c30db617d4436878110a6102422984f527663b1c21188d794c6233e28b8cba88df07243a2859903a21d342a087530dd6075c28588ce8137348c04d841d247e136c0e8874d24fa15043d68745078e1d4c1e483c30dd611bc1138229002616d421b889306be398c2218e5a88df1eb491f84db24fa1d143a986eb039216640e8874d0a824ee40eb850b08de233e67c8d0f1a32342468186db119b13d4465ccaf0a9232a2237c23108dd232672b84f51cbd1e2e52d8caf18ae32a40a7876f0a922272237c0992772076c0e480ed08de03747098e251c3638b402185dd09ea170c36d878b081111be3a287530dd607242cc93b903ae142c1e383c301e60ee61ad93b482eb146429089a481e726a448985171369026e91f8d232772026c6cd8d85083a336c00e812301e6053c6be824326f9048e118920281e7010c2ee80650f221e0420484f51b1e13646d280f18b861b6c919409b883a1d4c69193b903ae142c1e383c3013633e4078814d19da0d5c0a6824319d903c6687802301321d143a980f102fa342426f84d31a321bac68186db09ea296a078cd0f03921d140e8875301e2340c26984d90352346437593c081e312a40e481d109ea03dc4e4811d03521e9426f88411a321b6c293409b83ae008c3a98d232772142c25483c50e8a0f1c1e1814b24aa08c4466804300ca1e443ca87810f4e232c04d80ef01e603c40ba812305ae090c379916f1c6505d604c8745078e1d4c1e18179014205d446783b906461bcc5d643b99a460ee4464830110a611bc3f348cf83b607241e380ed120123261218e6688df160c06181c082eb076c0e483c901da23f204dc78107d6008c1dc83c707920f0c08e811f02f205d404d877f0b4e231446b88c9119e101c0618581064a11ba465c02300ca1e543d380f51196026c08e48cd81324ee40ed874503921d4c75c82430de6395c0768e130dc6037448948cb81ea081c1e283c700ca1e443ca877f0f4e232c46682cb023d49561e383c924a94f0636d89d0a77f052c03253bd8ce24e4a9ddc74d03a2136426f8540a7730f1c1e493b78bd6016411753b5a76a1b8c36f8efca76b399c36d8e6aa7670f1c1e493b1886210cc9d7c5b5002608ba9d6c013015d4eae22d919ca753177420153a78a6647321d9c1a507654e4e36d84c90d3d4b1e2e984df22a5372e1e283c702161a1c16f4dc7931e0a9c5be4db7878a0f249c947db878a0f2496347a98ce203d46d682cf0fb61f643d48887023e0d2434f4dad86620cbc6d64db1a4ce047a6d6c11f24ce1a7a6d4c19f0759348e6d48d231b8e35bc6db82731b5935be1e283c3075d348e1e283c3075e4e8c6918d6f078a07240e883c31b6e069c0bd8a8f078a0f1c17982e71b9636c49d2c67d05b14e8e2e89208a7430e1c5e34da9a73a0f1c1e2932b1b6200d41e483c3042216bc2e8825d1b8e36a41d78dcb078a36dc1748717273f0d8c5e3539d806a48a29cdc017025d4e661e383c306b52a3e5488a8f07122a629cbc6eb272b1b6c07253938112096a9c8c6d306b54e3e2ee804308114e362ee9224a71719d49c4c0f909154e1e080812e941f2844507854b142d4e163a287530ddd4e0e1e283c705b20b5c2d8800f041d0d669bd8358a70319c434f537f8cf648ea9bec3c707860d5a9bdc7450ea61baa9bcc02d26ef17541075375878e0f240268226a6e70e6c4465371877a1bfc433536f8fc21fea9b6c76d03de0b1c973536b8ee219aa340c6850d014da637f8722a6cf1824312530781864c1a2d5c7870b554c9639f874f0cd54c062a586fd0ec2079c98083a72649463e0ef8105231d4d960b8870b0a814d8e06280c700314d862b7935f8ee64a6295cd2b907ad055e04d815703014d763668320a6b71d842a58590822307c408853598d7a04e4183535783f64d3e1aa934ea6ab0a7c972874122e54d4e3f287f0a6a31fbc4355287a50e1c9a9a7c77523a14d3637f92d2a697148428b8cb6a38b02248e253498d6e0cdc37253479e96052c80c5345866e04dc35b8306a68718843118cc6a6834d0488686df22994d0636d86e322214cfe28c851f191d4cf630f87268a1b050c28651458a96274a897c6fd25a504267e58897225e112c8a24105821204140ef4ac98ab615742a48ac8a673188c3108a6ea62f124428252f58ab615742ab8abca5bf029c56852dd94f60ae456552bf8016004c05a52b383d60e6c3b1833b07a54aa61e3834f10bd4a5e1e2816503bd45660b2837c8f7b45643de524d8ed6187c37e854b0e453cfe09c8f3ea3e706548cc51cf828a077a8e1c089234b182412f50e983e64aca6b1c70125bd300e2b2861d0ebe079c98091a525a52aae0f187a10f6a473a45ec0a103c64c0437cd17b01c111be09c86bd03821f9c18243e788de))) (q (q (ReplayFast.packedGroup 6 0x1c049a8932ca7c71db41e853bd8b161624520858714aa4f8c9de84231ac23bec768826f233a37ca9dec58b0b1229042c38a5527724ef29f1c58b0b1229042c38a5523be4ef62118ed0a75f4ef49d786d327c3173490393c38b7218b29d7d3c327c64ef49f08d6107d21d0c3a8938d10e6203c44a8cd927724f2c9d782491ab61bcc27186aca7c712a425693cf1aad4f8611891a8a77b35846b684c50db64ef29efc5890b0e19b43378d5727bb040425353bd8b8a4f249c68873101e4ef41fd53c3a78635829edc30b06ad4f0e69080270b8a131c1fd880b0f0a4f0c9e4938ca787348401385c5098e0fec405878510221e6440491810dc634ec967823127852fae28c8beaa7b319f490653d78b12161c07780f701ea355c69b8687094d4f3e2c48587279d4f5607f9212a7a712a426884bb1ada355c9e8c67b093d4f3e08084a0a79b0fdc8f353cb8ba24ac29e4c231259d4f1e0d18574a78b0bf416753c38ba2083412482431a66336469285df0082232e2f988cb00c54f066a692611a494ef60138d21277717448fe53b98b0e162c9dac60708614ece2c285870ae14e362e285890b164e346a6926122fe34929d7c43b089235429d2c7610e4d4e26385817106f94c3e2cd83fa915322a498753839ed6401c21f90028ce719cc37f82d0a28b272c8a289cca6fb1dc437953758b8a4c8637182390be94a4611f83b282eb05d4079526b808e085a92ac6b7264148ce24591a1800a102277ec4fb090d3b9e36d85229dbb18243164ed98c0e10d2763c69b0c3a17c2761c6db0be13ae612f85b504553ace30984369d5b15c40b385789d4b15c42bc81670a89101e2ee8043080d36b6185822c9ad7177c45f4d658bba17d26aec7c50f05354e18582da9a73024c04a837c8a1b1b3c2864d27802e02d268ec533247533562e686ae9693181c31648cb8566085a040c533086501161018081008a0022229c52b0919098e1e283c70f160b642d888cb078a0f1c16b82d90b6216e41e4801704c619b40778e5b08a6026c66a8d1d2412350c6938d2f050a134401382f1078e0f241e18b491b5a2d2a66ac3c5078e0b642d88e5b19aa34769048d1c99ab0f141e382d705b216c42dc83c9002e098c33693831aa6114c66a92091a853356268920907d2026c1018d391a4e09242ff8cd51aba22542ef926e9aa71e2c6b58ea51aa635941e283c705b216c49044d5387d2396c6e5809b0fb64e8c6a98d2709723ab469c93830462092466a8d5d1a5e010444a85df050a20248c082169d5b0f141e183af1a3a0bc43ed8d2701360f241e18d3d1a5e0a141e68b4a88a7114c2e585c71d4b350c9d18e9e88a70f141e384530b924e946b5cd6b27463c02739c00f002e02c2735c0130161399e0078e63802e02ba72fd28d0915114e16484529cb70f141e3932a9caf187490c4e3d8dba1a7a71cc14d023d384e43685f29bab0a9c15d8b7a9b4b17742f94d9b8cf616f2691d1e507f5336e01083fb23ca018a04dc09b19b6348a6cac79900c9363e1178d85801608426bec5b50c5935e61e283c7079209749d7825a99b7336c12293749a9316d4312412b834604aa68cc60723a9343e2e686a89a0713449354cff80860192676c6dd01c9336e9dc841e944f1bcc35549a98c4a23262dc86aa915713d4204485380160054097474d878e0f0c1ac46bd808605240324453878a0f1c75293a51c710ee615f92188767195c2f9409b8bae026a114d2910be903c62ff88628137348c9dc81d7078a1d141e3875307920f0c91f841d0a16026c113822926fa00ec00980150b6a16dc2ec86f304c60b7c4498dd51c66395c7338ced0766397c464867501e10ece26d84d91afa39ac12ac0f505d6149c93388aa81e30fac2548409103a20643c380f11afa136c9c48e5e81e308141e283c9003e03d40a58009144e09544fd409b9a4648fc20e809b0ea64ee40eb850b09521d140e4823107720ecc0788cdb1a1e1d3468c84d909be4eec68185990d7a336c07b84f51a1217743c58ce90cea122c41b88150806114c9d98cff0a562954654883d8a42329a3c5c3c5078e4e923a6c5dd0b861b6c2fa886d10e220d443b852719d2372c68184f501ee19bc24545278b860bac9de40f187d648fc1dc823109521d343a281c903a2010c41e878b01e2366c68e8da50bba170c36d85f510da1e04429840908a613d46c78dcb09a635e42cc8d95040e19c44d488630a8617ec8ea40f1808608c425483c70786007c0a580650f2a1e9c42180f106b63bf40a583c707864ed4733852722de3b744558dcb01ea391a078c231003e052c07888cba41235aa3c5c83d046212a43a281c909b2137c9dd85990f16007c021814b00ca1e443c0883511963b7427a80f719f310242d1848a91971774429840908a613d49d98ed91d8e11bc211851514bd1e2e02182310ea64ee40eb850b078e0f0c6cd8d8f0bba13d4204878110da1e2c371835b1af920f63a287530d791ea6204848b09f71e1c40c43b39a464ee43a281c90ea63ae46a48cf91b0a0ecc26f859909f61af612186f289f74ee426f8eb32776052c1e383c308de1b8c1ad8e5688df298c2a48a688767348c9dc8d850296007c75c875303ae142c2548745078e0f0c3758ec30b861b6c52d8a2114761af409c83b308fe372c27d8e3d107a0bac3f487a926b10ece6c2814b0786) (ReplayFast.packedGroup 6 0x2643a187550cd607742c281cb0b16107475e52498d2a3292919c0031b46161c2c584310b5e47f277fc01702513b8607f81289397175c91f48cd8b12161c7704003919a000c77f8ed5006a08442eb89ca9dff4eec46640039dfe233400185850b0e09d413b93c71c153bfe00188cd09c211142258e909df7177c020823b042d3b864cf89ad0902269a745c5890b16010c0208e499d8249846e44df3834616142c384e30ae9364e26b93ce9ae319f42718cd4919b000c6c68d71119a01143a187511b12369c9d986eb0db6134c3d484f51b2536262c2858709be15c26b8cd891ae2105c6c14d71887e3632466c43f1b05000e0018e48859b16242c585df0bba35c49308d888007000c6f982cd08862332713c6db0dc639b2466c0451dae389c36d88cc9c4f1d0c3a886ea919b506476485850b12161c20b88cd1d5532362c4858b0bbe17746df92611d5516a697e84568b4316a42d0923291af16242c585df0bba233e6dd92611d150b360018df3008a1d0c3a886eb1c4e3a4475386db059a3b846dd88d70bbe080c36d85c307da14ac74a8485119e19b42d88c8c9dc33a9c36d85c307da16242c3858b24c23a2c2ee88d70a563a541fb91e7090a38ec467866d0b62081c646c8650f0a17d411892b091af16142c4858711ae32a2166c0451d4e130403f83ed0ea21d0c37585890b1633dc00e82cd1b761a7e930841e859b3a9c36d85c30b12161c10185df047601042fa886d10e621c48c0877f0f2e21dc6b58065191a139c1fb91e7090a38ec33682cd0d3d389e224800298f716242c58dcd24c23b12467c5850b12162c2158c8718f6145c9fb44858b12161c9ee40039be601147668ef500fe3b840018e27008a3bd42e187430ea2506476d86eb0db63a741f685850b12161c2c587a909ea3adc93084191b8634341018041047617d443688730efe1e5c24288cf00c91ea62c485870b1632a42118c7a800712a474e80010006009400e8e991a1a506420c8edb1d6e19bc27a87a89dc33b347708e271ddf00dc9324ee1888a3bca74ec5890b16177c2ee8dc324c23ada6f9ce490f5a37cc74e8e269da316242c592611b86106c0208d0c9d7b03b423e4e9d888637ce6f98ecc9c9336642218d8c9c4f10fc74c4df388923a426b0c67d1a2703fc16e49cb887e3a8a022c0451d3a272c6b0843f1a25367e2ea8cd29a27272c6b08ed1008a3a749dc93e699a700b41084c978b0e162c8ef49cb93964e8c77d4c958f0220d424584890b46108c20149cb808a503474e452f8b0a161c2bb40458a5e01144e584e52845323642585850b12324c28b8c9e909716142c4883d8a424cfa297c0450a5e3a7441e87ad1b3d20f62978e9d2842272a297c04527a23b84256852e8fef19f4357452f8a5e16142c4804527a23b8464784f50b0a01142c585891d7a49846e28587192e4f44770875503ba4ecc777852b1da24fec6f982a11c4e2e22297c9cb0b0a16242c38517191a32542a585711ddd01162c285870fee3a749f48ed108763bbc2b889cb008a344c29787f71d3a4fa4768843f1ac210ec77785850b0e06842bb40458fee3a749f48ed1087e358421d8eef01d24fac3fb8e9d107a12a477f85cb1396334c2c4857b0b0e367c2769249004e11fc8f383fb1c922024408880d0fb221dc02247f78b0e162c97f8d6123be3b444258efb08823bbc9d987f7083a344a425c58b0b0e4bfc6b091df1da200cc20e8d1310961fdc77752ff93964bfc768844508863bec777941b2847367ca10c41d0296344a97fd40f27723bec226841d1dde1fdc689484f8a4231ea425c9cb107a052c2958d9f28323b823fbc9cb09c214ba339c4a1093e00542db91ee8a5f052c6cf40458ce21eac2e583e905d6213407a86a10d3e07840ad867305a20b3c2aa852f072a04dc425884f0fca1fdc3dc9345008a4bfa41ec9cb0e8616142c487510b0e1bac41e88cf195120f62c285890b0e146441e541f8b5e0982027c04f23dd507626c93d09afb16b46be541b8b9e49f2a0cc4db279d505e01c8210a82b16242c3858b086610c400b85b9094d504e0098fd6a823314465282b1171d501e3a187510de54fee2c3858b277b02543098438941f19f416e49cb8b0e283c2c28571277a4ee476889cb09be3a7421f9406a7f316142c393f708464fe29fbc5850b164fda9dec585141e161c2b893bd1df6503474e84d327f63b82a07c5870b1610cc218800d0b5e0ff2a06d3e9087a3b42a05c45901831cb42c840bf817e03043bf49cba77a1d0c2c287510b161bac4e5842327ef290c28a8a46939716142c38a5f277a1d0c3a886eb27ed27162c3858b1396108c4e24a0f941e3bbc2c2858727ea50140e581d3273a06a2a04d2fb0e3d501e9d18d60a80b1754904540384c250060068210941f3bbc77f8a0f1b3e500438a93bb1df5389e1428e26a8033bbc2c2858714ca15245354a0f83963bbc2c2858727ea074c08681a91dfe133c50782eb1c924e8c90493ff1df6175c38a84ef14a54ffe2c4858727994ff61b583aca7f713d420b8ebca7f3297c9fbc51514c5499e93386a0a7eb45149fa8a5f0abe29929fac54d0aaa29aa507c5850b0e283a513c67d144d45be8e8916ea7e70c745d64885818622129f8c58914914fbe902811ca7db1d543a1866aa7d7068405953e98b0e162c8ef93b91ac24f9e2258efaa7cb)) (q (ReplayFast.packedGroup 6 0x36d42c5858924c2017412185a7a406107a2d2c12105c604c20bdd2db00ba17742ef85d90e8616142c487510b0e162c0bd8db50de6053c97e86e314a231ec33e85a524c2107c26f846f1d3916960ec87511b7a0c7c8f7801505b505ee9ff92db0bba177c3a18751026204340a5817b18f61bac36d8a5109da105c75e417b8262177c2ee93ff246e03dc0a592db0bb219f42d294050702007c08681cb03a639f40d3817b137e047412187a51b7a1e4c8d045a58bbe17749ff9237026203dc0a5801f0b4a169c2ec85890b164e3493091ef234232346dc803b002a1e4473e877f05ba01f41b58daaa71b1d540ee8dbd1cea0c2c16d82d9002a0dac8c8822e991b177c2ee93ff246e03dc0a5801f0b4a169c2ec85890b1649848f791a11b7200ec00a87910efe0b741b58dab0106325c646524f8b12162c92752fd82420bc40984ebd9b7a38fe12192029b6331ec9e8923699a30bf41858e3f01ea0b3a667c02707f620243ec80f5059e4d1491e45a18b12162c6689261199d0b366de8247009a36b2090c5df0bba048475e8c7a82434b6c6d885dd0bbe166c2d185d90b12161c090923707ee479c2d093d109b219ec16688d7094e009c077801507f648f48f78809029636f467e8e3f0fb24bf2090cdb10bbe04842e9938d026200e4107824302960924670538d8242174c96d8db10bba177c2ec938d1d8e04c401c820f048603dc00f82311b7a047c8d093978f261e929c6cdb10bba177c20c8dbd048e480a97ed3c51c09048696d859b11ae4bf49c684e3059a03dc01383fb10221eac09081730a5d4e3697e847f09d24bfe0868130a5fb235c96d81310b36168c2c280f7004e48f41fd8809106a122c28b8be2a5b717742ef84a925fa31ec9e892db246e12b446b52fd899204c296dc4a90bba177c9e89237096212ac0018e9d258e39f26d8c1310bbe17746da86e30ea21d0c37985890b0e162c0a688db1b6203dc07a923723ce493e71f92611b6536c62ee85df1b6a05343a887430de61b8c2c28a690b12296c287858714c6166c2d1858b247a235c9fc8549191a3a748ef8d891cfa31ec0118db1272548de2c4858b1b82498475851a1a3de00ec0324ec78b12162c67e926119c13af634587430ea24e5a6dac5890b1639649308db49cfb16242c593c09c470a7c8e14e05848e48da6ccc479016536368c087909a5716e42d8862c995301042fa87c3042d3046044825e97d732545d9c781234120763cc881c973716142c488f191e22fac50848f18a2a148450648cd89ea32a22d0c4dd279d12169d78d468263121409885a12746368a2d0c485119a16846c148cd826217f62eb92088b4312142c581310b0e477c21e8d8c890b121409881a10b0a161c2b984850262068401885a1241202d42d6801323dd168627081a1083e03a42bace67242504c62428003008a1d0c3a88d211b3235a42e081311a9a4e746b693df0aea1bac36d85a10cae34ca2bad39d1ada01140988d4d1b26355c3a185890ea21bac36d84f5095e324a098c1311b3235a46c98d57008a1d540ee87430b12072c2c3858b24c2349447885751ada46a46f9824907ca34cc335829f01da195c92788cd055e2e545c58481173515d62c5858924c2349447885c11b26355c1f793df095e17f444385750db61a6a2bac5850b0e1c5c2ba81a31a8123c62ef85c11b26355c1f784a909c635b436d93df0bfa21b4455c8871d8d17f62ef82030b8217f2098c0451b3235a42e08d931aae0fbc0ec87430ea234ec455831f1a4a080c2ef823911e21bb46b686dd27be04c42708d47271a21b42fec86301e217f469593fb1aa104c64788d6d1b26355c01a84af18220bfc69b80ff026203940d182ef1a8123c66c98d570b12161c2718df322d2350469b82e105fe2ecc5d88481175d16862ee8d931aae0fbc2c484a909ea17c4478886d0f0220d42d088629157162c2c492611a9a34ec6cc8d69008a1d543a187511a6608f43358657115609148d486ed1ada1b745a148ab9a6617742e08d931aae3364021929110da1e044554d99a75e506c6a340f1840a170407844859b323af400184851c464bf496d80350e86072c9148e7d07ca381296dc7550e9607740e9819f2412482c8cb829f076e0ed42d785b1069e484c358801725b54bf66ad8d690e2a4e746b64e7d9e063bd438d8e869c471d0c0e58e230baa4744a038e7d241234ea73ec1d90ea21aac33e93f29c47388c3a181cb1ada3c0c77a871b1d0e067c8e883b69c471d0c0e591d11c0b388c38a87191ad238147424e239ab63bcc38b8e7d1c0b067c1db44859b323af43aa87430cd600d402285850ea2161c91484850dda388c97e8e311c0a1b746618cc8a5fb072c3a191d125fa195c7818e690dba0af463652fd9c4616142c38cc10a92331a711cef31c463bd473286570dba332a242c03524521d540ee919723fa082c14f85bf0b5e16c42eb82310492121497e8ef31c463bd46e18e991a1a3b6c32b804109722ea41538cdaa5fb07743aa829f0b0a161c2c5843125fa4bfc99f854926854cfe76a852b1dc94bfe66082a9173d4bf670c84411c55366675e80030b0e162c6908da31b32477c2208d8c9d7b000c9dd93a31a41330e2a48cc28007000c9dc8ebca46713549e84ebda466000c9fd8ebd25fa09bc6f046198c3217c297ec44b246549965fd92249d7b) (q (ReplayFast.packedGroup 6 0x44be2e09290a23f152c89747bd80aa1ef2889c75f26793b1e0f792ea94af13146e048d1a4a2295a2a6c54d11a1114e25b84529d7b171493b45a985d616a274ec5df26e939f606193088a63057c2984e4983de4ada71fc77923a1088609f82209ad708ec6b5489587d2225242fc3c310bd201e3b788069b8b13749bf417b82f6371271cc3af1c0b0edc0b2837e9b93131c1fd4dc18b960fea6dfc533086d36f6972825a825700d40954dbb8d9e4ca26d9c56d1b650c1635b83049b73022404291909b6b164499784589b6712446d74db18ed618749439336815f005c00780eb033602ba6d7c1670a8136ae3a787490d122bda692c1cd038a06a2029c05303bd0886110831e9a1b07d406381de99c3177c10b474da3521d32668c68105b932ae2c580cb03bd32360f981eb14d131ee63d8447087a447a63dd1150882444a5f5c9d1022e2aea591cb2317d62f240898a3097d7046c08a8a089647270c548811715492afe0f481ed1369295e8b58a6922d6144c65749c985960be2323c6470b7922763b7889c938b187c3af866091df02f431b84588eb707fc3ad48d7811209821f1c1f707c523460ad88cf83ce060240eced727f637f235ec243259d19ce33882ce8b431684a0e86730d7a362476d46bd8ce602fc35e85a1024213d42c481cb03a636243d681310352207420e8d0d0296272240ecd5b0046028440e841d1a192076021814b0812207403047a98296295a339c0bf0d7a16842c285890396074c2c385470ce613d43d681a90f4a15742a98ca68f4b16142c48587157e152456046738a8e1af42d0941d0396074c6ab8003021a06a40be85850b0e10743398d068d7b168420e85a1017e507496381310f4a341c0a586bd0f52325c764817b0e861d449fc8e3f0de51ea609885850b12161c20e87a91a0d1e96a0e92c70d7a04c464b84f5083a16142c485870f4a34043d4c14b14aa152452b47a58b0a16242c3852b0f27329c2ad8caa8d7b04c464b85890b0e162c76d8ecd09ea1074686814b14aa108c520445381ee114a31dd26507f516ae59185151649168605f83ff083e16940bdc5890b0e16ac6df863b1b7617140bd84a90f260fdc8f38db30b420fec40688770262149c6e692330d791e4e6e080bf09ea05ec254863b1b7617142d58dbf02422fac40483fb0b43009c098417b8c7636ec2d58dbf02f634942d086bd8876370a0bdc63b1b7616ac0bd45a18c7636ec2e280bf07fe107c09085850b0e162c074847d0ae6194c0b981310856009c1fd881110161eac3c285f10b42212c919811d01ee370231dc5ab1b7e02fc3a187510d7a34943c98dc3258e18ea3c9c6bd1a4a16ac6df8793006611046e447938b5636fc20e8ce1017e16242c3813102961e4c26c8dc109ea14ac52a47938e8616143a885870dd6168423746bd8b5636fc0e581d30132000c08686bd1b8606a420e817d19c2052c4e246bd8b5636fc05f87430ea2362431dd3b30dd61684269863b0f5116ae05f83eb02424fec6d58205192e3494001842b0d7a4ee46e485c10bfe1e4ca0784df09a637346e080f709ea19bc2d5848a8f274ee46e48c971a4a112c6dd46bd992e34940018dc30d7a36ec64b84491a491af60868dc30b0a072c0e98587192e34940d4817d083a3384339c14b228918ee27a8dc08b5303d433892730a4d168636d8dcc885710ac2bdc57b098e1324753457b896210ac25493d1098e3a52215c42b095216c424f85d3276615ec77a84bd1db515ee26784b71dd1120e00f86bc885712a491f40bf817e171446785bf282d02fe05f82cd8072461a05fc2cd0b16162493088cf085602fc46b442ba7464ee473e817b887e36fa05fc58b0b120b3493088cf07d202fc254817b1d8e2254405878502424a446d740bf939602fc166c17b083d02fe098817b1d8e0484339923707de1e941668039017d0b3609882cd18f617543d28673246e0fbc0bd8ec702420ff405fc8cf112a202440887ab07de1e4c763801f0b4216142c4857b0b0e162c0a58a49149a28fc52588d1023a120c27b80bf10c6056c0f3842b0c7616a2166c673246e04c425e8673246e162c2c4926102f63b1c166823f1b5d19ce2c485870ce50b361f786db07e60b34345858b0b1249843a187510dd604842fa858b18e6161c64d88ef02f63b1c090886d10e6218c407842b112a36fca0788ce91af16242c58e48919f16242c588ce8f2703dc07a8793246e1a1c92747a5895213242588db082f7106c0bd47938b12161c07780f7094e48da166c5890b0e19bc338923723ce493a0bdcdbd02f616b412292b082f71d0c3a8804f1b7a05ec92782cd1b6a04c42d28c7b0dda17b61788cec8bb303dc2588e3882f7013c6de804d03b21d44164817b063a0914116417b809e36f470281310b4a31ec1758dbd0b4a31ec2e18dbd0ce233443ec8887272504862ec85df0bba05ec763804f024204c2166c04f059904862ef85dd02f63b1c09085d91b7a091495885a50b6231ec17882f305d636d49c6924e8b4b09149bc417b8bba166c2ec92db02f608c411f85ed0262480c00f814b11ae0fec40887990b4a47bc70a45a58262043400f92030e8616243a88587001600ec00a820f00c216c42ea80d7094e1bac276924482f704842ee85df0bb205ec92785a51b7a47bc005813105d648a463d45a58bbe17740bd924f0b4a) (ReplayFast.packedGroup 6 0x25ac48d93f3a586258a932c2a9057e49944ab88fd0a42254a9f5c6ff26454fa629080e4a7bf08cc67693c7048617542eb93df08ee0ae415482bf057a25744c793c113214f7e1198ced278e0aa415f82bd27be3cb48cd89f527cf14845bc53df931e2414290898aa79f0b2c18253c18c3e1a4c9e08f6520be36348a14f2d8412090c3a78f2ca78f0ae415482bf247e082c905800b19da0d841ec8713125e193c4a089310baa175c19183810b6616b41ae88fb278e24dc90f84f117fe151c927893b122e056c0f0811302fe1ecc3ef82fb0d26250a9e3c1170d2a40fc32b9040a78b045c34a82faa783187c349914ca7671d043a786f2a75f106c28553ad80164eb29c9c13b05b9398e0178e62a71b0c44116537fa3820eda9bac44508ad4dbe043818d01694d169a2936f07a54cf61b8809125c93d8e7f380dd1ec547c68f88712a653068c096531d81120a628d5c1a509e13cb679691aaa613177c2f951bb8b5e16b47e98fdd08ba46748dd52fd83ee02ca975c23d047e3d2a389c71325b707540765291a462018a939c1fb23a14996327847c9def086c14987490eaa1d043a783af076e05940cc8ef7052d493e2b7847ca3e316bc2d692db0b5e4adc46b8089075602d2731c19f1cc604a28d5d2b7019203b41ad81c503ea4ff41904f2d8b6616bc3aa92b70192235c04480b503324a5c8bc835a9def493c1bf4d39834a02ca654d05f1eca177c6544ced8baa1b563a0874f0dd50b4611f8f2c852b450c82f8fe91eca08dc06e8d8c84670b44119829504d209cc13a874107c216bc3a785d50dda44ac8778fc5210a022412f82930daa49cc87346d584e609d47e283e1057a0afc30f86d5132203a412547138b5e16b43ab92c701da32ac06486508e231adc45346d985760adc58946d5857a0afc30f82b9128647c458b4295852a082413a827304d23f1484285af23550a5613a827324163f12119c2d122521754676874107c21d242d987570eaa453488682ef079a08cc9328bd504e2099415f82a907260ea47f2908f12ba34e45de8a9101120a4c0fa829502ca092c0ef837b020601c2119d10d079a1d3c3a086ed229a3bdc77c83e10c62099484791a920ba08cc58b8b1516261c4c38886d50db21cea676c2d122524a4467652b781920a62948c5af041209c41328fe5211e46ae94888d699db0b44894827124163f9236cc87f0cb50b462ea86d905a21d3c3a086ed0cae0f8467691ab24e749cc19e833b14d949ce0728349142546ae6348bd1068628e2676cced0e9e1d04376826904e609d432b83e10b5e43cc7d890730112097c149824b21ce0aec3118077137546863118c00a1cf31ac634869317a133b63a787410dda195c1f08ced047a414e5898b43069227a2676c26904e6195c83991a920a608dc74146d98baa0b443a787410dda0f8487382650db2499415e82bf055233b469c8293049646841d280771321468603b895c9a732d2c1d28b7e99db41ec84882ef19d91b6687382650e820f8436c9273047a34e48d4907a8db31d041f082bd05721b62873c74f0e821bb41f085b30b621d2489690f10dba08f4709820901ca0b9417890e7204203fc68982db044200640b6837d04ae466c63482a5174d466e15e82a916f9384e5a182bd162934e611b823d20a90b4670982d104e609d42d785d7048608248cd8d3925223f067e0843d1f7d466e134827304ea16bc8cd92b7087a3f0446b9080a33741fc46b8fbe9c270b4411885af0e82175c12182490412384c69c9291223a09c49328f851fa23c6c15f82a91b1944768d091189c27092412185d704620c8c2d787411c2609c41329265057e0aa488e88d71f0a3f446c68f1aa23b411c8458d8d1e69384e2eb82310b5e16fc88c919b1e9e46ac2ef9087050a384c88e52e7811202c296dc46d0ca14b1e0e181cf01d945268a19149087e3fa2948c5b10b5e1d243aa91e70112097c05a80b1052a05940759290a56f16bc2d6845d245e46ee32891bb08694a461bd9297061a493e08182daa3cf0df48ac816d016946ae46b922f23433f1c7a3c43f2241384e6c69181057e384a6c6c02100823bec6c680629a731d2422e8d3908693ca60fa81a685a30b4413982d10cae09d41348e83046e08fc7a38f291f024114016808923553d1e8d4920b1f113a0e3118b449d030bac7a34ccf88ba4752168c74105a2333c15c9264999f1d049328741057a493c93486d9962e0e9457342d1a47e17542eb85bf223244b4810802709a20fec404880b23021e148f382d120b2177c88e82a90be50b462eb9119247e408401385bf0baa44b426883fb101a21dc40487d91d063a04318821323420b7c873867105d603d416846a1804e1344338921685a3485c16882cf0d421b6435b8ccf0dfe229a939cb45073e2c4a8d0c5b10b5e1d248d491a106fa0c2c08382daa3cf08fc8f35265a4ca0e941cf83a9152a49a45e8526598020e8c1cb8ad324d231aa88ecefb19c23d3c023841b223946a62d785ad2351493e15e82bf248a0f940fd89430752245a922cb17075229da91fc035041548de0fa80eca3cf46dc7a7467381ea19ca465c0411012204440591810f321e1446551a9852608ac009825ea3431d241bc837b0526024412f4dad8526097216fc5b10b5a0c2c6d6801505bd461e068931c91cb0acc472516b83de4b9a71ec5c31c79))))) (q (q (q (ReplayFast.packedGroup 6 0x2d2a29d2911b4951468cc8144a89f0dd40ef544d8ac21c9aa25c10703bd51268ce9161a2c23eec7d9843d1f693d6e7b08f5b088a3c62a23c17102d21292935c143063d45ee8bd80de8bc317849355141a28e3f9421f9140a5c3041c99948918e8207ec1f280a9031a2242916c15b25c24cd27b1d41b0a8522460fd874124e603247b193548307060c0d981848dcb1a4c3af87b30f6a2244451922d0e4e1cc4372544582264fe2a21c8a326694b963ab875522f24a5c0ef92e502c2089400c533b8a8e1d6a2f2c1e30abe4cdc9fc885910ae03742f287b1267551068e086ac9b5b36b45784f638e921d543a0874f1ec60a5aa18c8990e3d36c62af8db0a7f3157c99b91d703091b9632b86e49def0adc4b34dad857e24c21d6c2b9057e245a14ad26123c60a62119c295075a36b4119874123a2071493992850e9e175412286ed063e3bdc97e841b0a161c4c07982bf2727331453693318a2e32ca97ec337057e50ea77bc74125f908ce77b8233052a0eb46d680770e9e1d042ea86ed048a00b44c6933d266246a69fc91a928854cc62d985b10e9e220418f933127260c6a9fcd44128624fe2a21c7132851510615e82bf278a25b4195895c9def0eb477b8daca87f0af415f8984a82750a49e2c2bd057e263a77bc0771ded01c60b48070a5d706941db4ef7848a263401493c500524b9c14c4dada36e0eb2389cfbd26821b6c13a8fb8875b0a5411987411dee0eb48e89273038a1c4c12587410e9e17543768dad25d6504ca1d821b282e50341a19437974e0a9c4dc5413857e0aa419b821b12ae25141a188fc866f504c19b88ff0656240219bc3370686256aa09c97501ca0ca44894dad8b5e16b43ab874f0526504c6d647138e260eb2676c941057e2d0a389c74124e6226c327928508f90eb6676824b0b5e16b43ab87410e9e1754376943f0e2607140fa83ad288250dc975941386d6504c12f544184360a4c5d692eaa87f263410d829323524fe49759431a8620aec1928972a86331a41958c08a5d751047dd826720f546a615e82bf12da25744c7832b1f7a1a4c4c84fbd9f7a09d48884ced8db21c4c0fe8ae10506035c1c087410e9e175c2ea86ed1c2650fc9758ced235250c413a8f0f1efe3ee47d98f831b1933b636c871303fa33b4a20c27504d23e2aa1fc2bd057227742908b109def0a543a08ef725fb474493992fca87b246447e8113128950eea1d80e5176e0cdc509543ba8760d0c1958a1ea87730641948a6ca8730afc15c89369def0a54119920b049616c42d785ad1dee1944236898d931a0af415f82a9129550dea1b9439278d50de15e82a9286d50e6a1c82a5067a2e9aa1cca39068631a2a1bd19b13ea0d0c5a552eba5d60ad4a1ac34b14714bae4f48349162533b688692eb19d950ce02a822ca86344347a590fd05a2363482a4e139c260ad415c8c68a85f095c1d7542d97520a9c4dd405f80be26e2a15c08b016150a64dc82bb18d10a569c68294a84f5094651495593d22d0c28c8b2e9137255415f82a9057224ba36cc6d911360af415f8934a78b0334058538d849246da9bfcccb0a4229ba570cae1057a0aa415c8adaa68b5094536931d9946147466251f182e20dfa8ddc521168533b65898b3d100e1dbc0f9880310ba16442ad8b4495c333b458982a515c13f6602c822a9ec701549c64f2d8162033498e4ca9964e0adc4cf47c38bbe3bec3e185f288c31da40f59344852b08cc2d785ad0e821d3c2eb85d5052a107c37584610ca232a41ec81b10062482c12191f099533cb41b04c4398c628e428b8c54852b32a411985d50e821d3ca1384690dd60a544b389b91ec6470449480b318853d8e4cf851f1221310e4dd80a70c461a4c7f442958bae107c1ff85d50e9e1d0437585af0b5a194414183230c620aeca14824318860f641a7875b26fe4f14a1591c10ad202cc21882950d261b6c6458cc10146108c7ec42958baa175c7b1829504ea46eaa15c547070250ac63880bd08b220ac4449249194a188c3ae8726a8570e0434a851f143e291405e8459105a1f7c17d82f702360b2c4e783ab14514f163ad87410c622f745098bb70b0602f422c81e9077e04dc41987b90a3e2f948e08569152a056c5f9537f8702017a621c2bb07fe1d0431893f918d2310c05e8459105a1f7c9e2937f18994f161c093c5147150a615b820b24162d0c578800d086a3a0c5a286932291509e2eb841f08c211f2a12d42514ce146c52754258a42147c64e52498d264922a11d041284309d47bc533d839e4cf414c405f80be332aa0dc17102ce0ed24aad41b127e0a8c4aa541b854e0adc570541792220a9c500540d92ce0a9c5aa533386da0b72998d33103aa4cca998c7570eaa1d3c0ef933106414fe65e893f78576259a9efcc63054a2e829e3cbd1054a2d529e0cba7140237562908ba0931b37544c682a512a94996290891099db0ad41518b7a8db31b6444d893e995308cc2ea85d70b5e16b49e38243041233b49ef83d923e2499465484690ca132a615c82a9057e0e042d785bf0e82193c9fb8ca927821d6c9fc91c10ad2266c49680b30862501e4d88621014e3f6e2118fdaa7f3245428f89a299530e049fb8741133218843ad8ca927f247042b489bd12564ff696189aea7f3268434c89bc995332a48a653f78e8223fc072895f0eb6147c4b091c10ad2) (ReplayFast.packedGroup 6 0x40b29a4c4971b5d126e24d8dae911f223c9a454b58436050c8d38687064152be10d94aea967086c1a9824a87ef0fdc1f98504a9630b241bd54af82860c848d3945587ee1a1c2de51cf8e8207ec1f280c9295a1d5c3aa9455267a002c00791cea95b0d3c97c888184362202a2ad2b700ee06c40449454a957063c05a54a9882a015c19054a7882a107aa52c4930a09528e24991a696ef2ddc1538b78a9432d2c153895ca50307cc1cc9280a93b0b2c9a854978c464a1aa0dd41b0a8951a619d80e4a8b3023412f47b78d221a4c505417f8f6e05fa954d2a9171a513634c80e4a74b1a648204947928e2262954c6930d222d3a93fc39f06922232838c5610d321c9a3f4c0a728b108ce5d187e90eba1a4c8b9885f1511055e0ab8479046525163ae869128990bee28f898482af055c23a823282af08cc32282fb20e2055c152894482af055c17d895d20e30bec0ab82330c8a2ddc4a59071054a24c44ac507183da26443a0874f074a1d84311855b0b22215c4448119274a263c34586ea96ef262c4a6c2a512a5252e47e82a5120924c63b781eb0ab649fc95942fb82ae08cc32282fb057622961538b4a85f7055c11986430c8a0aec15389f516f22dc45bf80bd03d21d2431883a50ec224c4311855b150a447c2c88b7710aa215c0b388291112115c39384210d32150c2b68b7282af0bec4a5815701ca08cc23a8157114a23fc290896482af08cc17d894b114a055c23a89130e822afc4da894d260a45cc1c0898125ae26f24a6c9b512262afc49580a715b626f20abc23308ea055a48ec91d10bf029c089925482af055c1e088a505f608cc32187410c622534483890f0b061d9c56c88f922e607dc481891523a2046437f834f1132217c4334ad98ece079c2ae859110ae222408c8914929b229417d82330c861d044a6930503ee0e048e8834f0a42265c4b889b70b061adc3ae862328612536452894c93ef0dac12e494d8a42249c0538113288a26da4a3c6b726e1217e35b890082af229411986450c8625342c188fd05f61d04318894513ee4aa442f91ff128e0d541c083bf12ae1adc56c91731292055c4ac4ad984660bec452864511fa27dc9548ad910be0d544ab858d293a251256cc2330c8a251c4a285b10b5e1d0413a8267014e24648b9825d12920b64165866720e127de32289530a42252c4ab48c782265112452c2a704660bec32288a5118e252c50148c7854e08cc32288a513de0bec118810f118b11d44ff41578dfe1d743498623292d043e321864513ee231446387410c6207c43b38157021e27020abd30522e60e044f992d71409043e0f880bd01460e8c2ae8db50b22215c42d87b10f3e055c08780de914b0a9c17d823315b2229423a864512962e8a452cad9054e08cc32288a508ea2d4a452cad9054e08cc17d86450e825284982917303ee0e048e8834f08ea1fa61a18b5f16d2527c09b83050fd22e9431186ff114a1d74a3454a195b20a9c051949d84661914a4e549f96be0b2c5b4549da93a11d4544549d8226511423a8ba4a88b0e8c3ae869324ab188c2b281830f6e1c9a56cc1e9054e0bec119852115b24954a22894b01c92b663228741260a45cc0fb838115b24d3c96b8b6ca88b07a4153809f15b62b6292ac64512962a3256dc11327f12b66322894b175504663b383a50c461a4c2ad8726821f010c0c2810f02321dfc3c88cfe93ab04dc92a494b8e821d3c1aa86f2926307a408980a127f10bee119864505f624be498892f056a0a8c4a5492f926224bc152893492630adc15d82a715b51ece0a1832085f708cc3228475126219143a089d5056e0a8c47e8953067e07b417d8919260a45cc1c0894925ae256217dc1ed0e821d3c1d18113014e15740c287b30f621f7c42b82fb0b221a2c3b3944493ab19143a089d5260a45cc1c0949d15b224f41538ade93ab527c49e89d51285527e1538adf13aa2b929fcc3a727f124c649882b705462512498c931054e2b5aa22c6eb12ad27561d289d511f6245c0f68113014e4fe24eac3a5054e07c44ea8a730146511256cc58d15b223ec499947d25ad2b6615381f125ae2b62a4ecae5054e250a943c7670d264a1aa44c6b72911526e50082a313d1526615c82a913a9524e1d19492a50f157c99b83a7250d525e945871ea92b0ae415f88faa9271a4c6d85483a90629f2a48cb45056e26eaa47d491291e2a52a48c113022a2f92a47c1171571523628c8938914f1adc1df87410c6245cc6188cc705961bfc3ae88a70609522e93481f70702017aa18c7410c6245cc4be89b70dfe4dc43499430a9131bfc9b89430a7cb0efc9f2548785520afc4a2548586a21bb2a41c2b71251520615b89b2a8ff0afc49e547d83da07a449e4ced857233b2a3dcb430a3e2c9aa3cc521156d51de28b8b30a79f51dc1538b61279e2daaa3bc97312fe4f3e09b93cea8eb2d0c15b89b89def3bdc6d6547393660a9c5d0547192520a9c545546f85520afc4ab546d85520afc4a3546b857e0aa44a954698d261c7a5f5c11317d5519e0e18540a8cb1484631546394720aec488546186920cbc60c5351a6a20d92119c62b0465517e2908904a54b079c1c892a4a5031574940545d8ede4a02447c889111d153e2a78c5aa8b7223497d9334a8b3044c0c15457a8ae0aa415e89f4a8af28e41528a009923145c6485455a6aa)) (q (ReplayFast.packedGroup 6 0x47fc1c088070eb602cc2a38569086220ac1df81370f761d7445d47bb93762b4c6458cc1017a07a42c187bb0fd122ee349885f12522acc56280a31123188c7ed482b953614c460d480782ae52dca47812d24921ab4820920928411ee63228acb198e26cc39dc11307461d74349809f24a916ee22c864529060e8c42485318eba16ea22cc2b901e6055c3a0845924e614c4415864d0e82192c44881b1083611dc28c8dbb165914c63a0845924e614c41ae870180ee055c39d453188b203cc23b87410c9607ec1f283810c8a4b7415c8aef0eca16ec5a0445988b252b43b282bf01e6193c3a086310e0245cc3dc91c10a3e1d6c4b7897b1326151c2b583bf0d6e14c23dcc74124d20e043b2899712e225944db85830d6e187ca18470188b252b407987010f720efc35b91ff070219143b282bf0c92193c318851f0eb618ac2a380b3100e246c4908923125a160c2b486210d26249439386fd251514c6298899c900f0afc403895f12d625842b493f2900f0afc08988070ad210c445a9407133522d63b285ba900f268c09686ad0c3e1a4c82047b9a3fe0e0415f895b0eca25dc349891c8e031d9415f8965124e0e8c4db85bb8d26217a22cc2bf057203cc3228157116a51fc910928506ba0afc15c851f0a321c04a518938866300c48d140f38c8a055c22c87b914da03cc51c82b513d21914324864d0e9e16ec50f83310a2a296450981f30ece16343a483972502201ca1289cf100636cc42e8a6f26b629822ddd4af119d03ce32284590f7229b407988bb0b761d0493988c300ee0d7428d8a4f2946233e28a8a5891871d04939832303f60f943228a130ece032432686310362230c4e7889122e64634a568a6f145229649f58a1e91871d9c0f3855d0b22215c444811914dd1ee622c86450c9219340ab874f0f7214846348e1311865184072876f072e201c401885d03da16442ad8cca918752bc99848c1918209cc132907a918341cc13490f08fcf45b47c447b988b203cc322874124e614843dc807706ba106c6dd93308f7303cc29080e50e8207ec1f2838108b219140d880991996124e0f692d515b61bfc5689173186d1166079815705720af422c849313d61ee451d4493857a124c22c874f02ae193432488bb0c8a384c3f38c6d296e187c63681ed0e920d6c5d680e50a3a0e94627911f21e2317c29683b68fcf52bc28b8c5689271924079874124e622ec22c849306ba01dc0d88ccf03f60f941c0832301ca07b43b580c90b7620bc4608137118645cc8c691cf0426233c3f3885d0b22145c2ad8cb6919f4d6418082cb1855230e1c081ed0e922b5428e861f223e2aec56384972835230660e8a9d25aa45cc37f8c04905f07b42ae92a10fd1124e3a082b90c96147428b8b2929462cc222cc459105e2eb40ab8645117603cc06482bd08b2148441782b913ba01dc2dd94b7147a187c1ad8a0929260e944e190f103ea4634249482f88b203cc0ab874124e620ae1ae87b980ee1cee90481b08bcb15742c7c1e70b22216442b87e50f620c1c0dc88ce8a5b15b49a44459857a0ae407988bb0c9219340ab874f0a4211644ee94af0927145451944598e82192c28d851513c2528c4f140f38c8a1d0422c80f3092650a48e881f715a226e404f8a6d03e2039456d8cca892703cc22c88bb0c8a1d043a7852112220aec51c91d1038a163428a9425298e2962079c45911761d043a782bf09264f148e881c51226163428e89a1298e03ca249c2bf057a11643a08521120a47440fb88f911fe524c48a44598c8a1d04191858f08b250a44dc8a6d01ca124c56883a30226179466544938796522a22cc58f0c8a49943b3858f118222ec2c6857d0c8a193c318874f03e2148450f8a45077e1adc05e8515284a2964a52849307fe142422c8db5026a0734419882f0a8e1ee439d91cb0a5a29822c7c8bb0b1a193c3a487410c621d3c15f876b0b1e4f14489899903da03cc28e89a10926529428483ff039a07141f2882b0b22151c8e589af26b626f2415c38110aa215c414888908aa10842a289af249a26f22c7c2bf057a517c3b582bf11820c8c45d864f0e8218c43a7852111fe2404483851b0a2a24244858493294a14241ff8135039a07141f28381118623840db858f08b220ac44489150d26444a470c5910a8e472c486935b1229230e3a487410c621d3c42c88550fca20a4182845505920b2c2108689120615143459173121a245498088f89183230432294ad28262304a56864511861484a3148c3857a0afca2f48c18c8a23044618911056e27a2461c6450a4232a2460c64519521484a4a48bb918622ec0ab922107e20fcc03b841e917719140ab92211182191445d48c191ee0afc46048bb9176148446c48bb857e148445948b7916e23b415d88ba916f0af415f88b6918719140ab9221118623dc15c88e09187191429088d90572230a6d6cdad05723bda1d6c3ad290532a667694749093524415c82bf12851c06a1c8ca887a707941cc83d2893715ac24d46518b6e16e432845318b0614c43808848a9831d243a782d529820c82a63c4930a1153162ae8590a98708bc125518d8eae1d5407680ab031a02a48c654c1839a0dfaa5fc40b0a0905fe0ad817f266952f62b48598a977183460854b9a29e469a424c84910d552de30186288c970d3c93946478c96191a81ad035095a) (ReplayFast.packedGroup 6 0x3cc02f853108ea5032298c3bf08ea14c224dc157093514c60798531054e26ec349875d077e47fc1c0805f0e82201c0b9917323821c4417d897f0d5a093c6fd480781e626ec349875d00be217ca38453180be03cc1df853108ea2d52298c3bf01e6017c3a0847523fe0e045d4851f171614c48e09470877f201c1df852108f20a9c151893d0c86265c2c1815711722bdc4db875d0e8218c44b28343074a1a4c38089710d6e20ac8b9897d05964dc4417c7dd05ed20ae4b28693074a1d7442f89268e031d041a787011055201e29083bf054603cc02f81570e8251cca5b8b3d03f6192c1f28c1507022fe44179173100e0bec618824f268637da417c0f3198e1a4c3ae885f159520ae8e883e10f7707dc1da4711854e0f043a08631281a24a44dd889b068607dc8b991d112fe0d3c37f93cf0e2225ca39dc099258d1c063a0874f069e0b548e881c506390efe02f80f3077e1c046ea86430e8249cc19186310a422e945448b8316a61d748b9858316d20ef437f873b16be527c4ea473b82ae0efc3a0864b04191c063a083bf03f60f941c0805f0a422e942988b52877f03cc02f81570e921d0431883bf0e021cec6ea86430a42238c5d28a8917062d7c57b875d22e649a42c186b70a5a2da45a9838127ca2e6239dc52112a62e9439d8b528e03055c6ea852111c62bdc28c94a317250efe02f83be8b7709a47c943bf8a3e08ce2908b8881e7017c07982a90572194c0ab87490e8218c4a5b823315c6466c5d581fb07ca187c3af838101ca16ec5d18701077e2a342b287e9297a1ed4a218b9c8e03039402f8bab02ae2e3495486ad022e47f482045bba4e603943258b6303f60f941c0832317561d7c28e8b8d0b7620bc54645bb8ebe45cc5b686ff26462e5c6d98b9d249a45c499642338466017c23b80f28937424413392091fd10bee306825c8467017c15482bd27ce03cc15482b90e8207ec1f283810a422b7c5d2864b04662d4a079d46f05520afc329898d0a4251aca4391ff0702256428f875b129e15bc45a891880bf1914079805f05f6126c51c8a67057611dc488449b85f6017c07982bd057e28dc23b890488b3318c15d89b285f7116423b845902ae1914a5b82fb00be1d04a14849b057626ec0f5927f10061ed41cf851f133e470405989290aca029c0c0862302b63f8c2b489ac8937191402f82fb02ae1164a5b849b18d61d048e08aa901660ea40538623076e3f1a24dc64505f6017ca1484618a3e313222cc2fb00be03cc3228157198a23cc6638c6324420e7c15d82b5069226cc59e942500ee146465694a3182a1184109835b04950efe3a091c085f7116417d815701e6017c15c82bd08ee07d4064864f0e9231944758b111882319c3b292210c3e126c2968c5b0dfa154421188e90c9e31042c188eb03ea03243188099015602a49728c07077e1adc4338823089d126e632851f18950bee22c82bf057a017c07987411316470402f82bd057e0bec9e24459857a0ae402f80f302ae116423b8645296e1d3c55388eb1622319c1d492210c3e31945e783b7068614648788c53296a0d6a22cc1570c8a52dc15f82bd00be1d3c9e286d9116e264448f92210c3e0ea44ae83b7068643c428c835b296a261a02fc1570e8211640fb91d10e021d0422c805f01e6055c24d82bf0b764704487449b8e8207dc8e8832324d20e048b986450c9e1d2431888d914da29145338911142629bc51492210b060adc3ae86ff13d252b450f86b727ca4c8c530849b14b116ee3a0845924d20e048b9805f0c9e18c415f94951226241c48a8903295a1d942c1861f0f6e1bfc48089470e3d116622c81570e821c0493944598c8a116402f891101e6299c32789cf013e055c32494b714de16ec4e78911013e29143ad80b30ad2188c53084311fb516ee5368a1314de1a4c0ab89cf149e04b4356811b24123de222cc05f01e6055c15f890f23fe0e04327890711f21914a5b89150c3e11643ad85692586243222cc91311fe245434988f9121204b4356811b2081017e32280f308b216ec66291ff03fe017c32280f308ee3312380d209271a06c202fc3810796017a2ddc0f308b216ec380847701921d0493480e503ee47441919173057218c459f88f5199230cca56875f0dfe305c9918caf00ee4632380c74101ca055c32294b722e60afc4da8ced137a2604a56861f12ea0b2c8e089a10d5a045c34c90eb265641022ddc5bb08ee16ec22c82b901e61c0459f45bb857e11640798157136a47fc1c0892b01ca044c32789990c8a52dc4de861f0b761d6c2b493fc8b7726f407289a1025a1ab49d2445981e611642dd882b112211dc3a092690c8a30048b98bc30dfe0ef43ae864f17ba160c3a486310f76259c5db81e9017a1adc09b8869106207040af8bf30ad64bcc7b1489181e611642dd882b08ee11642dd87410c8a055ca5b80f3105649a48e086ad2492147c3ad899f194a069405186231fd120ae322864f02ae32142c18807182a52b410648078e822fe40fb91d1064604dc45347b9814e51122ddc5bb08ee03cc2dd864508b22fe4565874103f60f941c08531198d16ee2dd845901e619143dc88070eb602cc2b48a950c9e1924218864508b2055ca5b896717ba30045f9809f1121201e28f8be48f7752b477b47b98c8a2fe22ddc5bb295a116407986450c92193c0ab94b70f72))) (q (q (ReplayFast.packedGroup 6 0x2a863b5876118d52a768618fa5087e433a54dc01f1b911ef608187bc933b06844ce4a578042295a296c7030a592a5e367926a8bd717ac7ec43f187e6463a1e9c3f107a525c636f86e321bd20f64b88c9e82bf20f40af49a7934e131426390108b53403c86e909b0b524382544c60b086128a636d8a2894c32cfc596851913cd22be457925b098e12b481b49e393c6327252cc1cd0a8128a62e5802709a249b43514a019402404426590029403133c26690c693e7032407649e393c6293c4f8c50f14b1278e28e8c9092ef25dc63249d58ed64a5433049cd89a6272a4e4c9c913d614544f149c98a4251da4bac97507ad270e95e8975a53e25d24e0c047244526e614289b2936f404c80d84b9202926ce11d8d8c935b26b426884bb221126b687f84bd21ed269e86384c92005267601784d724f1266e803900b0876400a232c00f1a4d021e04380b4816f119405b4999804e134490b49938292515a4c3c04300824132479c68711e526060a48ffa8f5f418c13790b884d709ac8a8906a83cb07943d748bba65e4c1a3d7c8bb0f5d25f681984b920510f5e3b683d692ef314c28c8a3692eb1db433049719926145c528495b907a49440afc15f14990fc61f983f1083d079645d81eb03ca27324abc10b09d925464128856929f02942bb48c382d6230a24bc4970af1252e3ef89c8928f156c2c848978c1611742184305860a06e41b341099f96042444b844d089244c24a2c56b253124a628a8986871b0e341c78aac924b15ac966491d8f5621d20c2c1130309241e3b7928091ef45ec2c848f5881636ea479c10b094923b647688f3131e0d0c48248f386760cf448948ed81ca25741a488fe91d71d846da48e98d261a544d142b3856623a44a842b391d60acc1578c5491d72dd41638b9491d3261c15889a691c7233c5d18517172d233e2908519172522ce08084e682db1d5c3aa874f0642077c99987570eaa040ca25407182da01c242fc249048a0c7a2c7c58f0f1a33222c7c78d1985124e9c98493119e299a249c5210a3232b2230c58f09261184467885e8927163c24993311165163e2c7846110be145451982b113f51186290851908c1163e24988b30a2e163a470c5e30829236621f902c918f187488f48c391861512462c61d25a5230e2a184990af1016e063805a917707cc0f381ed138522e62768572916f005c16e48b5838a4b6a459ca6d14760ac450148919412270c1d38a3c90bf299c51b82b113fd1fd61c1839907362a8a3d7ca3703c22a9a2c7cb970562315a230c46117250f4e90f85e3083d06161cc83d3152e06121c3c58f152a0e1c5e1458f87320e0c55040f38eae1d243aa874101e5126e30584348927331463282b11745118665682b118a50f06043808503bd0bee3ab875505f651648d643bf8016003406a436d820e0db416b4287810e52aa09bc60d04bd043e04881de81e717a411740df83ce4fe202fc05f01e6043c06f94992935037e06f847701e6017c087813714da0aa450141378e82037c079805f021e515c32581fb07ca0e04318813722e60a1c50089ef140a27fc4f989f10eca1a4c30f857d29110a1e1e082a9143e284c5338a6f14521adc165857d0ece093c37f9350826f043c3a080df01e6017ca2b864b03f60f941c09273064604dc50089ef140a27fc13fd493138104de1548a1f14ce29bc09b89ce82bf145452441378ab6188c3b081e7266e029c96a88570e621f2413f82850b1d03ce0ab820d021e126c15280f300be1d0409b8c69278e057c14391c128c90a1e2308c6882bf31ac1d28c690eba439c42f8aa8826f043c24d83c101e6037c3a487410c6207ec93983e50c960c8c1c0849322e622443d783bf198a332c60c8c3701ca15f40f687610dfe04dc165824f26460d9465987f10fea36cc3f28cbf0602057c14381c09123043c07987af077e4c723d7c47701bd124e3a080df03f60f941c08157021e52dc24d80f31122332c56880e5022622cc3d78cc525be124a3d7c5650fd252f43d78cbf105211c473e8c8891670394665812d0d5a328c90486992845224606f8477077d20ae27484f10cf61aaa380c34315cd126e02f810f01e6055ca5b870115162e9c3a08ba90c4620ac1df917305f62d543499441093520ae3118b7b03d60e7c93f87fd111225145c5852123824f7a380c0f300be043c5d480f300be043c5d380a7118e2d52087c47901bf043c06f82a7055224440ab88b315ee0a8c47d891300be14c438088f9105611d44874701922a1d7432189070b060f043a0863122e64c14481838111fe1c0437f824f12021adca4e482b81be043c153891315b223fa087c05f01be280c47e82bf1402231447e8531056e0afc500810f13dd14c64a582a7057627d206fc05f01e620ac298943708ea017c415853101be0a9c0799437112226f2453d17126d122464da8761157e1d042ad86230b22215c4448891125645cc982898107024da2448c9b5157e029c56d80e481bf017c079882b0a6250dc4ab847500be2e8c02f8bab0ec2190c5c281e9263e18c42ad8623014616446da885710b60ffc412879f08a2037c1fc886980ba107a415c98d0e2220ac15382a50a4211d44c5482b8e2220ac290895308ea2632415c98d057620ac23a8b789057148438848078a422dda388c71112ae0aec5be4711854e0a944c74531877e) (ReplayFast.packedGroup 6 0x15944e3415388f2293c30f809d138e0ea43af82790f961f24450887b0aca4aea09cc0410233171466d40db88e611ec51f8a4d110a4ab499b40d1826a04e49f881de813b07dc529811914a21dd4505934f23a2474c8b9926913c20c8c50d8a2507020b2c37f80db13f2027415b82b91212293c23a92ab149a0934311855b0ec2229a04eca53023229440fb934f13c21dd48e8832323a6286c8b98a2524d20e0450582cb01b627e437f83c3049e0934128825302aa28fc1458367265a06ec0dc81b302a60574525858706ca242404e8a4f0c8a464414d80d1045a16b4106409d8b060b2c469875f0c3e18dc5ce921910fa220c43c809d0fbe1f94418937105ee0c0447786b90d761a5c4e0436581924adc8c881df0c9a50ca145ca53023229440fb934f13c21dd48e8832323a6286c8b98a2524d20e0450582cb01b627e4127824d02aa28fc3f9887f0516293c31b89c4851704645288a0b0eea45cc51281f723a6286c16591d106461fc43f28f3f1492294c9a789e124d20e0406d89f90c8a464414d81d522ea019a127ca53023229440fb877523a6286c8b98a2524d20e0450582cb0dfe0d943f987cb0c4609e206dc6ff0546085412780db06ca1cdc3f987d5051504663698a5314161ab43db83a50232286c1448a2507564c14527861f0c5644b208cc11914a6282c1d287b70da61ab43ae81f707be474494283ab0ef229345128a4f0afa0ef437f861f0e3e2284444887f060a2784a5689f90c720aa4435865d0dae42ba182c341057242ba08cca5314160e943db86d30d5a0d3c4f0830507560f6c51286ff071e293c3e882b7054624244fc847525562934126855b0232188c44c87ed25a24b4a3e8d2cf0416482c8709271001a3ea4137825b20d90e3e15c861f259e4382182d30521760ae45274289871e0c120dec7751f95036e1c986ff049e036c0dd81bd06d24d4c183410f84b6023408740db8726093c37f82890fa61f443f287ef01b60c1a4dbc3510d8a1bca4d6c9ad136d37be7f286dd1fd13776a2881de87ef0fdc28481df02024d8a6e1c34728693576536834518d1229e45383649ab718843118ca49a8718843118cca977f36ec2f58a9692071dc41a986f28fb72bdc33542179aba085a3ecc7d91d3e1f6c6db8d43078a48bc2228e8c8fb71f6474f8e0d04d237723ecce0d0fb21f6c1328ddc8fb335bc73742cfa06a131c2589136843307ac0f7890e80f7177c17f82390bea21b48c087d904320014167404792060b3474c8131004e011409085c507d20fec404880d10ee011c6e18abf1dea2efc7098e65048601ec76693fb277237bc0788ef280f710fc21e8d5b23d23bca023c2cd1d321d540ee85870b16084c023807b08663b3421f843d0106356c7798e231bdd240e09882cd1d3212a426284bb1db63bd2023c2cd1d3204c4013890307d2080c3bf8ed1008e3ada76dd3d11db541069cb80649383080c4e04ab381ba2aca81cc5850b1603a423e503389ea4e3a722c5cd1db9240e07b80f512052efe338866f120739149ff8eda92031d8c15e861f177e2aea417c90112060b2c47f430586560b2c37f8693060a20ba80dc7790cd50c163f087ed0609252e4a587f0a02b059c0fc856b03553b9e36185048d4f1a9c35285bc8d5319ec26c86a882df05bc7734ccf8052333a809c6c30eea1bca7edc5b90d5d3f660fd83de9f970d441f14f7982e21c2c1bd48419dc612ec7504185867606121fac3f50b9a210277fc4c91b393bde01b83fc9dcf05ac00c4eb3801a3bfa200c17108011c0e38187070b79349e2e58d269cfb187475040ad806202b26fbc4c11d2d32ce6488cb31bed210630385bc897312e46768837108237da216c5830afe020c300842c9c7b160c2bf85810afa329c2058c7c9c270bc471e4dfb8ee22e5a438c84310e137de2c0857d1dcd37560b980b29b9306849744d8d901a210c64f4d1d89ae3472693c4b91a4d352694683fa9a4f0fec9468ced8afe16043378486999f022c00c4cbf8b0215f40a584b10a4a322441a883e996f13ec6444cb39086206264fc14b0a49324e00f8041277d32462c185812751322e4218524991315fc2c080f709113216021840498bf1b8c2fc428f81860a3a62ac1f328b930de1e386c50eb12f5e15d8bd6986702547594c318d861bb2615d155045d1bee1b986fa98431a0416c4c1da07240b421d90308d231a44a264c1ba1b243342228fa298331a0c33f8758982f3b648ce8c15819a4642602c6790cee1d625f9c1e30752027c0c04bdb8baa1aba5ebc1ef073e0f525e1c125024e497a360c0c3251d12062c485870b162f645ed848117ad1afe36086bf0b792efe399871e973b18dc3304b978d861baa1ebc2c707ad10be3ba927280d310bc23340678d86142a000c0690002019a5cac5cb109a19c49334b938c6e2aea5c2c5e70eb12e0e3b9859896eb07bc4e147d783de0f52147c63d260e1f5c1474b6da57203824c2c98505762db24c2cb7513092dee5bd8397070a2efa5bdcc2117912dd615e899e96db50fc6264b6996d22f4415f895c96d30af49fb4a019402430486d84d120152d8e2d68d4896bf078c1d4809f24592cc6307843095cf18143134ad98e921cf43354ac7a972206a562c73d0e8e1baa3ebc8310fad2afe2d0804495771db497183d09567010c32b85c1047e514a551c1bb08ad)) (q (ReplayFast.packedGroup 6 0x11ce29988f288bf43847d4826f20d911562ef932088a33bf49c74409859a112c13a9096853b135414e43bda46217d200ec01d15650e3e3078537086d0da6619815508650d9e64588188613023c22f84328603136c4e5400789ea17741f586db095e19bc1808007000a102440c8781102a21dc43688650c321a6a183c285042d0c0633785dd0b8e13d436d848b106e20d43c288aa853b19ec145c533094907f610d829e83c7155491641b98b5e3f6a0dac4df0d5906ce54787f5071a2a7a0c1c3c5078636a20b8c2851df505662998dc4826b04d451d81590576244a0acca7103fa29a42ad813514760e7c0fe8a69026a28ec06481e3053e315415a92ef13d504d653881fd14d2078c1e488db0516244c06481fb053e464409a81590dee1bfc37e8a2b14c6095c2c3817103be060c99b89d0830701540fd80c907920eac1ef837b0622040c1ae8145048e2f140d8415983c603248c8824d01ca0a7c0fd8a7114d20e9499b89d10306227c44c87e50fda4b5410981b503660da451583ab22e60f7c3a1915706464a5c16483150602288209ac28b122607f45348a7110b2215c3f2888902b2274409a818381ca29c43b083a50c46156c39141358dee1bfc5158165075652c409a415990ae222442a87ed10b21f940f1828b122603248c8824d01ca29c40fe8a690ec2157c0ac83a71456188c99a872314c605c40c1813583c6032414f821303f60f2439886fd14c6161c0ef81350612288497c831113d649cc15c877914d9060e53881e30516244c06480e5074e07f4534855f10ae1ec414f81fb0ec20f2414e87310dfa298c2c381df0372029c0c141b9826a215c44488590fca084c17182eb060e444c5108a6d062206e214ec3a711121ec4391872104ea0bac0c1428b83fa29a40f88a71057e0adc53689eb0516274498283ab07024b5c515428b94e205cc99b91d714e227441d4855f01ae4874a56877903c61534952818314c628ac8df80e50236294414e828b0da20d966be92708517161c2af81e307923064145429d8abe1244145c40108424cdc4a8917683fb07f448982bf08ea29b20fec47b14da07f48ff828a83fb07f4145c2bd147507f6538847514da1d7c07281e3250a461c3bd83810192464414f81fd0b0a0f2415c89eb295a091c51081b108e236e4523919d0df6160c31b87590d660a2c1d581a5259a28ac9f28a6285170e0453889d1076a1194961837114c6077c2a285010289078e1b3836514760a741c0828b14d2191453687410c62078c1d58a711456017c3af86ff0c3e271443d88890e3e1a448e08a5083c7193c5238913017a1914536863113a2078c02f921b14e21d7c72b4365853a0e043228a6d0c9e291c318876d06ce244c16381ef017a036c3eb8365100620c49ba4367851611dc53443058b62189214ec28b14d21914536864f148e0a7451d830514e10d9616389c2860b1d24318805f073e187c18289d123f627144e18a63110606dc492883125e50c1630f839f25810a7614591ff14d10a2e538828b0ab60a72145ca7100be1914536864f148e1dac2c685830e9218c41c0828b1476271430f888310f221ec42e883111124cdc92689d114c60eac515936926e2151c2ac92cd1b5e2944210849108aa13e452d429d94e2017c3228a6d0e8218c414e83038c3a275214ec1e703e627449348a3a851719145368631191a270c32282798c4229b2129c5d10c59094626f85d307f9093e2818414830307d40d5415f8b9a084206dc0bd26d903461b0831e813b10f43f5404d809a242406889e1056e02744e3809f02be2934529855f016615e47d140d181b6293c0688a510eea0d549a781c7030227e493892931dba1734378418182be293404e89c7009a242405d82a7117a294a0afc0db08ea293a06dc09d138e036c5268a0b074607fc0268909057e02744e3809f01a229443ba929b0f9a16642a38aaa81b70134484809d01b6271a0aec0bd103d036e2ae92af0746282a068c04d013a02cc0688a4f009a242415f809d138e027c98140d188ea0134484809d138e078c04f8a4d01a2216c3cf80db13f219142ae88570f624a9451288250ece1de40af92710c2e11ac2278451147e305c1fc80bd084623dc525805d080246fc27e841e81b70a9c05d80e081a31d9ca6240718ef20f82026c1fb009a01c412680c923221d048e892b704860602026c9f9009a294452986ad0f6e11e45298a4f0c3e0aa431590e0809b294c068935713c2282c04e89c7074e01c412683c30c3e0ae4217835102ba22843e582810132036c4fc80c9256e06c4026829c82bb286c19189e10572187c3af8a0b013a271c1d3815d00e209340fd83c326d21c8c99a8a250e621bdc525858702e20dfc164836513f2085418187e30f924a6a06dc6390572228443f89c480e307ec03891d301b506e63bc927281b729443568a530f6e282c0fd809d138e036c8e892850ef22934a498a4e81b706e44fc8a5300e202744e3834f13c20a8c1c780db149d06e6529807103f652b450591d313c2294435687b7030247441828779149d06069c68153a41606c2068c479149d01c6529815d08f2293c3af8a1b03f602744e383c311aa0ea430f815305720aa44f089f926ae0324528805f14161adc19582890d260a7c51282130dca1c9c44f87e5060e06d40dc80d1030201c439d415d813a) (q (ReplayFast.packedGroup 6 0x8fc098810d170a13ac3c88abf230205c241dce9527fe38ea229c43b0f5218246f082051c22077494985b90b0a16242c384791ce6129c74a852b08a63a9c55f82851732156c5cf445387da011409085fb0b8619bc3df883b08a604c23d4c7430f51348622384411d211ea62d785b90fb51e963d28d6908863b523d2c44d08823542272c5b50b0e162ca0a91df086640a4009940f23de13943d2844d1a9a35b46ab85c7000e01123d2c5471ad2000c08684ea89cb40a42a381cb03a613940d487a91b463b946b48ec109ea05f43d247a98a8e074c0e581a90b0a16242268d4d1a42355c20e84f519b2408c3d45029a0523a8c2268d46a053111c2248d68a04715743d24fdd8ab622720c2c7630aca02840c248ad8ab63152455c8ab13f214845c648ab8a36147450142c1915a22ac594851d13d50abe15782c115bd29062f58dba909f213c52385151481213e28b884e99f306648d1452589ea052c07b8525107e1e0441a8cf89fb7175c8fe448b81ee12ec2454ed99db204f42834bf18ab615445f84fcb889a43127d0c1f101c12fce3d88bf296bf0e0496b48d18ab62fb224cc499024a13a241ec95b11a220f2029c05700a515562aa8b5e9f1b1d7c349833d0e3e4bec9f14efd857a270a309cbf50351025604a861304bd3bd605e82bb03de028c96c842301c21cb4986879a9de718dc15e86211385252e4a5932c9db71d8c311839f28b53b662828dbb0d8e0b6a246c0f709193b463b893a3280a1bb4335415b8aa218dc0ad454d83ce1532376c74f0e821bb216fc24305be083a2fcc5690b32071405245f78ab60c0a2cdc5f90b3617da5c2c01f277d1b8632c86e10bf123862f18b84802300444704a2b802228aa524c01114913b36008931a89f3004427c46a780221a9a667c011199d1c0e00887028fb700443ed416f802205ba5e1c01117852f160088bc497eb00445fa46bf80221afa473c01111cd191e00886469b5700446d54eb780224d8a74fc01123893a66008922095ef004457b4a198022286260ac01122f118be008862e8033004400c45bd802216f2544d46f286d0da68ce836915123052746c8f101c939be361937c94630744518460d8752183260bc4c1182d1fd61e587f49b3705a46cd4a5b8eea296a127c5e7049d08660f9821887af07bc1eb4aa18ede2a82732c0890df536c6008925e8c1b029c92a418583d6061217dc60d05f52b6e0f08ada871b0ea46d8438387060e3214ac155052923963b588e49caf029c7c64e238eee470237cc6f90b2125a60fb896897af1d8c5eb4e0d8abe2fb24e3c547138d37162ae8bec8e5307e42b781a88e4f2a8c37886c506ad1c9639387290e4936a61d593888fe31fc495b4d9b85a60dfa49cc9411272145449e4c8d86f60ddc3088c108b57199c3348c048a2314442d54c7b804e31ea645c02701ee31ee9f783fa982f131425791348957130425f84ab22710e561ca8bd4957b15e429f4399982e0e6c1cc8abc982f2f9c1d08a9290d73e8485e844b21a10b0e161886a91cb07c44724bb78aae2272551c7710dd522868b28fb6813b436404e90cc8ff345247ee9133088a3f4a3f4cc7b2242446421d912688cf075423347238b8a3af42ee926e83fb0e8c3f441e3867e0d2c07241c1819207f20adc8310ff2108c55192c881b3056c37e857f03c61c8c45188a1038221fc06c866096574284852843d21592ace26290be955718e44ea4a9f8dfa1d8c390498f8d8a263a518c1d30eb1123e2c0857f091d1fd651887f492071b144814a8fa35e0fea0dfc393037d298e2bb8108889f029c2274a6183ee4d3a2d9c51901c900462d980110421209e200857690471de493840c19046209c414885b0182115a52dc35107c129461a886c5063a07148e94a498b5a16dc3ed4929925224f2518c3a103651fd60d987f5274127261a58347147914e63ac85391391253e4a78578945717344704a2583f6474a509c45b1db1272660c84a4938f1ddc94c49c1a5e215da4dbc55f03ce4b4a4c7c7730de525462ad855716550fce1f9840f1b361562496c6030c0a1d62162c2c515c124a615d8b1090cb2d1c5a0852113d91b9637283e4858b1b6402f86188587219416282c3120923de1ce892c91c348842de86092321236e4c782b51281235618a944e9157146c45548d3a91e273c08d8a1290d721ac4f448c998ce28f428b8c589187180c30492b4915b279c59f851f164922ae4f085211651207e395849b103d229e2d788c891331bec1ed8758910b042c8d3481fa33a0a6a3f1c7e3103e0cbc1948bd090fb1474656487781164b32435c911058228e2432c8fb13ba0b1c4f44859827a1562412c775136d1f3601687cc903f284c1928a388fe71fcc80e84c520451fce26384c922351fc6395919c8fdf32d4663851714dd1fb61d38c228fd7272453047e5a80a46aa3f1cbb7143e0cec60447d5a05e130481447d38c220dea3e8c5e70d8610523e6d2290de11f2e12493788f6f055c10847b38a6615da3bdc53309d91d9e46185768e770a7c0998157296d1cde0ea829e8e6324a44c546e5838e0a7a36bcdb901611aee06580c508691ae66dc80b48cbb013451846258c86238230cc0c9053d156636185088a9b18842ae89d48a6f14845044501817a502a27cc6a7172d01ee33882e500f509ae1c08f89115a09aa23dc6cf0f65) (ReplayFast.packedGroup 6 0x92490193cb1ce2112c74242e78b0e162c2ff860108523a12103c13105e6081c1668e70840f04c417993fb087e39e20ecc0d91c6e0bcc6bd41b5884e06d473681d91ca60bcc09841d9884e161c06c8e350b1601140ec92091a76081c6eb82e71cd24ed472e82cd087e3952173c427036a39b42e181210b0e162406c8e35279a398433783ef01e221b42258e55240608c471385f4840f1d0c0e5836b23a20eba0ecc5af0066011c2e885d70a5e069421385870b1610c48b041b5884e036471a81d90ea2161c2c5867d157e084c18f82db002e06d42d785d30b9a10e472a8e69087a39720dac7430ea2289a0bcc2db001e48a206cc0d905ce04c206cc13101b201142138033008e0bac73692331cc216840bc8e59096213ea0bcc427280a34ec01185d50b42109c0198047246639843a185890ea2162c37984b10d5606d42db8e55009e10542e283fb19de144401d88110476365206cd38d02622e442ea820d03960774a0280ed0262043455f8033008e48cc022812101ea081c2c28231172a26c4603852b19ee33346838cd90af6171433a83fb1012202c41a8785091612342fa86e10be613dc28c85150cae19546458a6b121e05e406c452b8b0e162c020890b0b3e17142e08d471d462e149da87910a563a42485c041024216142c48c811a8e03740a58b85121e242c3cc851510ea17d2640c12111962a6a603c04519ce384402085c515362e668f28b84972b00cc6c480469723011417582c91a362e4411882431b9a38c45ca92091ada20741668ea6903b03744dc843f10392e562df85d10bae109475386570f860a1421e881c97230bac164920324164b3c7538d6d089610924fec90f12161454489485f80164c42297c0330a5e011a215c00b0455109e02292ff02620bc45c88abf02f610ac0ec8751059a3a9c75e88110f32109c92b885f236d109e19189fd084e346a5c8c3230ea20764109831f0e86072c379916e94ab501469b448385d6340a213c241003e0194241842693fb39b46d381491a3526c64d880270042337a4d8cd83003e33da3c9c14d247913ee27a879309f64e2a466c329180d221e0908ec28f4b0c2c1ae47979d46195c708479389ea46d23bfc2eb172917ee753843d1dad14ae03f877e8a4f08dc11d8ce68a23052c0a68cee89cb16142c48511165112860018d56877302f431b861f077112162c4858701de03dc2508ee888df0ac44e14429a76a39e2213c041017d109672682eb1e05101e31b83eb83e63bf2182c5b9060900ce272803307d6110c21d85fb080e121481c8cf7008a384411f875503ba16242c5841f07fe498405f829f0082470c2128de0880f17ec27283eb0886101c02280bf04261d540ee8417083a33f46a6804104760a7c70a91c31bca10961428efb02621e5c3e344078bf613941f584430eaa07742c48587080e107466c8ce7084a2afca0e82131a0e0a7c29584f523862e441428ce2884b0fb402281210e861d442c3858b1a361bac2e186db084e341c9ff813119d6081c3388527110e218c21284291901109e2c485870f25101e2fd84e507d6110c022803308de2afc098941d003e08ec101804307da16142c5847d01ae018c3c887812302101c670842705061dfc9eb80f7238638741428dea88df11bc09847938a562332237c4e507d600cc00f810d008a010c1f685470e8616142c487510b0e052c375883d092611bc27586db0bde4ffc5c28e4f0f22081c07a87810efe109c20345fb89ca0fac21d8441008a00cc3d28ea32072105c68b8ec11d1638ac11f87931e06170c36d85fb1ac91e5e3cb8b848f27345c2c48587283a04c4772933f029613d452a44e58b0e162c9dc84e508610fae02280330b0a162c1f58d211d223b5422485c51aa211f481c80d71a02386411f89b11bd218248e182830c5226cc2e68793017d26c6022823f0b8a26e405f85a10f27010c76b8131099e336a1f5c3eb0a8e16140e581d30b0e107468093a31aa2000c0be810d029606a48a243eb808a00cc3d28ed52072105c6808eab1c32195c11f80451daa17041f540338eaa1d0c019866a87d7010c02281210f2500ce1f5858b0b0e00cc21885470396074c70c89b11d2211e420e8d012746354400180dd021a05f40a581a911f126c61f5858b0b0e00cc2188449274635423d4c041008602fa1f5c3eb27d91e4e2f985fb90e61e5c5c2813087d7110c2a385850396074c2c393a3090a107466c813125fe052c0d493f482e32d043498b3e80671ea430486070b6a077494980331bd238640b885fb1d560fac2c3855b0a922e7c1538479136117ee2c4858b082a163e23c8525801639aa1f5c7a9026216e430380330c1237a470c8171008a17ec2c4858708f239cc2538ec9096e0fac748841d1a02114e021852487d70fac10287230cde501476b417184ce3542019c7a9008a151c2c281cb03a61d442c384430066121420b8d4d02e2355ca0e94191ada2a8c0d486db0b1d05c62c285890b0e1e4a019c7a90c1216e42c285890b0e114c23c8e73082e129c0b880331c2a1e4c70e41718b0a16242c38de50f2637aa019c5b90b0e16243d4845308f239cc253841d0066105c02281dd0c124a4c2c281711d6202fc2958285172227f428b8b9882e316e42c385891ce6129c2c281711a0e1e4e29584f50f2505c62c385891ce6129c02285470086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81e00485890b162f62102c1cb07f200cc0238083095a15ec91984a083b300242c4858708462fa20e5c1d90395001e2e1800683b3107400e41cb83961d0c3a886eb03963a9c00493950089072e00e87cb00121d0c3a88b9b0de603920dad2331d61020e01980470af6020c7538da7095a364c77440838af600cc02384c5095e360c6c98e94809f172c241401d803a16242c2800911e100763a8801d0e86013c377800901c901f633882ff0ce6464c709404f808a00cc0239233003a00242d0813125fe013c03e84df1caa26c467b8e95029a176411c87a9208101f600e8131009e00cc023807d1b12395203ec01d0262013c03e8033008e48cc04189cb1d29020e2d0823b026205243d4801f00ca1e543d380090bb101f600e8131009e00cc10b8046809f168401980472466020c03e85c50476013a041c5a10066011c91984a900fa1ea444a823b173101fe3cc8b8480fb009c0048cef1a0e3a7448e85d8803b00242c28589003a08c40228131024201f401385c500fe12a4478863a80ff00cc023807f246600741188131048605ec03e81b5008a07743aa829f0012161c0418d07097612045f08b4f050a338c9fd84231a01020e2e28027190101fe00e82310262090c0bd807d036a01142e2802707f204840ee8755053e4bfc102807f0f5207642688485248e207424f93d3282a16e46088ed7010637f203fcd1b09a2072c68d85c5001201fc338848310962662102c01d046204c4121817b00fa06d402285c5004e0fe409092ff001212a40ec8d1b09da11fc36d86a100fd072e33780f70b8a009c00483fb247a266440488350a32122a0dac3f9180d01f6166807c81070fb41018083060d01f600e8e1103ba1d54121829f02f60114004874300fa4e8c335879716aa0a146f080d9982216bc904407d9c2233dc0ee80090396161c2c580ed1a8e01f406e93b512c6257c2118e9080fb33dc6a3804500121d540ee8743039603b4708866b0f2e03744b3401d808a04c497f920300fa17144d8857b003a0fea03ec04500121d0c2c285890ea233dc478814b01ca275c375823b157d00765fd92030b12162c00e869f02f500760048b9b008a048429392248013081c0da800900fa1d0c3a880450dd605ec05f82430d7a482c1ae830b003900260da820500124e3467340098b0e162406c82051c024f34004838125fe04c403e8e31099200cc2c2814b059a13b432e8bed1499081610782cd25fe08d4020813100fa03643a185850b121d4410280450dd620f45c284ed0f3211fc40888951075083e1668205059a06d4107938d25fe01f406c8033008e16142c4858719d64f3445c420f859a00240198047034a06d497f807d01b21d0c2c487510b0e083c66c8d6d1a6e09249e680450dd613b436d82371651083e0da8267041e4fec9c68d01087e33da107c1b525fe01f406c87430b121d442c38dd319c64f3412484ed008a1bac11b84e4840b4bfc03e80d90b12161c1028e4f279a491a102c13101b212f4268883a83b308dc159407f8b12161c67593cd1a0d0076098807d01b233ac2128d37003a380203ec1b5001200cc023807d008a048455f867d172a04c46f992330f9650149ec8bdb13621b4c254807f19ee339c2e282370c7501fe0e581dd01da080c022823b180e14ac48580f70b8a3a5203ec68b01b2109c004838105ee1f7c44f8131006606d40ee85850396161c52a87cb280a33ac70080ed0296037448a890d121e1bf43b08720809f01143d481210b0a16240988b8512b60ef2004c0d90066011c004804f24664ffc727404f801206d406c8033008e013c7278e430f9633ac0228abf00fa362471d407d8476048497f80d91af6007c2e284bb112a232c700404f8e96074c027837d0012076416681310046081c02292ff00fe3ba46fe8d1b1d4e491c1f780f7040a01f43d4929d1129081e9c681b483b300240da858b03b209243e5920325624f2c6b685af1e0647542fd41d98e96074c027837d00120b340228121036a4bfc03f8ee91ada37f468d8ea7248e0fbc01893a3112a0b7c78188091b9a4604078823b117e19b417e82d880ff06d433e85d503b1013e1038009036a013c02281310242083c3e585d5157e0834118807f1a6633646ab801f172a351c2e284bb0567232c44a407f836a1f2c11893fb00fe34040198047087e085e6c48cf680ff2afc022812102624fec3d482711c3201fc1f68023040619f470e80f70f061f1445f82fd02f1083e0278d6d04e238c2103d2ff1cf635fc1f780f7040e013c6a093fb1cf201fc0da92ff1afe002474387cb19e6007c06c842705ee1f743f0867d0eaa07743a185890396011455f81210f5208ec10182170f120a0c3e388bf05fa3cfc16d8017234a19ac70583e501da0aca103c0091d0e175433e81b50e96074c1be81d9941e0b64007820f06a64832004c13105e6081c6a0804f1bb60814004404f806206d43aa81dd0422482c2d78243053e3042004c5870b124bfc0ec93cd02620bcc1038d411cf603dc33783ef008a170c09082e70f82013c679801f0f5200240418c971cf1013e2c38589036a4bfc0ec93cd02620bcc73d84bd0cde0fbc022824924064ac473885ad0e46013c73a42078b0e16240da92ff03b24f3409882f31cf603dc33783ef008a170c0908023040e376c102807d05ce1efc3c487a919e6) (ReplayFast.packedGroup 6 0x1b412193a30a5648242d78c1111821e54915898d1da21c4429888ed06921624452479784d241fc21e90808f2b01b4059452b806201b429547898fc61e0c15e82bf12da0ca44ae47838f060af4a314783920a0afc51c47559fea3fe421d8ff68e63084c04d81d3062e0bdc2de46d7857e0aa448c83a912b114ae39186d682d33ec413a90f080db05a423c873100da14ac0fd874301da18ac06280c71d721f9a036c2cd02d21cc403687550fce025437747599e8e44623aac2431fb201dc398847902d201b410985d10c5218243a593bb28ae1d44133800902923dba3a5cfb104ce41ca398c16908da00c407380eb0e960b34398474b811610d405a85b523ba1d2a398c0eb01d2039c018846d00da084c04d93a30fd20a1c023873102861a7a3a8cf3302923fca398c16901d21c869db841e8ae72af42b9416980da05a423684790b561f9c8ce82cd0ddf44741c8c2751f8105a607486ee80db09c413982650426026c39881690b163e541c88fd903f615ec03692c708fd15ee121822b1d7216b4a00439184e609c47f284790b422b8478d82431f760f341c8939d1fd21b74378857a872309cc1388fbb13263dda0c3c72105520e420b4d20b01d603a4073873108da11e413982650426026c1218fd927461d440548169039a061c0b2810f0eaa515a0b4c03104e60994109809b008e11fc3178c1502d2515c14b87559e6a26044604751806209cc13292bf016a05a404588c1211a0f3439082a916e22a141c8842307524e245cf47218e422aa21c8cb6507222a123a5c2130136011c60a81de8e631cc43a1c245236d1cc623c85ab019209c413986ef1fca06c40768f1b03ea08fc2fd80c904e61bbc07681f504e211e42d58f1b0362090c166827304e216ac7dd83cd1fca08fc06b8fd10e6212a444a8811029e1e640004731825a2c8c7bb46ef859a1cc202ac0310192084c04d91e10b5a16bc0ab8db9256a02d413086ef00aa05ea398c21301361c8c95a801d803a107a391c157241116ae2e885aa8e430ea463546ef845a2fd460a80468d4336ec35082bb056e2c4458a851516191a8646d8939056a1cc20c7c19b031e011a31dc5fb056a0adc3004399873218ea340c39f11ed19ce1d18dac8c7731441d48aa480ff131c0a58a9b18f62044002807e8c03247c1d489908bff055423e45fba48a0e741cf8a808bd3163429145d988d618aa2d9c59f057e26ca24fca570db6127c40544ef89de26122d5c8c30c5116864c6807715c1167e02085df047e00842e287c30be60a9c948458b88f218aa295c52b125d05a660880890b6a05a412d458986760d0c6e345878ee24844481811f045d161610780b08af72df41548c688a734df437885cd0d7d14be2e6862c8a5711e45704169803208bc0b482d31919149e17694a08a2324bc038889a8a1f03fc00c41158a1e045447f811b11f1045608a81171235143e48489610226248a27dc1f502ca06a227bc093008d139604b80188557254c155898a897b210c29144b5802e3b32259c1d305b512868a786652799127e3c2859a891b22ec99b448b9c0a0de2242c34f0495120e0fa817a8903116c930447f80aa0144023410b82161a1c6a944278086090421344298b8645fa213c149003e01921bac375008d04ee9ae813b094d10962e5927687ef134442692051b810fc61f883f7206e132c81343f7896612d481743f192fa40ea048c091008d0fbe362948487db07dc0b283ab034d0f0621a84330c1e1502098c0eb0261014ea2a84008007000c0294079800601e21dec00311c10c1e00185aa85ff000c61042f7800624b2173c0030a710b7e00188988567000c46a429780063772087c003021d091e00183f6842f000c668420f80060f02103c003183108160018c0483bf000c61541dd800630da0ecc0031a19074e00186808397000c1f841b5800647ca0bdc003252d04c60018e9e820b000c082412180060a5a08fc0030bd102fe001919e8107000c8cc405980061d62023c00303bd011651b850f146500ce0018187233d007602c803101124b9c05a80eb01ce11b45e2926080133e041228f1080070114041800309ea072c1fc801d0066011c098857b1d7a204440587ab0f0a00249198abf0f963a74730400983960fe4098857b004e011400487430ea21bac05f8ee927fe393c07a85b3023d02fe00493948107072c00e80450b8a02fc090817b0106353481c81310ca6009c1fd880b0f0a3a744438e590f963b120bdc41b0039048600e841b008a02fc0e585c5004a026410283fb10161e1474e8e59003a00243a187510f961bac9ca8ec48107072c1fc8033008e020c25681b48007081c0ec81210b0a072c2c483f90e861d44022817b192e0814a0a8c8f03a61bac2768caf021a1b6c0018d6c83a701140e58abf236a04c43c088091d7905ee02281cb0066011c0bd9233157e3b248da8781101212b475e813082f701143a185850b121d443758ed70db632ba090c17b008a002409893e90396171409083f9001215ec75e923d176620220bdc7430ea21bcc10381d9001216240e98bcb06aa0d445768bb1041e00243aa81dd0b120a7c5a8821502f5083e3a1875104262afc37541d38012162450681ed0b0e2fa4191801d00661d543a581dd03a60f2c3b78c550b220e0442a8829108e4c1c6b18b5117820a7c1bd824727b5)) (q (ReplayFast.packedGroup 6 0x23a44b043378d220cdc4de82bf19950cde34a869118020afc4b5431f881611f2182c371008d099608a82bf291e234c026423d82ae0a7a0c3c2a9169505a61548b5a826f04dc37186df2255021e3a287570cd500466788dd9137239fa004c0092406482c10691b70ba20c12004c265030e0044043922b0012092c01680770b42084429885d50ba215ec0b484750c4e08f2132c1870022021c91580090496099401680770fce05a410885af02ae018c34041878022021c915800924124e8ca0285af02ae092c03b831f131a14c460884750cd615ec460873d11da08f48ac8186863f0024043824b00ee00c47964271a7664daa132c3370e7508f611e86f10e2108f611e8137a1e61b6c877407b8dba170c03d40878022002412482cd010e0c142e88211001a09948d2813684cb174419b829f026652da043c2cd049200240189209274616bc0ab8265010e3042127c24f083d061e15d82a716ca0e4c5bf40878c324b9a008c0110012021c2cf8187049601c41ef83e1005a071439f877504220c7c2e892fd02d1061e166800906aa092402f8305070e04de1388187026e0df41339085079a41fa1c3c5d1042200348d286e50ef21d2a182c0090a4e0c141c3837d04ea44a41e691188b3f01dc0d88fd9142a07ec963834f07ca03b4315873d018a1f9c12d825f06f60e462d785b904e74bb41084087810e02ca132c00904ca0e44295801b079a42141349128810f00c400891ff0786002403b8fd903f611b49ab8087069e0f9402f82cd24124e8c39e86190b5e304405a92bf08ca4754107814525e215dc3f4826584ca09cc823908f0b133cd41e6908a8a573d3c1348f32803741fc1349118802300241668011003600b412482110b5e17440ab80b30fce05a43408063012a1802031c29f1d9a0754046831904c1006e00882cd0462002400d806301661622031c01b059a002439580630fce467429543059e9e09d478840638062472200dc2cd001217449d18211001a006c18291a504e204dc0c3806301460df67e283cd1f7d018e02080630f2246041be82a5050a395c48f437d92323bec0538fc484e309941388f7b1f263c241e68f8e860b1744004806d23160c1450c406d8ba23b72008c2cd001201dc125806d08f20df400885898fce0254295c6ef0a4f09cc13885119e363f947c28fd1079b16cc154859e8023035c16680090062021c90485af182202d4232808b01d600441e68390802348242d78c110b62099413980111bea0b6c186820e86fb01dc0048619256e03243a4815700be3a643918211258e00346de837b0cfa1b52036c00900ee035c2e893a304224b1c0078479060a18a42d586090c0a0df416e8011026e061c30493bb059a01b4a2b43cd8f2e44a47a791191372421a1c8d04504d241621c3cf8104ea4162159c089191a096a11ec349100d061e82282671f0104de79982671e2101b60a5901f1fe626e480e401186ee061c15e8386801301b409b80090022226c982892e8023002409b852b00da0acc3f3820b041a46dc00680350b5e09841f686d924e211ac3b8919d06c205a44768011014618ea008c27304e20f340088fe5047a2772159d2cf001304dc295806d0486091491580090fce05a4293898d012a0b3408482b30a6200441c885108567084c04d91fd0316065c2d685af02ae11fc117825d28b219ac159873d06f515ee376936a8a4f14ac121800902d21f9c09b922b00da086c14986808a2340840a48f4e802309cc1388f7702923c6a004c0110ba204dc121922b048a14ac0368009277608441338271001a46942c487510a6100462958137043e174419b93c300210cde0e781c72776069a09bc52b00da0cdc293889b0a2224bc96787e7203615ec00981368a4f0cdc295806d0a4e19cc32292cf203519ce33983ac8e9717449b34673a59e19cc42446d78b5a08b2339c673041608346d6800b0b5a17541168a5b19521a4c7e48275225918ee901874a8a4f0cdc03686d9240614ac29387e708d618ec8ce86d70e970e447e346d7a40609d43ac4527a59e0cde295806d0486091416685270fce05a43ca80950f4e01c41ef83e1038a1cfc3ba8a890dae1d2c13a8f4f2252037436e83370f5244b23a5c52b0e951b5e36b862728761ea69ec831c8f4f14ac29387e70f2a0254166806d0c03180437747958a56090c293816900da086c3ca807107c21dd497e47958a56149c3f382930436090c0b4806d0d031e249b58bac8c4f09c413987951fd20bbc07245278486084c04d85d10422002c007852700e20f7c1f094b726ce189c5738b63038607140e3873f0b720df48c882dd1fad149e03687a70d020026036852b27761744108800d234a090c2c48527042600247b781490a61149e1328271079a149c7b447a78ba2084400793bb048a01b410d87a90f4e1eac133862d0b72182430282db0ea23ccc1bc906f01ba20ba3d5c21b27761744295806d042600247b781490c5a4eec7b785d10422003c2dc86090c0a0b6c1bc8fad05c620bc15d8a088f4f174412187a68f5317449dd8245048614ac13282710f520f3431686091ed23c240a488908f5317443d3c52b1dba1622340c0a3014e247c15289188c03180415d82a716fe0ea454246018d0218023cac27304e237ba3a5cfc11f8d05a60b4827304e23eea2c4c74b04ca09c47c5452ba416) (ReplayFast.packedGroup 6 0x9a488840cd803a08f405682930c56002413291db019a095c8c8874902ae1bb474c867d1c71095e12b82cf0f061e2418f42cf859a002401a939d1786068c6d889850f120404364915b0cb1095e06694050de103365b4805f2826464412b80cd159a0b3c9ce831f0f050a4e11e80c9256a1c8c91b4265859a007411e80ad0c56090c95b829b02ae1c8c8fe878300124cf414c81c703524adc5b48155249e261408b817f88b209d40bf423d805a09143db829a815b00743158231001218eca5686cd049602b49a781c3038e46440ab86ed1d32483c1da40ad82f2084c004805f2322073c0e380cd23a202b439e83b506fe0b349ea826482f34ad43a0927281bf483c0bc40638f7e149c13a82691ed23e5c78486731f250076004801d01be0eac11e802d048a018a11ec01d01be298400483ab052e1a540fb94ad0c5606c411e9285049608741488292852f1754453940285270f2432682cd052e002211ec01d0012037c1d5869503620b3453081f70c56090c395933d00c6003401a82610352229c101924f06f9080e3ac820304ea19248a642039fa63f9c1e68f1c81bf0074a56862b0506002416680df0526092c016823d0422018c0e380c90b7e17541b5934f0662092c11892fd1f7a0cdc101827520aa43f401283fb101246042f0841b2201080e7bf8fab1f663ee47dd82030bbe19c41f486570be621b430d886285270a4c1228213003a037c16694ad0c560f24004840106620f749ce85d50422003437d84b50eea016437286be896b08c4132d28525fa09943ca84a9096a09d487e8f4b221a225440887990296167a25ac00907023ecc7dc8f0f1f76171444a865710161e1489785db0f56299c4e78a1f0dc217921eec01d048a0a4c20080df07ba1bc419880df003a52b4315864c87bb12d413a801d048a0a4c2008291043e037ca56862b07921bc409684a923fa16c419882cd00124bf490993d507ba3ef487e8f4b221a03bc08090e50da22254883867109e6397a25ac0df0de212d2326d2fd0f7d099697e82650f2912d600e82450526100419880df059a52b4315823109690f7601a9213017e005c1ee86fb00b112d697e8fbd1f663ee47878fbb0cae127a200c1b100621ae206fc01d079200241ed835500be037c09ac2052419037e00e800907920d5402f8243053e033416f861907b64e34a56862b0462037c13a800900be0a7c06686fb06620b341e4813502fe0994276841f077a13f48f1417f8fba12d479283cd205904d613a805f053e033439582cd021a00d490991fd025a040403185ad0b6212a436884f309ce151c40f847d0802163432686490db604d40bf852310e2166a326d185087e451a324d05f22860f347b240df846218ac00e94ad00124e3412183db06aa017c30c83c9053e033416f80df0df60cc4166845904ca13b420f8207077a1ea222cc4590fb9037e1988283021a484c8fe93d5025a04042d685b10da213cc25485bf059a144432686570c92166c5688ccb01ca21cc06f88450a4519368be8fe71e323ebc7ef8a57251a4e2a324c6db0cae1d643e18f1c8b3f037400045278de24d0409a814f029a3c92277cfbb1f6a11047db44b59eea09d481e437180624b9a167d4130e26095e195833d0b3d018e10885af02ae12d4130401d8c7600743c18b69059a18ac1e48009075e0dac12c837304ae018c01a802d0062082412581e106b60dc431386491d32261433d8117059e1f7413a84599e0a3dc41e68f7486e31cac293878316d213bc4c2924f09e1018e12b8009075e0dcc1b88259003a149c31d862b042217540ab845900c64b9c3e24459a71a08440ab829f038e3b342ea872b0f062da416692e708b206a432684ef822e1a643ee8f27205e0f3481f44598012068c08081091b5e4ef212bc009075e0dc412c801d0c761e0c5b4862b0486087c10d821d05221e2412b8035006208243ca85bd022e261439484590d4a1f1212bc25700120dac5b482cd0792084400c85d5036a13bc3f08fbc89df00240da8cf9034a04144d684ee83c352cc0f0805f0e6e0c823f0c79505d6439413a8faa8d2b1a5490447dd9ece09d47f647c78c5e20f200ec0c9003a08f60168245047a084200ec0c900120edc16683c9246e1c8c00e86188f8b1bc48d447c1820a48d222cc78308b2504a3dfc713026a1eac13a93468f573f3478747a989fa1b423d3c8d920611e5e7b88f77087a3dca3cacf6d04ea40623acd05f04ea3e1a293c52705760af44dd44598a4211623a8cc4d149e0cbc60746cd84860d5402f829a863f0c7c798814b04ce3c3a364cfb304ce41d232cd07704ce3eda261c4c70992130c89f431f9eda099c7f841e18d9a1b242de417589260afc0ba89fc82ff00241c082bf0cae196449589bd135e07840bf4297863e062414b45438e0605bc2a1464da49e2612324c64d0c921cee35386d48ddf39cc0588145041d183e3078058863f0c7c20f452793220afc635445988b20af429346e584b20ed234ac5af11ad1a460728a0b0d0314845f146738db6052c09a463b876e0022313c6e70dd20162300c009070218045e88c01115a2fe2300c00907020af45e68bcf14122f540f688c68b6718242de45ab802e05122cfc96d057e3022293c2bf13150e1e3ad847c83a701641bf81d30da10df619b837d13420afc651437d86fa0afc9248be486fb))) (q (q (ReplayFast.packedGroup 6 0x1b4236862b005a092ca2b81df0b6a10d48b087e306520cec0b4402d803a2b8402a80d1131a4b1c31d9237048618ac166800908da05ec0bf83af00da11dc45a945706b6045c0a3837f2372037c27685590059051e1ad801d28ae2b84068898d258e18ec0fa9237048618ac166800908da05ec0bf83230352151c1d780c5017211dc45a83810e8e1bdc39e8709071e107c37583ff028e052c2ea83f31eb6061c0ee82a518aa2e820eec8c925aa318a0c3c2bd055219544648b7111d62de20bdc0c5006a068c75b810102ab0f0408441338e42092a090c0a9182a02b2068c055001200744c6862b076e067c2fe81a5015211b490485af086a03441d7816500da35bca02803108ee02b43179457022e13c4016c02d13c503463aa82691839018e6bc81c700c502b607580e7008d01b69e382bd030d015600e898d001201541e380d9116a4b1c236806d075e0edc166836b03b211ec9ae94a680db00744c68ae1001201542368243075e0b341b5881b0d3d0156315801d012a2634570800900aa22d4963847708da01b41258323075e0edc16683c506d60dcc91b81f503b20424a2c82fb034616d40bf835b0c4e515c20f82030fa210540a584c9015a029430082eb1e1a09d47a440ad80120e04198941105d6188c7a4406d803a263402a8009076e35e4963923703ea018ea2c85b503bd015600e80d8805b0af41548b72803b00b400e91b6805b00b403180550c8a406c8c59293038e1af471f405580c601b4412862b00c601b4016801d0012017c95a91911092015465481d51b5a0d0c34980ad0e7e0f6c18e93d904ad02b600e802d00be4ad43159191038e073c036829b1952018c0aa83c900124744189805924160834105803501a20eac0d4870d0ad611f2031c06d005a0074004838102f6191423a92ab043e018c362877103ba1bdc09983af25aa46fc0f981f106f9018e00e817b08ea00b4955812124e204cc311873d252601b400480ad1b360d840398db12416483401a8062824300740bd802d252607540e381cf00da462c0048361075e08b424583170cd20482116c74706de0c7210fc929056a0adc4c540ad80120e0405683dc82f701b4016801d00121b6495a874902ae3a64039c3af05aa122a036c02d003a083410585ad02ae002c116829a80a30144116405588020adc15c8910805b00748db802d00da002402a817b00be406c004802d00aa01cc0bdca5123a60dac3dd4073805a01cc0d8806d003a0024654817b01a321241d6821f056e0ae40688910843f0eb4424840101a348fc6d6820d0d26044c2ea942280ab00b403981b100da007400480550eea49c4068817b8756082c106800d283d03461d6817b056e0ae4068891082f70eb420080d1a406107c8ba8dad0416044c01a817e80ab017c80d8ca906ba4a1402a80d1056e0ae4932948081a310041ae83ad1b5a4bf41058113006a1e5202ac849195200241d58dad25fa0d7414b86931f7900b600e806d00aa49c43b880d1005a106c3bb86a108f20152016c6450792002492b802d267a0a7c92c81c700f1034610f805500da49c43b8873f0c8a00740bd829f03aa03420bdc01d24060a4402a806d24e2087c03987770e7e0f24004846b083e467408492610286253c0ce817a843f01cc02a806d24e21dc400e821e826704cc15a82b71321087e1af8893240611aca244073803a482a02ac21f003a1b64064863b00aa48dc0fa806d0792002420e817b00e650bc60a417b82f6011c917859f8322042210fc01d0db2032431d8055246e167c2ed801d00aa1b64064863b24ae48da02ac089003a1b6431d80ab03ea0f240648009031a011c60a821f00aa007436c80c90bb70a7c1ab93b280ab007436c863b03ea0152162c6211d05087e00e86d90c76022405581f507920324004818d008e305473282c508fe087c23b877c8b3f495c16245278416083400586d6899b11948d944b5814e2b6a22cc9d727d22bba200c8fb057e27a21eec13300120e0449483dd0576086496b893287bb24d4580855b03e24d32056c2b5056e02b219bc32f15fd087e08f822c82672c5c15d8942803b0074099821f2526462c0e382431c7d074e1da85770e164bc40e94319a3723b6210fc21f075e002214acc490a92312a122c4cd07e108f61f884d1249502b64c8898b12f21bfc056421f826608f4122801d0266462c10d9293039e49c439e837f23720b3400e92710e7e04cc8c5821f252607542848295083d09665e788cd146d091600e81332316086c10f9293039e17440f0837f0422003c9e182da83c3181438285bc82670074322813320361de42e883368267078400e8645001200b4122824904b23b3409981d5075e0c6401682110ba20b3412286451d9a005c92c8249175a0dc440f916086fb26444c4898b0dfa02b2022c045188e312c28b865c808b011428e851318a5078600e81e10c8a01b480d42598c8a0f249b587710ba2182435f805906e60eba0f0c01d0c8a0784036936a83c300241d7825906d60b3400e81e10496086c5d6806d08f211ac8ce837122c10786121835b026607840ea85d106421cfc93843379dba49c2198cbc917ce22b45f142cf8d020392149c9a312c226844b7828912f5099620f846b24c102b605680cd83da2412056c98b25aa264200ec01d047a02b414980cd0d9a4a142ff4257a0fa) (ReplayFast.packedGroup 6 0xeac12d41478b9a0c1c357413383321bba079cb57005903469c6802c80db01dc00e806c818317344d44077805a01ce03b91b680c7083c05a4053840a481a016c02d01a2007400480630ee219ac0ab80730c7e190c0ab87490ee2292423a80b900a501ce57b863f0e921bb433e820d0422092c005800d01e6097c528807280a7272c004820d241208441aa800d075e097c21a81090916014c2b8406d818201b2090c2cd083d02e631f873a80c70074031802d01a2017c80d871108ea02e403640d181a24b3a08ac0130b550356001841481a300b40688779003a00246be8667022a474412580d50ba2070c0fb8edd030e0ed208ac2cd005a03443bc83c30cce002400e83d9069e048402c835508ea35f423580632776174410881350c5a002c1df85b9049e1b44023841f09fa22bc276804d022a059414982a704662e3208ac115054e22ac5c44115822a268c4b089a10f72248a090c60504a5034600483af003a1744108800d234a002c01680d1049635f431681e1045e180c24586690e61034600483af003a1744108800d234a003c6b7802d1afa18b40f085b909160b6c187866905ed030638880b98a4214c2036cb7705762532031c479005b0074004802d01a2018c0fb83ab0c5602e48e9806d1136076c0ef8a89069e1a4c10181dd0686095c9ce831e80db00b4031862b00120eac0fb80d10786007445a92c703b2043c09080c1041a16b4115806d04ea09a432b8f09047e3a0a060c02d0012018c1d580b901a20f0c0fb88b5069e4b1c65582cd090a072c20f40b9805a018c00483ab003a02e444d81db02ea077c5308a89051203044bf82a716d5030615f82a9129102e6016806300120eac0fb80d10786007445a92c7246e076408782cd0172089c10685af00da1aec13a82691f2210f47c740b9803a0b340998009005a018c31580d1078607dc00e83ab116a043c1668121048602e413a82691e123e3c1e68f7a81730024016806301a20f0c0fb801d075622d4087824300db18ac06882cd024214441338589208d018e0168063003a01b444d834f01a2002431583b503be188c05c8a8914a2051c0e9836b1eee099c7fd40b991360d3c0ed8009028e07740e983430f2901b60168063144a007405c847700d902e600483b50c5600b40318a2500be034496381fb078622d465580ed003a0d3c125864b250a05fc11682230e7e082418e93d906d60b542de8615084202e49e080c102f605a46658cc5096a2b420bdc9cf14de299c2468a4481832a546008bdd091a2fe205cc62b00120ed406888b5005a018c1a7864b0e7e0c741b5822d144a017c0fd80ed02fe0824125822305aa16f430a842102424f6496383c319564a1405c801d07020aa40bd8657018205a45d58ba3096a2a320b4c3430e2503065ac816916a62d34541838d0e1e079c060844e8407096c12e800d0b5e08420bad46d02e9018e00e80631136080c16681328407007403181df001218ac0ed889b01a200b41e183db06aa017c54482cd048604d4349820283bf50b415f82a912b1018e068802d003a00241399285085e0ed4031806d80da0ae41518ba117522a2c5d3949716a9018e939873d03f603b496383c30496018c0ef427fa91e234c527427384e6480c0688477003a00b40fd80ed04e600241da862b07b6031496383c30416083400785af02ae12cc12f86bb06fe1c2c5314273803a00b40688243059a4d5c31582731a8614440538ad105522a32139c62b005a0f0c9ab805f00120f6c00e80d1026a0b34121820308ee07ec07680c5258e09cc36d812084e70ed41e1809506e60b7ca2c85b50b721b449788a62843f47f42d88d1283bb505c15f82a911f9076ea43940c83972b1c9304147828e072a0e9c03523fa4f5409485af002e03ec07e825f045a0dfa0e5d40d282e044ca38417592e60a9c5b04147857e0aa4a1e40d5849617446c740bf817e04a442f80d480c7018c2d685b704e60dfa090c1210b763f92090c26704ea423a068c02d078600740a380d111360d3c9428031280a048405980b103ee083c0a18174830f0f0c8e881c5045a016418b837e82431dd41f740d1828e00b41e1801d001207ec018920b24124dbc32584850b5e1cf4608812126de02d41da820f0f7a0dfa036c0d100d905fe939873f063a0ed41698eb6828f17f40a3417b855228144ff8a0304fe27ba0a3c0310012051c01683c3016634e405881f700261bbc20f840b070d051e01681fb001200c41e1801d26de11dc23680e7015a482c90493570b5a16bc2d8815703be475412583db028e0eac05481a50c5e1b4402c870d0a7e072c20f416996a627bc9418b58828f00b4905800900624dbc1e1801d241216b40ef824b07b616bc6088157280a4afc23280bf03a6051420f84f109fe22bca1382a9169e2e245438b8d29262e3a06ac01701a9037e23f822681a3034453e8b43168a2cf4741928681a30aa45718a7315be524c572406d95ae0aa4578405583ea06a2016c02d078e00744c68ae101a211b423b92c7116a0154004862b075e0edc91b81d9059a0314036824b045a088c039837f1b360c5c00c82090b7a037c9d986f1083e18545ed92611b6610ca06fc05f0efa0162036c3c700120d4c121805f0efa01b41bf830f00b101b63a3836f064100b600e8ae101a22634963863b03ea48dc0ed82cd018a)) (q (ReplayFast.packedGroup 6 0x38e59f80e313cd09d60fd80c904ea05e2071cb3d163618dc3b28009127a51f447780bd105a20cc41487df0f4621e407180e1173a198c0a582770db60be2060c6ed05821bec14483130cb21a2c060860d0dd50c4e189845885131bb420086590df611641608009018218344f589ed13b20e9430f828921e2276c1d58c03137d18362908b470c3e3d2c0a5901909c6156c88544018df61bb459e8b3f0eca279c34584591682100406083a50c3e43c47a583ab0296183453d46fb8dda1c0432c86fb08b11c0637680090bfe2cfa37dc62b0e022d1c30f86fa8d432cfc1a189e686571a844f5832b13b11a861a186a08e0b279c59e8b1116360e5c0f58ef28e0314844f489ed0d26187c88843138626279a37ec62b058a1bee00490ac862700243458b3d16222d0430f839703d60c4c377c73312e91bae4ee86eb13d91bb65e986f08dd700248e387fd1112158a029c77907861914029866a8dd3480c8de820a8987187c85643e38eea0f8a099c133098501e60158197031601e21c4c389185116f65198515147506760e685bc832306740c880468dcf1c0c2a046e59aea38b41fb8dfe8dc306640c680468db316b493a445f8206117a1f8d001216242ec1fb9094848b020c097423d847a0fc426782448daf1b14375462782ce1b5a1a5d1651142189c21d8fb4866b0d2c19a46d78ada0152366c43522c11b263cb87a7088a112c81246018c02278a35fc6150d7b182c21842a98c3a3282145cdbf0b720a2a083c10702060aa416c46b9914e10d2352d14f09cd1a860f1832915f91a267ff90af05d6424a340c6811f3e3f2c86046818d02111c2248fa68d03436433ec44b1f4519ce692831c8ce3467430ac61510d519668dd89e88caf0a7429984d5002e06e421c46558ef613c2307c5330ab1182e305860e8c9b16bc21a42b7893a1562011c023004e00947b54293856e0a4c1d687011629192e5178517187d19261d4839d17a90cfe07f895686730ce419f865c866b0cd4503463b878e1b1417b45db8dd2176a313d1651f650cb61a2832d1445185630a930b1f4d185621e86148c37126c21a84330e0e189a1c7c49b071e016230ac4451f3d0cde19b82de8c07414c6e18d5c8c0318044f88a668c03144c43e45058a16141409e829c8bff25c485586db215d17ce74c829e80473e7c01190028bcb1d3c19045e1a18e434c21f8fa88bb71b9c17b86a68b7b07140d3413181ce04c203ec2f100f916ee2a88eda8b57067c3f245a1801247b22cfc5e7232902e632080b887ef009c1fb454d8012153224cc56d09311626268877e8b0f00244e2427d801209f2140c00905010dae29984d30b5e10dc00b85b1094909861b585b10b5e22dc130406f80ea01bc00c411f8426047a2b1c39f1201150e1638b748a0307c428044bf8482317a204d2f508122ada24bc2b7092d04ce25f81328987130c3ea4133898a04ca298c4ed09e215b425344fb89f628dc5e7833f1621144619c833f147913ee27d833b0672279a27dca11068a2bba25bcc670ac2312a25acc150639091625b82452271125e5948b0b06922782246cb11167e0d244f3448b8a3232c212cc259091628441928a1c89170cbc19d8bb4890b10245678561156d120e21e910288bf041c023444f9c52112c697442f8cfa2f6a215c44522050b7e16f8a3c866f0cdc4f644098ac61594650440195f22d045778b3f05122c0a1f9c763281222321f7c7030d110e561ca8bbc87070e0c3f643dd8c5e14221eac3d51e2a10f478d43d5889610fc7ae423da49608f492983f0879b156c2ab8c508783156c2ab8c74875b0d24a34438d96ae092a1c3c0a9015600621bec36f042d0dd61db8483075d05060a0802c86e750241ea43478ed20f4208fc09b023d0cce27d83ae866347742cf431f948211ea189c7630e3e4bec9594305881e10442a142fb84d22a441cf8a988573156c15c42df962e0ccc60642d5949629342a58a52857717346b782ba857f0b6c71c42bd966627b428b8b408577099c31342b98aca29ea15bc1e3056e0ce41a08a3a856f03941a5834714110ad61bf83b485530f1402342a78106041427642a58b6a1052151c20d041616b4215425d8c22097214bcfc1088a457a13ac3c704e90a4e4eb89dd067a27aa148caf513da0d0c5a3427582860dd440d42738aba2272135c26b00121ebc7c4416da98205b2134c39707460e9455642678c0a18b212bd0651f3e09bc862424f8b8a1704862422b801247d2113c125041f3adc91b41df8012117a0eec00903b74184856826f1f35074e7cc84092135072e0a6814f1e3d061e0fb8e3e82ff125c2bb417b93fe233c5d14175829601320b4c19f0999055e27688af009904ce261903a81e7081410384ec81a3221440d4087860a043a03bc6bf0dd501b69be87530b0d00b60548bc4803b1c2c8f84009805a007403b80f300da002444d892f20364e349d9400980da03cc03b802d003a002403a806f01a2021c23a877126d6107420d8a490e9e1d240ab80b915ee4ecc36a89030cf619f41aa8505076e0ebc2458bf5026602542a2857102110346036802d003a16841aa87cc80db03cc03b801d00be01b444d901b125d01b602f80f301a2406c23a806c81a300b403a80f300ee00742d081df03ba2a2406881db0d260d0c0b48d9f1f7905a60048169280a095a0b4d1a30112) (q (ReplayFast.packedGroup 6 0x4b42729269033e284c99488a882bb34ac903834f0786269c026869d1a56481c6be82310ba2090c904862d0b660844302860705ee0a6c007815d0a060efc25982df153a22a42f093830d0612f424f8e808c4b107c3bc834f078634ac90385d123fa18b427686050f1901469498051053504fe3a7847b064204fc312470f8e1e11ea39dc73b21b51e3617b84fd02b914d619384f10a6a13b23bdcf0b04763df21d8cbef0a2e2ff217cc2f90761146e3bd851a8f1315f42c0858318f11e0e3a791908eff00bc09741a7823e08ba008c1a700211df62a48c608ef72fc42a48bf688b3469ca5443ef88b22bba15cc2b907de2a020b1c16315922b3c2a88ac28e431e3456a855d199114d62bb853502b90fbe2ae8b4082ff15dc0bf83ee893b127403745578aae2f8c2b08bfc8aaf155c2ad8be6812f19c404b403383a200ca1dcc75f07711bb600488bc88a712c4229423984721c821ded3ad0dd9058e2ae816286fb46741de42b78e7a0df209ec13d056d0cc60c683308067070c0194765898e1e4a2a7c39b1f1906fe00481be86fb1d241be42958a9e0a5234fc69f04951d668ae8245035d1d5651f8c6f0a4231ca358c3a3074a1ac456a473ba182402c1fb90988e6f2a4c1d48be68e472fd40d646f3872e0e2c1d28c22824b049c09280188d231bcc86343f1a1ae2dec1f842df85be1a42390c6dd08511c4638880e48aa7152453242ed85da154a389d09f215e0ba484942ed8e26404417690ba8e270bbc17890008e23130c1a489ee8aa7427c85782f31ffd058e2b28552812f058c04b470f878e0c3c17b470d904e0ec2385d2e103511c260a58f0a8e0f105c6dd4705a3123e92381d0b70db642ea1acc3c706b11c06089947917d51ac63588ace8df70f1416b46f3895e2aca376ce67199d1bae1ed877c8dd3139c36684a68d3b47ac79e45538aa632f20bdc17b11c61a7450146cd916613c2358c52113a51a8e2db84148d432d1c59f855f14fd14c6167804c854f0a9c298469d8a2a14844fd468589e2139c08092128aeb12a409687f2827716dc9e6813a841f4b1c1078f2881fb46cc07dc57501f603f40564683a7060bcc2f04383a7aa484c07d832081bb3c7c79e8f3707ee3d12008c38301361f6470380dd002119c60e781c7034d083e0928127041d0e5685a90571e9a445484189b922490e0e1e183c503670e540d987f507050e563fa83950365198e31c8aba8cb311ec17f91a689cb00349cd438987123292231c40d08c6116c2724651a6561ac434291588a9f155c2a7453f982a0c82255c4ab0a7d183631b8c748a97469c41e4379a71223cc1bc453f982e44fc256914a86f30de41bb8683288d146e5f88bfc8a03059c29f42ff91e64e248a742d985b2194417f4107820e0b6a261cb4b16fa0d0c4fa44bd832215e20c9c1930b09122e9008f57089a3c4a241c7030a8903766788e0701ba34f2046c003008e023400c4091811a0242043d459010d1166588839b16810dce3b1837288733de42b843e180120f82200c44b1ea50f868078fef04de3daa1a0c14920050cde1a083e1066e28da1f0c34306763192182c30507c21124225910a87c33eec2238fb6877b45649c48b30868303945e7834914210cde19e8a68866b0e4c1cf8c1e86270cd4189844709050cd687e910b08764412196c24b009d0cae52e8a6b0a2a29c2193c4ed09fe078a189d0f9088243d2182d0fd21f211347d942f9803a15da16fc0e50a36147c5084289892213f435e427585be0cb419b404f809e09d437887730de6480c9bb841f001611a43e841cb8396485213bc0a70146248a13ac275045a013a13ac04f250a482c13a829303b909d6901920b009e0024234867084c310ec868422d88ea18aa0f1c4ed09e213f44a7415d80b20ef4368415382ba107a030c02100c104de40686db09790446182923a81c7122c66440538d46167434e404f8012013c37680e305260444029813706820cd45df8e8c826f1fac22c8bbf0655014e02985fe82231bb409b8009009e11e4534891308d6291c05181110f361e7c414885b2406082c905820d083e00342d785d107fe10d44588500826f013c37680e30526078c1e187790fd6116419586cf177e050c8d3881b0c8a453c02c822d07c1038e02792030416482c106800d0b5e174423586cc809f1bb4004804f01ca2f4c2ff40c18c4242b2027c0c10dda013c07181e3068229b2071c04f0dda124c9a292030416482c5e9820d247e13b420f800d0b5e1744248840b08724582027c0c10dda013c14981e306820c9c5348a212406082c106800b0b5a107c09b891301c629c209bc15308da2efc20a40e3874a2f4c94493270a8e1ba419c404f8182038c901920b17a6083491f82750ba217bc9a090fb1f72443c80b804f04ee09bc871813704c241e213ac20d0ba2002437684c314e10576236841481c7002491f92148183002437687eb05821164060829306561a8447a8bbf103603446dd8bff2946196416e83ff04ea0a244f589df11f61b8c0ae40c18dda116416087eb018223d45df881b01a236ec5ff94a305ba0ffc07187050cb20be44ee89df072e07cc77942f983da148458a8b39168e0e5c46340e38fd6206c164827501c619643b5828913be279447d863703e202f46da854b13d90a263b581ed0a422c7c59c89410c6e02f46da854b168d) (ReplayFast.packedGroup 6 0x63c31782a6820f043c07982430462041c0fd934f03f60f943a0861923fe00c406b89cb042216bc2d88c11032a078c0c08bf522c605840b3803b094a08f4004829701aa266c046820905e6155a0f1d1ff01ae002450082970d621cda0cacead0af202b405487c6820f043c0798031048608c44e58107042216bc2d8819508e247541018181202a05840b284a5047a2dec0f1420383861fa20f1c0d707ed065601882110b6216bc0ca818122c605840b38165094a002411e8b7b05f5065606b80b5038602241ca87f30811041e079810f08ee00c414380ad042216c44e580eb01ce15e42b88173015218bc60a87c1020e3de400483f0821f043c07985fd09e203cc07580e7021e48242d885af0bfa00c40ca934f069e041c3ad8009134e013434e81e3081205cc223813a83c70b54167419581d6039c1db8375075e05cc054862f182a1f041ad8107047a4d948e6800913361cec06e935f0535043e07992090b6200c40d292eb076a07ec1a780e7020e02d4044801d08ee15da079c58b059a043c2788009021e03cc10788b5258e185432a8309008e16542bb40f388f218ac1668009021e03cc3139237061218520bac2b702961b22079c2cd01e504f695b847908c103ce08783b703f64d3c1a783db03f603b406388b508ee107c07981e307a5043e23c862b021e07d44f989cb027a0fb4101800907c208ac4d38174827b11dc963810f1e52090c4e5805503ea27cc1d788b51956076491b819506a604f48ce84f8827b4b1c02a8571083e22d400e813d23720b6c2ac86a2832b107c45a847906b60654190830f07b213e209ed2c700aa48dc23c841f0ae204f420a85b50d76011430086150d921fe415b82b10992052c4fc410f88f218ac1df88b5258e10dc0fd834f036203b413594590722043a21bc3bf1396090c11880d7038615d41fbc009052d0efe1df9357076d0efe2c5847713964b1c236841f076e07ec1a783db01da03142bc83bf02120f6630586ba877f0efc0aa43d5a68a3bcc3aa43bf89fa179c33f86d086bb4a442fa43598486482a087d4590fa6043a19fc3c30f960d62190c47b26ba105218fc04100c10ade1ea84948127117404982b714610c36834826d21b90bee85a90b1087642ca159cc11056616e408342f9812610d215bc53b086d09a637287d8823312cc7a1401b84d2006c2958cdb0232172489442979e7641240208269a1623cec08c90b6843343747b0823520b908267a2811921bd070e13482fa80c301840108d22832f16c437441958b261baa0c8c2972239021e2d885af010e0afa0b6cb5918020ac45ea413f87864b1c0d880de819b086406681e9131504ee86290e121360fdc80740ff967a18745a040d5a0ca09b486240bfa09e09b4821408da16a4364136906680df004405f85030322023472d833f01aa12dc992835b061a0edc0c481a3032a011c27380ff00de4ebc04784a081ff03540088191011a0cfc05f83b70346065425b835b061a396c0c480470dea107c0018125011e042205fc191011a0cfc06a8011096e02fc1ec87791cb60adc77080ff06ba1e94187830d00b218fc3218645077e27dc0b683b4817f068c1d586a4811b064406a80bf08ea11ac09f86cd09ce004425b835b1cc6065c1db812703120654046841b1b76129c2dc8431021102369928ad9078e107c09d84ff011a38e20cbc011017e2b640c880d508ea11ac09f8685259a467471c413f89ae068c17c919d0e1902fe06a83d90ef20f0c00884b7032211ac09f901b24e2398c02f868109ae068c6d58209017d04fe00884b706ba46dc3bc841f2036065c188813e81ab004456c80d509ce070c8a7846b0d0a0df48ac83710211070e00884b703860d6c28180d508d606440088ad9264a139c1248685048600d423d83210276459c43b8c14838703543668191260a484a0cbc4bd24e20c7a06ac19109ae116419f81c30a0603543b886d50dae0b7a06ac35b09ae469c72d846b0492107c8fe93d50b5a062c0cb80d488b31514281819109ae11ac00884b7264a0d6c12491fd0486107c2d684588a8b064426b81c380221de41e1846b08ea4c148ec8ad9264a15dc75981c3071e151207fc0ff069e0b5c1d592128a6b436433e90c08a071c9c1b0419189da13c428185350322004425b835b06c20f1c9928585028600c41e6419189e211d429a8011096e13b4281846b06b60d84992858502860d6c1e385770bc2064418484f88bc313e48ce826a8b0b11ac124813a8a6b004427886550ada02cc27c45038a0613c43bc80b31a7249a2281c0110ef20f0c235850300124c9435f45038caa13e60048614897b4c941328320819b08640668a368277107c9e68265027652a225bd325154503ce079853489673cbc1368f3a892b3d5c7a884451e250f7600b849507b90c666dd8318879b02cc0cd85848023004412492ce85f7192417d42eb930e336a008c0110c550aee1e684b682bb156c3be40cd83e20332008c15d002211ac6be8d2b05d633546fd41d19ce61dfa008c0b90ee211ac6be82eb172e13e42e685db057618240e881c92776482400842eb883e10542e88d8485bf1bec25942d5a016426417590da82bb0574334846b083e35f496785d1048618b4108800b082a1c3c1ad429b82960b520c9c0b3005e064a0aed2cf0ca61de42358009045a199c20f862502ba))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc2e8900f0db61a2c800871700a61a6c17685a30cde042a143c5d1201e175c1439002850b175c80184c50b7e174480786db0d163ff49c082e50d120a14143c44b1ed50a16801920b271a08c478f8621093d089e2eb9003098a16fc2e8900f0db616bc34d866f2012112c7b58447087a402c9d39006821740248dc810b05fa3fac113938d1e3d09861b584d307fa0034007828a81ef02248d8406384c2111421e844100c644ec2fe8fe080c70984222843d01ee3f3c03181832055018e130843d088a3f3c1428063222e0dc4136908880c710f42228fcf016a50140748f55021a1f6403142858fb20694a028d3908ca03a47aa9213205602d4031c14921f6018c90540f784c210f422285fd22fa272c20e89cd24fa105c2548f191fbe3dd47ea801f01ee13d40a58c950f22048c67f42618012433a098c6231889033e0b68130807700ec5dc40ad8d9602b2034c0cf00d1096e23c874a848f045c380402d83ea00b2057d3a70a6616e418484a5015e041211ec0292855075e004901083a302cc7ce41c99aea12ec70d41b5a4c20c6a0c9c44704c102361b880b3005e02c4045816d03264e749d181a123fa16c416681d109ce02343ad936123821cf449293dd02860d6c5d68312811b0684166939d03a2139c01780b1011605b40c993a3033e47f42d8920b011a2b1437892cd04924f7427f841e811b0b349ce84e723fa16c40e48143092206d40eb808c8457425485d82e5213d075e0eb87e8811b146c004808c83af0e941c58c35145a148461d41c99d1a1ba43f483a527120e2c5168c3b0a3230b20d9c55b0aa5054e38982e105de054a0b6c16d0e8a07242cc8183834213320b6c18302da08ac9ce81d70ea60f241e181b3133a14249bd8460836705b40d083c5078606cc703416d813208f4131822b273a0f241e18db7030605b44c683c5079238b46ff8e1f1b9e381c38c836304da30d44c18c3911ca2dba0b6c1831b6e026411e826304564e741e383c301ae091c0b68323270a2eb20b6c3c502da38b46ff8dcf1c0e0ba438c939e82db1f6404d816d1c8e38cc6e889b90e9a0924674416d8fb2096c0b687190e364eec780425b8136376473f8e5113721d341248cf082db0f241e1825b1bf20ba40b6425b81360f141e4828506c62dba123c23d0fb2026c70f8db71bda0a1406b8eeb136603a4684423d847a4e741e383c3236e4dec1af804e847b091c9cc823c848f4e749bd423d883a026c109824a84571d5c3a293bb0cd5089e11d88391ad508665fc847912c9083e18c84a284131bcc1048bd5070a2f1a104c393073e2ef20f0c5490aa22d020ecc547153e2cda0dac1650ca20dda0d6c03306c10656039804e8317117c18a84f700310606268842482c70c2c2934153801242720a2c533186505061248032827b07842d9873106fd04e622d841e81c31c44261833d0676280a066c0e11f42033200ac00f002a39cc309412f825e39cc16e412f8e1606ba08cc14122cd04560399236821f11e42e7801080df11e4037410986a22efa083c97510061e84418937501c103f63038c0a80d701ac8db401b87864d5c356801a81e7469c2848783276d03ae082829c81bf15a424885f90b321d1ca3340ad8826142a043d2e91b924a62041c623020d015e8ba80df039a019a01bc2d1043100ce031801b01e600cc0418037031607d445a8cab03b2107c01a82110fa2091c075403781e600cc0fa803700ad020e01b803301e6006c0318301158a11dc04184e124fa3a94272846d0c99020e0fa8057a58e06b201bc03701e6018c0c481f5006627cc00d835326ae2b1401a8211116a16b404381d9020221640a9403781e6018c0fa803313e6006c9ab8037158a015c1fe8bdf025e16bc71c94590369015e01b8226806703cc0fa8063005e039c01980a9010602b400c80571fb6107a079c01b00c604b442f846d1fb6107c3e88035242608441ee80eb8b5a054a065c49102c500760798a1103d62f3a00dc58b0036018c00e812d09ca214c0fa8477048600d47ed82110a1e4e1c91b85ad0b5e1aec065875901d60f9439e8ea481d703ac1ad40cba652042200ec01b00c6007423b80fd03f60f9407692c7041e1cf406280cb006a3f6c10892130b5e040435d876702a903f623b801d0952006c031823101ae0d6c1218fdb258e083c75993d5070611ec3a3874f06f618640e1825b027a0a5a01dc61104bd007600d8063258e22d401d8063006a08442d78243003622d475993d5003a097c0d886190bca0d6a00ec06327aa3f6c1da801d08ee15dc342403b83b200ec91b40eb88f6054a06acfa90896431a01dc0c50249006e08a8063005e08c423c80d701ce03ac07e8033008e020c0548c150c5e04bc1c3835b021e12a401d847f26aa18ac1598fdb042216fc00d800902320bac06a411582d2018a02dc41100b502de2f180b6821f015c0a241078c4231aa079c1ed03e6282205fc521268502d623c933880c703cc9d1806280b718bc02d4063821e03cc01882430462041c0ca81fb069e47fc1f2873d0e82186416682110b5e16c460884a901ae018c00480be80c7039c0c08063016a0734045811513821fa205fc0d5061a02fc09c8118840711e462141e3818e032c15286ba832b041c08780f30062090c11880e701d60b3410885b10952035c004829703860606054816189e2) (ReplayFast.packedGroup 6 0x67e0cf829504d205b6303816d0533160c2be847908d611d4051899684d30ab414c843f04d10abe2628136855b173c10e8417055e2d2415642af882e173c2c0857d055e3aec36d82e30a4620fc409842d1dba378a171c4a909923bbc6c342af883a160c2c082af192210140218d10855f173c40c88170f02210c410886d085a0abc76e8df0855f17742e185cf0b0215f436d85230be212a426486531dde4d9c6b942ad8b0215f47678ea90db6324440c88430a4612a42648eef1b150a660cf8d45043a3a6c36d822d0afa162c00886f1014626d214ac0091a6104de2c0857d026d09a60048e1684b7172c6e092171016168c43742479b8209168d78c90826f04dc6e042338ee630c20cfc62b08ea002423c8233043a02cc0cf8e09260a11ac2c1857f0afa31f49c48268833f11e405985830afe15f469c819f1c4235dc267846b1a321e2463e8c6f0922140211ac2af16220ab45bc423384b60dc210ec0091c5d075e2e08037076505562c185811909051e31091a0822746dc191804e80fb07bc5b640538eee19aa016c14700ed00ae8a9841e803700ac00d802d00a60e5c575405393c207ac23c8b271de611b458c402d8036014c23b802d022632841cf846d00f9044e00d805308ee1884016846d022504fe1cf88d0822704fc1cf860d022504fe0048bed080e0f02089c009073e294c1a2862112e9014e23b84790036293c1a28009193a3f74652402d83e607ac526402b803600ac016800900a6090c03980c90532096c39584770baa17cca028211059a19ec91b92c7001a1fc42b9815480a701cc0298f390462035c855939d1396428444a88110f32072c000405380e650144f983231102014a016c02b005a006a029c05314360c94505402d80b600b41e5847900e611dc236803303ca1bc41ea407d9de631ba016c07d043a03240399237005a11b401989cb0d3d01f603980330495016e1cb839f17cd014e19d832f175d00ae01584791716006c4fc81eb1de611b45c0402b80360e5c5a7401b80fa00ac32e8053171a11e45c5805b0bde2b74039801b250a08ca03ec07d00562d3c32e8053171a0d0c3568b8f02820a5203ec02b15ba0a8c01b405380b64d5c8db802b00b64d5c3ba8b4f08f22e2c0fd807d0012474c1f2917316ba014c5c78b670596187c98c407d8056016c9ab8add03f601f404c91d3027e00da03ec02b169e19745438113025a016c9ab8add03f6474c905813f1ed63c1411a8f668057016c0fd80c9005601f40fd80c926ae46dc90580ec80570914015802f01d901f602d865d00fa03240fd807301da075c00d920a83af07ec06480ed02f23f649428531048e0eac34a407d88f21ab40eb82e10c56002403e42e197ca4924651405b80b62dca14ac693221d016e5e4805b154a04b459183a3076e08aa02dc05b08ee312a02dc1f5019201cc170829513e602ac054802d043a016a170c58d00890a5623c8c4d01921884039865d03da16340fa800908da013c61e83570c6e050c4ea804702ce0a5216ec009060502be0eb86dd201901ee03d80ae81f701ec07d405380f6014a122c07b0489062e03d818a835b01ec0d6409180f602420a0c07b0281046603d8118806701ec019405780f6015a075c07b01d50b6603d83cc831f01ec0c7428980f60a2203cc07b00f100b603d802c85af01ec37042d580f6182a169c07b071d0b4603d86bc859f01ec30d42b780f6176a0a3c07b028d04d603d8134856701ec23f400380f6000a153c07b060d0a9603d82f6853701ec173421780f6085a103c07b040d081603d8204852f01ec655410580f60412145c07b1fad016603d8058808f01ec0234287814a124452c4269866a309c1c28c44820f07bc1638637017a041c1eb4263a1723e7422590b082933d0c0a4900e847f003c16984b4846f19a43154007a01a001c0eb4037846246dc1318269046e08c4967844b006d08de1318231046e08fc11a920320b508de1318231050e08dc9018f2a850f08c49018f5484d309a41318231050e08dc9058f06850f09a4118920b1e3109a6131823124163e0a131c23104d2098c9058fa484c709a413182312406412c967844b21b909a61318231047609a49058f7c84d3098c1189203209608ec22592cf209d098e1188f4124063cf413180310ef64f242258f4284c708c41054239a76e469c930422b801240020e4c58b002105b62e8862882a7027c53e409b82a608aa03ec621201d01ee166809b0fb20a1c00482691c0601ec1318d2f1bfe05b46ba807d280a38b203dc00900f638b49ce800904d2380c03d8e2d0f1637fc14387d90b8a35d417180f50ec901ee3ec8025001209a470182870b8a026c03d82391bfe21cc6e58e5b101e07241fd42698516002467282970fb209a4008844e84d3002404c816d01665014131817304d10a5e143809b04761f641e383c301ae4e44142428b84920cfa143c0091c4901f6268807c850b010401085c50bbe0d72113c05f2035066e23c89e882c308ec21440af8336022c29993a7015e0c242dc816082171c5c5144103a00209b47f7405388f20b5c1b682d9020632aa003c5d7200616bc26285d1201e014c445880f14ae370421e8f1f0046111c803900b274e106c80480072009014e2e8900f0bae400c143803100a6089c38a900b034a4a8c21e900680a70a142eb9003098a)) (q (ReplayFast.packedGroup 6 0x13548d38ee70e3a00bc6098cbb111e297a07cc05508d6048c2b6805508d6151c2be845b0a664d0c056806707f200a434587390e6a1cbc2be8da11d7e21040178c9d1942196c8fc871c80ab02b403383f9052a160c2bf857d18fa04a422580550a6615b463780f91082368202ac5830afa15fc63e8167015a0a5402a819e825315fc2be858318fa02b40338295087e04dc6c5856d098e31ba056c067052a00a42c1857d015a04a40aa843f089604dc7698d710b9a39042bc81a3087239dc0b68c251dba0d8c6f34155815a0554014416d815a11ac091415589c604de0338295087e11247654129815a11d4091c067052a10fc225862b1da502b605680df81f203ea03cc0df0e7e01e207cc16d052902b6056802902b200a403382950896075c14a8067004a3b8c7258ef901f212b494680e8815b019c14a80290b0215f48b48d61024602b40ac8d7117be0034094845b08d21434647844b095a3b8a094c4350b5e1fda056c02922d235840918bdf001a02b41078a1301f7019c14a844b08923bc2056c57f0b0215f49b280ad08b611a407d41238052160c2bf85810afa138c26e9365234e04a207dc50d194d02b62c1857f0b02469c63b407b814226aa03cc73d050d019e03d818308d618ac750829500f6048c07d817d02aa060c23580ad081600a42bf857d00f2141436180670ada32f430e8cb880cf05540c1846b0afa019c1548c9c80cf0a5403d81231b0203ec0aa8183015a102c2bf857d00ce32ec28f8a5e815b01ec07d8183052a048c0be80291d2e34948fb80ad0cee110c74783f5026d060e0aa82950306067e14c847c8307048c03d857d02aa160c6c080731486052c67a4155852a048c03d80fb02fa160c2bf846908ea08b4750815518fe1874641417d9b0205f423484770b06029c051892082fb160c2bf857d030631f4558817d1d2e15e40508491132e3a4c0398cbf19e9060e236857d014e028c49340fb852a16042be80fb03062b043c4846d014226920c1c5830b0211dc2348aaf0142265207dc07b0b0615fc2c080fb030611a42b58c76830716042be878908d632c43158e7d195903ee03d81231d2e03ec0d7847508d207e43158331035105562b5816703f206a2033c02909623a4c33d853300f23a842e68d0f0c8e119c03340fb8a8e06bc1c082950e7215fc2c0857d194e1e240b3844d08d611b40d48cad134a07dc2a18c5280f7048c014841d082e272c25484d900f6337467d8d05196e03ea03dc15500f632fc75741558052174c2bf85810afa361c6ce8d9102aa114440c866d1086148c36986aa8253329c2348c7682470a540948417024504de2268ea0825300a409487ad1d1104a60948e9b1922205c4108029026e3a3c0c1819f1d42075e14c80fc833f3a6c648878110da177474d80290b4a075c70741838252107a09bc029085a11146ef8e451d4104a63d6802881f732440aa8d1081f319d407c848e81d317141fd40438b8a3524644402f848a3af2014c0291396010c0178029043a12a420b8d4b1966357a03dc5810afa052c1b38154805f17f4014c21d005200bc6fb8269005f01ec014819f01f604a40748137088e00bc21d8ed2805f00bca154137805203ec094807b01d200bc0cf8ef1087a50ac76540e9805203ec074821d04de067c6cb84471b4103ee03d80290086067c10e857f0afa35147508e970e2a03ec4288dd50acd03ee0218d4500f6023410e8781033e3a840148e9708823a3c38a80e90b060554744845b09e231d2074c07b0052010c0cf80e91a8a3a8474b8cf5088208f474740e9843a1314074807b005203ec6858137011a365a09bc029043a009c20d8eb5048e3bb207dc19f01f6111c77c821d004e0aba07dc07b01d2067c223808d1b4103a6014812880f700a407d807b026e067c0744137808601cc66b40fb8052048c07d821d098a008410e8137088e3bb207dc021033e087477884cb026e3be2074c0e901f504a6021819f1ace111c6ac40fb9a16111c68a407b808635140748cf48053048c0148207030601ec010802719b901ee10e84c5026e3704406884305c6337410e84c5004e04dc6884029840e00a403d81a101f604a203dc07b043a131420d8d871966367203dc21d098a081c0748029033e04340138d27026e3be476f843d1d9e01ec1de4207808608746a282071a3e009c268826084df13442c0857d1b1a295a130c1371abd081e02182071aaa010c10e84b91abd081e02184d70256081c1308d4e840f010c69f84d70afe15f4299814508e6347444b8d2906f234d410383630b2630ba130c043033e10f46b3412b820204aa091c0091c1d01e6222844b1d1d010e156819f043a010c75084171d7e3be464885c30db61e0443681231ac9010e156821d0b06160403c826f1d36107475d8d110086101440c87871086111476782e304c212a425784c11dee3b7c1b58eec84c333b476f8261089a3bb2171c5810afa367477f8c9e84df105c74d407980f2105c15684451d1e4eac1378dde80f3087415686db0b0215f403c8e8905c6148c41f8835088a33b47548eaf04c2113475a42e3843a12bc2608eaf1d6a09842228ea880f31b6c2e385810afa32442ee88190f02210c43685230bea12a426484c104620b8c20e80731b023a5c03c923885c708c42d342ad843a0094157819f08963be2134c4c50439) (q (ReplayFast.packedGroup 6 0x36648ac9305001200c423c86672856043e104810e836b00c423c80090c861d243a08d99002250ac69c92cd0332001c04694051a7228041c0938d23a217fc2788c9b18e6313c77a89a0823308ec14240fb838a0462035c76d01f5012603580488257135c095419f802e08fa0cec5d30d5104a626e812882ff16dc0bf40f381e6141a08cc1d5023105b6158866281270b5404940bb85be0c5c05d415f82be2cfc23a8b43168e11dc4a080a313d607a41dc8469163d057e0b6858d0d422d1c53f815f168611e44a081878dda4cdc0dd8bf310ad057e5a3816d02be29fa0b6c16d162a002409f8b4682db2d1c0b683a501c905b62ad816d1686061c9448940830f188c0c3800908f24c4a0c3c38107562c1c5a387610c46156c9b488a310ba27ac0f6817c82db05b40c341838ab623120bec761128d05b623c894103e22d1c0b6877922e649a45af8b0682db11e44a081f1168e1d842ad859110c220141918b1526e603920afc3a903ce157c30f82dd0e6626da097cd13025d05561d68a71067a285a091c5c50245050614f8311008d01b60ee80090ca642ac0a082a700d9050685785d100120b341068b57214208c424f8f3880db057c5e9800b240e0e34016806c827b17248c0886d0c424c2209bd20b280a050209ac009216d04c61b493b0825319ec5ed412388aa2fec074411d85060362003c007083d044e23a8a4f189a044c19187510692263c651411388d211d408e838102262ae41be8388823b11a423a8c7108ee267c05e8421023a200c41884570e5a4b6208ec47508ee267c0f783cb130a0f3a089c3a11949043e85990b1087a42e203cc56900f103f619981ae81f71da43b18cca81f302a460a82d6809707840258b3a817701641b7821680ef25445a085611649014693084fd047100b63b8864524e201dc01685b50c1218ec8c58051048603e203bc0fb0c8a1dc493880770de24df41028a2b0d86478c3b8927108f214e4304918b2482048203bc0fb0c8a1dc4938810f056e1b5c03b80bb0c12090c8c540fb8ee20d9207cc1b90de100b63b88539021e00b2077c3a11c1903ae303825281c300247ff40bb8ee219ac02886090d4e01da04dc2310a4e00da02fc323030e03ac02f80bb0135033640d84150bce06d204dc323075e082400490bb216e17b436e822b01ca087c04d40bb81de017c07581130646061c07c932525ee0384066800908f223b405d8323152e11d419b85ff0146039403380090ede0e5c8b540cd842603ac191818701de03e4004847911da044c99292f701c202ec07d8381014611d42358337019a1e6c3ce879f0f9e1f2440086c1050243a409840fb81de03e456c811306464c9497b82cd0012456406c80950c2903e60b280ef022619a43338323071a088c69585d1027903be191818701d62eb202fc05f01d6044c1918187175a229c906940527b204d49ce85d5042219dc33c831d244e00340ce825f1c71017e9ce8323030e03ac5d6805f0e9e50149ec867280bf18fc32180eb00be1d043a786ad0ada137c168852f280a1852075c0eb01de16e4191853881df03ac19180ef0b6a14e2077c0eb06461bc42e886af064603ac2e8937d0d8a044c0778af319a6002ca6140ef8646061c075937d0d8a1bc425485390c120fd43a380f927461b4c08982310ca605cc51581cf038e19c40d482bf09be03bc004802327062a740a6811d123a166a07cd3bb01d70c8c13840df939227b41a48b1681bb07d413d8387035e049c39140b98b0e0e948fc91128113460c862404d846a0aac49e404b8ab62cd2024d3ad00960122008d3a304e2013412493a301d64dac36a80b90021013606f80eb0c7e190436a86a7236e004620f85d30055001e6cc841708f202240088e730a4a05cc07c846b083603ac1b88031280a0d6410880b100de16b42d88085082a03ec1ad82db044e269c003804d0296037207dc14305ae1962044c0f908d6105c20d80eb08f20cb493080fb001a02140448d99252608e49db84ff10360b6416b93d909e20bfa07dc479159903e623c808c81bf1dc406f40eb8b1e11ac3e894051545037e9d1866a8093012416b40ad89163c8a03dcf39214e3ffc22990a280cf25dc2de85170a42315a014c02907cd015601488668087143c25a402f8e7a38e2014c02f280a00a2017c02f01f2010c14a8067004a160c2bf8581095a01542448487000a1674547840480ab019c07c8043005e12b414a80250b06160441b8787102a20349878402805f03e4021802900f6037c02a859501d602b40338d91098e00bc76f40f9805201ec06f80550b2a03ac033829508ea18ac07c844b1dc503e602a84750c5602b4033829501f2112c6d040f980aa11d4315841b00ce0a5465f844b1a29010e014807b01be01542ca80eb015a0a5403380251b0e3abc26380431d7503ae299830901d5037e06f807b852a019c21f844b1da608b402ac57f0afa015407c8ac30b0631f414a846d00f503e614a80a7052a019c2be80550896160c5588581158203e405683f901f6048c315840b0a66368475f8841005e3be207dc0550afa160c2358ab081f3015414a80f908f211ac2c1857d156202844cb40f9805204dc07e80fa80ab03e407d85d900a903e602a85d9015a019c14a80f91c7a112c6d08ebf1c7a15f42bf8581194e151c014868b0e6a1cbc2b88cbd0952) (ReplayFast.packedGroup 6 0x8dc05d832c80af213c643401180222ae402b899f013e0024096827f01fd004652780c3189a2f9419d8011193a329402b899f03d201f43b989450b76326203ec0c3189a015c4c2807c8023163405e81f7268a037c8e9809b0021037e9a280df0c0102f6626810917c902660f886f880fb328c527834900ae267ca138ca308d231c405e822d0ed20f2c03e80990226272c30a40c380ae267c05180091ab618ac7d3920b03ee4d3c17086ad21c1015e23b8009020e015c2c58a4f003632740f68ca51ab611b43b0855b0b2231c486c88550c7a030c2b887cf037e0a34614824d1b51041e5278c4d17ca0cec083410992623292083c009194a11dc7ee8c9c80af293c02b8109020e3132084c05717ca293c19c8343022d015e23b811b189a07ec00d8283268a18049ab81090022015c6078009042a09fc0968fea82372ae423b8c9d120e2f9208bc01126ae328a083c33b17c9037e1aa901281b70b340e440d389e204cc00d40ad8012187c0a4409d80f2475434040898baa4782043c305029a053c0564079813a064c044401181be2c9c4f48b4515e2147c28e815f167a1dcc0088381074e0e6c53e9269162500465a289e901be2c9c0088afb15e20ca428e8b3d00f2045c28f815f0ee61a640698b1301b629f4083856b166e252c5828469045a0eac58e837d0456108c272808722461eb40c8410781a62c4c4f480df164e14743ad8b3c81a72d144f480df164e004457d8af10652147459e8079127e045c28f815f079606141ab8a7d01c24d7c2a381a3020d004606f8b2713d2034c03c893f13d22d14578812f1626061453e80110ee627a45a28af1025e2c4c95987fd1112046c06f8b270d324d7c4a281d8825f00440ff91d301be51ec4f4411b968a037c5938af113d20e041d3839b14fa2c4c0de80d2820f2d144f480df164e01e449f81e9111a147459e87fd111243b42b58b37153e1a2c1198513165d03fe0598f6a81bf037c008cb3d168a1d8403c893f03e20b1400880a302fa041c42b886114fa1f24444880501fe09f499a8bd726d2093459b8b131b522c12083c55f030d03fe5a283a515e1037e03c893f13d207a407f875b1626037c53e9361168a180c2dd814081ff15bc53e80df968a2bc403c893f01b62c4c0c289e881b705cc03c893f02a6036c0af80df168a1d74059862b058a00442aa8fe30ad22cda06fcb2701b6057c5a28af102361ee206dc173168a0ea406d8079127e054c00481ff170634e431582c51f4d036e03c893f02a606e203cc07914fa2d140cd8477167a157c99b88570f6207f45784079968a01e4589819b01b60e041d58b050dfe11dc9418b3c81b701e458981fb033647fc1f28b3d0eea06ea069c51f02bd01e60ca8009064611dc59e80111139002e0058013044a239a03bc5ff1a85015631c846e809b154454f404ba5ea1212008c0db0a8e07540088077009601342b0894303f211d45a28b83162e057c06f80d2809b012c06d801100ee07542a38b0b126e4d7c24b8475164e041c2348b188097004499d80768023151c008875b01b600442a3804b02ce07dc0e88127041500462a380db03aa00442ad8079009603fc588876307de015437b8733259a36cc21087eb162224f402687d7100620c423592a71635015603c80110ab60fbc0ea80ff16221d8c1dd893d03de05440b8804d0fae200c3fd87a11062015435981a906e606ac56f8e4908864c1c09741ab8d161dc43228ac500b106a63b1855b035105c6008807903aa156c025815107de2c443b183bb127a07bc0af848d111a1fec02a86b70d6a2be45ff8b2c82a301e4008855b07de2bbc06d81d5009603fc588893d03de05440b8848d07e6185c56c8db30fd505462ad81508353113476381a8809b00b4026415182a206a60168ade82a318f4097c46b163503fe5888763127a07bc46f88dd01fe2cf41638aef07de1f5c4e188010e6618cc31a887f0a9e0dcc32f868f0d2e08a203cc0110aa2075406d9361025e0504587807902be277428c8b0c828305049b0815f02a206a40d5893b00f252320d5c1eb0c3a4d840af8107058e25d4399854f08d22ba20d4c61d11f60b0c4eb81ef0dde153a0a8cb3700f225520a0d361052504be4e380da8023075406d894300224d840af8151162e037c0698e231689034e08384691641004606d804b02ce151c0ea81d715ea07dc4a18b4103e214b40088b45035206ac1d580090c560b14584812f2136028c962847d05962b94069864f02822bfa0d5c1f702ce25a408781aa8353075c37e89ed15ea07dc296832305220ca41f18aff075604bc528401183aa151c06d804b03ae27b45a081a9002206ea0d4c1f702ce48fc0d441d783ae2d144f68b41057a14845ff815f06ae39ba0ebc94310ca2c5c15e849117fe1b0c13a94bf020e2c820eac4770096036c2a3816703ea48fc0e8d20b0351036e15c84770572151c06d875b14ee26fc0e8833b14e9074648b847514fa041c2348a7881b70ae42a38565128602843ad85fb162e250c2348b2101b611d45a241bb8a42057a0dcc00903a106d6019923e8163122c058410f826e0232058cf1708023d7a042c42724623692029c4790166002401884792856004416681b504224e8c2d88ad900a6406c73992e70162021408782bf05ae050c2d5883c821f479c08741b5859a1d240da86452976)))) (q (q (ReplayFast.packedGroup 6 0xcb400386690ce2016494980508037036c2e8801b1cde08b42bb84171055006e20780db1cde124400d85d11dba18b43038483039a073c079832c803710649f084ec801f036c00792cf0836092c20b8264801f036c007841b009d003e334800f054a094a007c0db1cde19a433387470d9e1b1c27e859f04a6182420d824b01e6071c8e8800f1c71004604982f88017162c23c8011003600240a390ad08f2006c0a3803308ee007400480110b160b34039800b17aa2ff46008a1702aa0d141978af517761b14110804316b218e402a814f0a3a02f44ea83810386122c02d806b01b9010e2c580730192476c44080470291002e23c801b028e00cc00480110b1611dc0398043019201141cf88d109f6096419b8a1117f21b148ed800b110202b4023c0cf01d9011600d8033001211e40a380430b1611dc0398bcf17a22824052855b03ea27cc05681a121b1010e0198477003a11e406b8043179e2f445a5855b0c720b72021c39f11a2027a00dc0090022162c00d80430c4642b2021c01b002200cc2c584790086020c8564043803611dc23c8043198e227408b80df0a8e15240264043803600442c580c0803700cc23b847900361444021833b064a0e5c05a89ed14d629bc5118bed07d6020408440438066144423b84790106319c58b8c6b147a07b41948c0d0086145c4ea8c5901522ffc0ae404388f231ac318863903822dfa00dc03308ee11e400d833b008613ec12c8c63008a18c431c81c116f1011600d833b08f200cc23b804318c61d7c19b82590d8a13ec0088221074a188c8fd866118b6220c43d87b5111241c46258045154e15940fe4045802200cc2c582cd00e615b406e83af033e0e1c0a780b08087006c19d83a50c4600cc23b84790ab607b428e92d5223e044439982dd0fc631745ff820280370044019847708f2006c51c8087146e156c05c868b0dbe1bc451d401b874a188c008803308ee11e43b188d109f6096419b86c50442299c00d858723f63bf4441887b14be06dc0f28831111241c4526856d01ba0ebc332819f08420e1c96580fd1486049422e845b00d1006e3188639038227fa008c13708f211dc00893430012010c369858b059a01cc06b8fa7014e041c121919702c62f4c09d4011802211e401980830012162c23b801b057643640198011003611dc02280a5008601ac02340a998a2147451e4047801200cc23b80450ae2162c1668073116a183c30a401b8022029400d856d008d029623c8033010600242c583b7038642e2023c01b08f200cc00880831542002423b80471192080c236864b0c6e19842fb888303da056c51a404788ee15dc004858b059a011c30a806b81ce02ac054862f031d011e23b8577026e0c2408a401b88f200cc00880830012010c2c5801b0ab6436200dc4790066020c004847718d628f446481ed08da311431b854d13aa2ab4023815c802300240218323006611dc44e8fdd176e151c2a4806b00220e5c0e1805b17ee011c05e401186462edc23c80a5003605b400840a5864622742ae85490b1604642a38fdd0086013455d8b930c62029405d846d190502ee3618047262e116c55a40a5859a01cc236841f0202467493081e30541011e0198046809b00cc23b8479009901ae004803308ee11e46ad8621009b03fc05d8cc1008f1b0c052849101f64d941d7404388ee02fc0048073006606b4356868b06b60d84191847708f2010c02380c5073e01ac1e887fd1112158c392871f009a32e42b286f7159636cc24940c58646162c0398033035a1a2c1b0835b0d5a010c0238009114e0b3423b8479179e318c2368c410c6e02e42a3809c808f00240198fdd008e14dc0048fdd008e156c01984790a4228e405c808788da044a023c55b006611e40728a3b18d20e940f680b90e66060a021c009006611dc043804718da22740218cc2810f0024019847708f2331c6338bfd072e05b455d8ba5010318c40e04047806611dc2908009147a22740d9804397fe038a019c1fb0066010c07382cd00e602049398fd9065a1cf4a02803126de011c1598087050605e407b80d2810f48242d68031045e036407c83150569020609b8032808705a408783de806707ec166807301da06c406280c70066107c021939d0369010e939832d0e7e4edc01a8042806707ec039803301da4b1c45a811b0b160b3404084f9018a07ec14b86b8810307ec03980ed018a22d496382970b160b340ab80090c2a0204340403383f601cc07680c5116a4b1c14b81b10236162c166812102ea10d421988a700660cb40438533047100ce0fd807301da031445a92c7052e10cc096811b059a11dc0198655058104be7ac8f550bda3c82090c073024104b601b823100e6482c0d882a282374d5c0fd91d300e60b3420f9175006e4d5c369858b059a01cc23c80d700120b140834119859a151c03c411788f24dfa089c637145d02ee09f847915a602ec6e2411188f20044555801a821307cc02a855b1409041e86e8f43209e0464862410188ee03fc080897503d607cc53541018c6e18e45c340ff88f21fba05fc479016a02fc6a140e386564d2c07140eb914e1b6421882f90dcd032e065804a80c7018c8a040df94de329428e8cc6818704040889234817b0ec450b40bb88f22b4c1ce8c6a813f2f3c10c805516a501f618280eb0695003e579800f16ae) (ReplayFast.packedGroup 6 0xebc2b781f923820624093835b08d21cfc39e837f233a00347b181250122050c166819723f9004600d8009000a188c003801b001200143108081000e003c00d8009000a4a140088d4323fe000c0518704801f003c1668007001201c400d800526860c8c9c6841f081a102c0098083113a151c27886cd021e00d48fe91970b621cac374816f0056118a009c0072686188c0088d430a2a188465a4011800e0d441aa809b0589003e0048007003600143788076800b00147a18743209e00147a182cd0022002c7d390c5004a4e34856800f059a431400884ad098a435409490e0800b0b340024011859a00440028f428023107480790c500224e348564011898e009c86e81230e86413a007c12321b90016862800500161854340800f273a438452b8809101a202c3c088430f0a004486a8145025609aa008d0dd000e1b6c04e9033209e4324240845b09e617a4038400f898a12b4870815921a90016009900f02964314263802100220fec007881121921e6486e800500ca08c401b824122ea42b417e830b0b52426c04480f51f4e028463d4005a18a131c0a5800518f605cc050804f1f4d004e003900f02964314263802100ba025c00883fb00c20c7c408880d000a413c3cc884318f6000486e82310bde090493d8529010e209413980728023093c86e400f87fe21a2006c013056614fa003c00d000e480a006c00f001200340298614801b001c106820b0b5e00342358434800f014c00482cd000e003c2358011233a462c121925d000e11ac008919d2316086c0168019175900461668010800f0b340038009002a11ac23a800f002e126c21a808b00d6229c037868106b601f42a54017805e001c004801508d6467423a800f001a004c10885ad227a005c8d3807d0d01005e00b800d000e002400782110b62175416d806f008e13940b9813b01aa074c02183e10c46162200ac0090023003c30a400788d6001c017800908ea0154007937d0022107c2eb80150bfe00cc02f8022806742b47cd84452149008e3908c1b24fa072c0438a6913a229c498f88bc802b00bc008841f139600e4003800908ea012400787ad09b209440e58c1b0a7a4fd402f80448023001c004800f082e1852003c033002a11d401180110ee211ac210802f04960024031800f000e175c20b8707007642b47cd844d00ce42a444e927d0f6601ea01dc21302f61b8c1478056800f00cc017824b08ea001a019c02f0046011c0088771002a11ac125800908ea01249db8131083e175c019927d09be072c02540338bae00cc0e5803b033a012e2ff8a3b13a229c40778a68807703ac275403389b615040b59212804700443b8846b005e092c00480230262017c00790ad1f36029c4e5844d0ada42a2011c015005e002423a800f00be42b47cd844b2142175c20b8707089a42a403389cd24fa227403d4011805e11d41258015009211ac03c849b0026069c0088007800e107a008c46b00f2126c0478013001a015400882d10bae272c046852d2396094401d809f03150056235802f0496015402483cb0ef2490c8e8808b023e0b540e2849b0026005c0d3828b24260bf40348015008e12a41668033001200bc0318231001e194c12780a70046012c2cd887310ea203c3c783fb069a0d04097404b815e1b747a280852195011e0048475001e272c2bc804b0a69005600a93d8808b151c03684ef08864412017c41d00aa003c02c846b00ea002412480470c2a1a0404a826b008a4f54017805a80b3092402c40a7801e497203ec46b0a66195c037857080c70b34029846b001e018c8ce800f0b4101a620d84170bd6116c24091a701a21b3c10d800708ea165c05b82890535001e22d8069003601c4003845b00e212048d3807d00be032c004853480d3116c24091a724c60334068801b08e601a414e85330512477c2c98071064e017c004925c80a30edc02883ae80230b54008409d8db60582046c00f0fb5022e007901a80f3003c3354049801e2b6201dc5b102fd00c611d813c805f1de4017402b812a00ea00cc00f10450056353842e80070024001804f021e17f40d284f109d2066406d8079011600540248139059e229c04e401589320c24082400381b6013c0d285fd021e01e4045818d0332023404e85af002a0124015800300620062024c049199d00560d281990029023606d85fd009e069403c938d0271002e005808c802b002c00a40a580160dc204fc00b0401025e00589108127002c48a40878016244a040c00b137501ce005890480e3002c23e406d89de11342154045a452076c02285a080d7003c9b540698d0e347202dceb305a6185202cc00f04e10156007932480a30594394404f801602ca026c00b01664e8c1668009034a01340458078809b002c566403b8cca00ec12e9314808f017c20e846b001e11e40048047047a2caa023c00f289201b2022c1df0bda0f82021c00904ad00ce007857a803b090c0b1401b8c56003e5ab82cd083e11ac00780db24c2106c196400f81b639bc695801b1a1e0074116804b0af211e40598d2b001e17444e5862d0c0e00cc09984ab006a030a019c47901b609dc7e180710731007600d8d2b081608b400785d100a6272c76e82670c5a2bdc30393bb035e025c00e8ea50ae212749e5401ba776106c695840b0ba23b741338af70036105c00ec0db001e)) (q (ReplayFast.packedGroup 4 0x3407090af21420134855909f05da042a006c01b00120014191800712e21bc40084007a80a00060048001003600141668017001a00544d38035270e1a440008009059a006c0028017001a005426280d480030004004939d1ed6006c00282cd001d000600d801300020024003401380020434004814d059a006406d938d0026001200cc2cd0012006c92e401388961a72003c0050146004a000c009003600647cd814d000a00047d486df0de2001a000c0091b3e000200cc009271a0002009c0930c3e004a003c00704f1005e0038146802b001c6ad4013800e025a000cfa51e16005c00080130f32204444a8014802f131c00ac2cd1f3d00067858fa5002e0b3478587091a5a3e7c00080151f35000600f80e910161e14406884310221e642e286e3048212fc2948b85000201fc3b581e7007a00fc01481770131005e7d2801f1f521c1412a8f99003a3e6c16682f10482096c7cf401584862f4a009c03719263df2008c0071a85003e2259002801b001c00d800f001200140088083072e00346a19361009e0edc1668262801b00242ff8007001e006c00480050022020c1cb800d0026000c381401380120144381400d800e006c00480050022020c1cb8703000e006c00480050022020c1cb833d068e1ffc3ef810d05ea0b2400786d3076e) (q (ReplayFast.packedGroup 2 0x3e905800d04864e3490485af046200249d18005000e00440078f1f201a3fac081804100620474670401180123d1486f9051217601040188ce104da0a0c608906c801f0604405878510120fa4905800d048608c400493a3000a029400b82f3026a412483185df08521a34078400d80124e8c0028007059a) (ReplayFast.packedGroup 1 0xc00580008007000400280030019001600493a3000a001c166800f2006431c85882f3002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32948 : (runProg 6 (evenMask 217) (s32948,get4 s32948 0) p32948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R Z7084 u88 88),(R u1 Z3 1)⟩,⟨(R Z810 u76 76),(R Z4963 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1784,(R (R Z5585 u90 90) u126 126),Z1784,Z1784⟩,⟨(R u49 Z2719 49),(R Z6352 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3830,Z7436,(R u1 Z206 1)⟩,⟨(R u22 (R Z1102 u18 18) 22),(R Z5072 u126 126),(R u22 (R Z1102 u18 18) 22),(R u22 (R Z1102 u18 18) 22)⟩,⟨Z2084,Z5830,Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6525,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4738 u76 76),Z7658,(R u65 Z441 65)⟩,⟨Z1362,Z5247,Z1362,Z1362⟩,⟨Z2231,Z6000,Z2231,Z2231⟩,⟨(R u63 Z3140 63),Z6710,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,Z4847,Z695,Z695⟩,⟨Z1500,Z5481,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6131,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,Z6921,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,Z7126,(R u1 Z39 1)⟩,⟨Z951,(R Z4989 u76 76),Z951,Z951⟩,⟨Z1871,Z5656,Z1871,Z1871⟩,⟨(R u38 (R u22 Z2769 22) 38),(R Z6387 u88 88),(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩⟩,⟨⟨(R u38 Z262 38),Z3877,(R Z7502 u88 88),(R u38 Z262 38)⟩,⟨Z1181,Z5135,Z1181,Z1181⟩,⟨Z2131,(R Z5849 u126 126),Z2131,Z2131⟩,⟨Z2990,Z6563,Z2990,Z2990⟩⟩,⟨⟨Z484,Z4760,Z7710,Z484⟩,⟨Z1393,(R Z5291 u126 126),Z1393,Z1393⟩,⟨(R u44 Z2261 44),Z6032,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3200,Z6738,Z3200,Z3200⟩⟩,⟨⟨Z715,Z4887,Z715,Z715⟩,⟨Z1516,Z5503,Z1516,Z1516⟩,⟨(R u49 Z2514 49),Z6163,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,(R Z6951 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,Z7172,(R u1 Z91 1)⟩,⟨Z990,(R Z5030 u76 76),Z990,Z990⟩,⟨(R u38 Z1932 38),Z5728,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2837 127),Z6419,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4044,(R Z7527 u88 88),(R u15 Z318 15)⟩,⟨Z1199,Z5179,Z1199,Z1199⟩,⟨(R u44 Z2148 44),(R Z5867 u126 126),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3049 127),Z6596,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4782,(R Z7766 u116 116),(R u79 Z556 79)⟩,⟨Z1409,(R Z5309 u126 126),Z1409,Z1409⟩,⟨Z2344,Z6060,Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R (R Z6803 u88 88) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4906 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5526 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),Z6272,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,Z6984,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3764,(R Z7399 u88 88),(R Z163 u36 36)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5048 u76 76),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u104 Z2009 104),(R Z5746 u126 126),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2883 u40 40),Z6472,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R Z377 u40 40),Z4248,(R Z7566 u88 88),(R Z377 u40 40)⟩,⟨Z1289,Z5219,Z1289,Z1289⟩,⟨Z2180,Z5968,Z2180,Z2180⟩,⟨(R u44 Z3088 44),(R Z6664 u116 116),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4819 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5440,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u38 Z2365 38),(R Z6092 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3267 63),(R Z6881 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4930 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1654 u88 88),(R Z5567 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),Z6312,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R Z7031 u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7089 u88 88),(R u1 Z18 1)⟩,⟨(R u82 Z906 82),(R (R Z4968 u76 76) u90 90),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1789 u36 36),Z5605,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2733 113),(R Z6359 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R Z7450 u116 116),(R u65 Z226 65)⟩,⟨Z1150,Z5098,Z1150,Z1150⟩,⟨Z2105,Z5835,Z2105,Z2105⟩,⟨Z2961,Z6535,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),(R Z4744 u76 76),Z7677,(R u65 Z450 65)⟩,⟨Z1367,(R Z5257 u126 126),Z1367,Z1367⟩,⟨(R Z2238 u108 108),Z6014,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),Z6716,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z703,Z4854,Z703,Z703⟩,⟨Z1504,Z5490,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6136,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R Z6932 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,Z7133,(R u65 Z62 65)⟩,⟨(R Z965 u81 81),(R Z4999 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z1879 38),Z5690,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6394 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z275,Z3881,(R Z7508 u88 88),Z275⟩,⟨(R u22 Z1186 22),Z5145,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨(R Z3012 u126 126),Z6571,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4765,(R Z7730 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1397,Z5296,Z1397,Z1397⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6043,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u63 Z3232 63),Z6768,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z719,Z4892,Z719,Z719⟩,⟨(R u22 Z1520 22),(R Z5507 u126 126),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2518 49),Z6234,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,(R Z6958 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R Z7309 u88 88),(R u65 Z115 65)⟩,⟨(R u82 Z1010 82),(R Z5036 u76 76),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u38 Z1942 38),Z5733,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2847 127),(R Z6440 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4069 u76 76),(R Z7537 u88 88),(R u79 Z334 79)⟩,⟨Z1235,(R Z5186 u126 126),Z1235,Z1235⟩,⟨(R u44 Z2152 44),(R Z5871 u126 126),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3057 127),Z6608,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,Z4801,Z7817,Z579⟩,⟨Z1413,(R Z5418 u90 90),Z1413,Z1413⟩,⟨(R u38 Z2350 38),Z6066,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3254 127),Z6816,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4915 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5535 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6288,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3528,Z6991,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3773,(R (R Z7408 u88 88) u116 116),(R Z167 u36 36)⟩,⟨(R u22 Z1080 22),(R Z5052 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5750,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u104 Z2899 104),Z6488,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4416 u90 90),Z7628,(R u104 Z392 104)⟩,⟨Z1295,(R Z5227 u90 90),Z1295,Z1295⟩,⟨(R Z2184 u108 108),Z5978,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3110,Z6672,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z656 79),(R Z4824 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1471,Z5450,Z1471,Z1471⟩,⟨Z2375,Z6096,Z2375,Z2375⟩,⟨(R u63 Z3271 63),Z6886,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4934 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5572 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z6320,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,Z7036,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7094 u88 88),(R u65 Z23 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z4975 u76 76) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u100 Z1800 100),Z5636,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2744 113),(R Z6364 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,Z7488,(R u65 Z237 65)⟩,⟨Z1167,(R Z5104 u90 90),Z1167,Z1167⟩,⟨Z2110,Z5840,Z2110,Z2110⟩,⟨Z2977,Z6540,Z2977,Z2977⟩⟩,⟨⟨Z470,(R Z4748 u76 76),Z7687,Z470⟩,⟨Z1375,Z5264,Z1375,Z1375⟩,⟨(R u44 Z2245 44),(R Z6019 u116 116),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3184,Z6720,Z3184,Z3184⟩⟩,⟨⟨Z707,(R Z4858 u126 126),Z707,Z707⟩,⟨(R u22 Z1508 22),Z5494,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2478 u40 40),Z6147,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3351,Z6938,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3686,Z7150,(R u82 (R u65 Z67 65) 82)⟩,⟨Z970,(R Z5005 u76 76),Z970,Z970⟩,⟨(R Z1918 u102 102),Z5702,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,(R Z6400 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3886,(R Z7512 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1191,Z5168,Z1191,Z1191⟩,⟨(R u44 Z2140 44),(R Z5859 u126 126),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z3017 u90 90) u126 126),Z6580,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4770 u90 90),Z7746,(R Z510 u90 90)⟩,⟨Z1401,Z5301,Z1401,Z1401⟩,⟨Z2319,(R Z6047 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3237 63),Z6781,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z723,(R Z4897 u126 126),Z723,Z723⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5515 u90 90),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2527 113),Z6242,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,Z6971,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R Z7319 u88 88),(R u65 Z126 65)⟩,⟨(R u22 Z1031 22),(R Z5040 u76 76),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5737 u126 126),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2855,Z6450,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),(R Z4093 u76 76),(R Z7544 u88 88),(R u79 Z343 79)⟩,⟨Z1260,Z5190,Z1260,Z1260⟩,⟨Z2156,Z5918,Z2156,Z2156⟩,⟨Z3068,(R Z6620 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z586,Z4807,Z586,Z586⟩,⟨Z1427,(R Z5425 u90 90),Z1427,Z1427⟩,⟨(R u38 Z2356 38),Z6072,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3258 127),Z6840,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4919 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1628,(R Z5539 u90 90),Z1628,Z1628⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6298,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3538,Z6999,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z179,Z3797,Z7421,Z179⟩,⟨(R u22 Z1090 22),(R (R Z5056 u76 76) u126 126),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u104 Z2065 104),Z5820,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2921 49),Z6496,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4685,Z7641,(R u1 Z408 1)⟩,⟨Z1304,(R Z5232 u90 90),Z1304,Z1304⟩,⟨(R Z2188 u108 108),Z5986,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6695,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z660 79),Z4834,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1481,Z5456,Z1481,Z1481⟩,⟨(R (R Z2395 u102 102) u126 126),Z6108,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3295 127),Z6891,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4953 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5577 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2668 u36 36),(R Z6339 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3593,Z7070,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3647,Z7116,(R (R u65 Z34 65) u81 81)⟩,⟨Z941,(R Z4980 u76 76),Z941,Z941⟩,⟨(R u100 Z1848 100),Z5650,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2755,(R Z6372 u88 88),Z2755,Z2755⟩⟩,⟨⟨Z247,Z3873,(R Z7497 u88 88),Z247⟩,⟨(R Z1176 u88 88),(R (R Z5114 u90 90) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,Z5844,Z2116,Z2116⟩,⟨Z2984,Z6556,Z2984,Z2984⟩⟩,⟨⟨Z476,Z4753,Z7695,Z476⟩,⟨Z1388,Z5285,Z1388,Z1388⟩,⟨(R u44 Z2252 44),Z6026,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3196,(R Z6728 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z711,Z4881,Z711,Z711⟩,⟨Z1512,Z5499,Z1512,Z1512⟩,⟨(R Z2503 u108 108),Z6156,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3359,(R Z6946 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3703,Z7168,(R u82 (R u65 Z71 65) 82)⟩,⟨Z979,(R Z5009 u76 76),Z979,Z979⟩,⟨Z1923,(R Z5706 u126 126),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6410,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z4036,(R Z7520 u88 88),Z300⟩,⟨(R u22 Z1195 22),Z5175,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2144,Z5863,Z2144,Z2144⟩,⟨(R u63 Z3031 63),(R Z6590 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4778,Z7758,(R u15 Z531 15)⟩,⟨Z1405,Z5305,Z1405,Z1405⟩,⟨Z2338,Z6054,Z2338,Z2338⟩,⟨(R u63 Z3244 63),(R Z6794 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4901,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1553,(R Z5519 u90 90),Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z6252,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R Z6979 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,Z7351,(R u65 Z130 65)⟩,⟨Z1064,(R Z5044 u76 76),Z1064,Z1064⟩,⟨(R Z2002 u40 40),(R Z5742 u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2877,Z6460,Z2877,Z2877⟩⟩,⟨⟨Z356,(R Z4112 u76 76),(R Z7562 u88 88),Z356⟩,⟨(R (R Z1283 u81 81) u90 90),Z5210,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2170,Z5956,Z2170,Z2170⟩,⟨Z3082,Z6658,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z621 15),(R Z4812 u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1442 u90 90),(R (R Z5430 u90 90) u126 126),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2360,Z6087,Z2360,Z2360⟩,⟨(R u127 Z3263 127),Z6847,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4924 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1644,(R Z5560 u90 90),Z1644,Z1644⟩,⟨Z2594,Z6306,Z2594,Z2594⟩,⟨Z3553,(R Z7013 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3826,(R Z7431 u116 116),(R Z188 u76 76)⟩,⟨(R u22 (R Z1098 u18 18) 22),Z5065,(R u22 (R Z1098 u18 18) 22),(R u22 (R Z1098 u18 18) 22)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5824,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2943 113),Z6504,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4733 u76 76),Z7648,(R u1 Z426 1)⟩,⟨Z1311,Z5243,Z1311,Z1311⟩,⟨(R u44 Z2197 44),Z5994,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3125 63),(R Z6703 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z682,Z4838,Z682,Z682⟩,⟨Z1495,Z5460,Z1495,Z1495⟩,⟨(R (R Z2400 u102 102) u126 126),Z6118,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u127 Z3299 127),Z6900,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4959 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1712,(R Z5581 u90 90),Z1712,Z1712⟩,⟨(R Z2673 u36 36),Z6346,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3613,Z7078,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,(R Z7085 u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4964 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1786 u36 36),(R (R Z5586 u90 90) u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6354 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3831,Z7440,(R u1 Z213 1)⟩,⟨Z1129,(R Z5088 u90 90),Z1129,Z1129⟩,⟨Z2095,(R Z5831 u126 126),Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z6527,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4739 u76 76),Z7663,(R u65 Z446 65)⟩,⟨Z1363,Z5254,Z1363,Z1363⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨(R u127 Z3162 127),Z6712,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z696,(R Z4848 u126 126),Z696,Z696⟩,⟨Z1501,Z5484,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6132,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3319,(R Z6929 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,Z7127,(R u1 Z40 1)⟩,⟨Z952,(R (R Z4990 u76 76) u126 126),Z952,Z952⟩,⟨(R u38 Z1873 38),(R Z5662 u126 126),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 (R u22 Z2773 22) 38),(R Z6388 u88 88),(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),Z3878,(R Z7503 u88 88),(R u38 (R u22 Z263 22) 38)⟩,⟨(R u22 Z1183 22),(R Z5137 u126 126),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2133,Z5850,Z2133,Z2133⟩,⟨Z2991,Z6564,Z2991,Z2991⟩⟩,⟨⟨Z485,Z4761,Z7711,Z485⟩,⟨Z1394,Z5292,Z1394,Z1394⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6038,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3201,Z6744,Z3201,Z3201⟩⟩,⟨⟨Z716,(R Z4888 u126 126),Z716,Z716⟩,⟨(R u22 Z1517 22),Z5504,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2515 49),Z6164,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3399,(R Z6955 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,(R Z7293 u88 88),(R u1 Z92 1)⟩,⟨(R u82 Z998 82),(R Z5032 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u38 Z1933 38),Z5729,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2840 127),Z6428,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4056 u76 76),(R (R Z7528 u88 88) u116 116),(R u15 Z320 15)⟩,⟨Z1200,Z5183,Z1200,Z1200⟩,⟨(R u44 Z2149 44),(R Z5868 u126 126),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3050 127),Z6598,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4783 u126 126),Z7768,(R u79 Z557 79)⟩,⟨Z1410,Z5310,Z1410,Z1410⟩,⟨Z2345,Z6062,Z2345,Z2345⟩,⟨(R u127 Z3251 127),(R Z6804 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4910 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5529 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),Z6280,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z6988,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3765,(R Z7400 u88 88),(R Z164 u36 36)⟩,⟨(R Z1075 u81 81),(R Z5049 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 Z2010 104),Z5747,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2884 u40 40),Z6478,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z378 u40 40),Z4356,(R Z7575 u116 116),(R Z378 u40 40)⟩,⟨Z1291,Z5220,Z1291,Z1291⟩,⟨Z2181,Z5972,Z2181,Z2181⟩,⟨(R u44 Z3091 44),Z6667,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4821 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1452,Z5441,Z1452,Z1452⟩,⟨(R u38 Z2366 38),Z6093,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3268 63),(R Z6882 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4931 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1655,(R Z5568 u90 90),Z1655,Z1655⟩,⟨(R u113 Z2632 113),Z6315,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3574,Z7032,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7091 u88 88),(R u65 Z19 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R Z4972 u76 76) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u100 Z1796 100),Z5606,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2738 113),(R Z6360 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,Z7451,(R u65 Z227 65)⟩,⟨Z1151,Z5099,Z1151,Z1151⟩,⟨Z2107,(R Z5836 u126 126),Z2107,Z2107⟩,⟨Z2965,Z6536,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),(R Z4745 u76 76),Z7683,(R u65 Z452 65)⟩,⟨Z1369,Z5261,Z1369,Z1369⟩,⟨(R Z2240 u108 108),Z6015,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6717 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z704,Z4855,Z704,Z704⟩,⟨(R u22 Z1505 22),Z5491,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6139,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,Z6934,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R Z7134 u116 116),(R u65 Z63 65)⟩,⟨(R Z966 u81 81),(R Z5000 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1885,Z5696,Z1885,Z1885⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R Z6396 u88 88),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z284,Z3882,(R (R Z7509 u88 88) u116 116),Z284⟩,⟨Z1187,Z5146,Z1187,Z1187⟩,⟨(R u44 Z2137 44),(R Z5856 u126 126),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R Z3013 u90 90) u126 126),Z6572,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R Z507 u76 76),Z4766,(R Z7731 u116 116),(R Z507 u76 76)⟩,⟨Z1398,(R Z5297 u126 126),Z1398,Z1398⟩,⟨Z2300,Z6044,Z2300,Z2300⟩,⟨(R u63 Z3233 63),Z6769,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z720,Z4894,Z720,Z720⟩,⟨Z1529,(R Z5508 u126 126),Z1529,Z1529⟩,⟨(R u49 Z2524 49),Z6236,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,Z6959,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R Z7310 u88 88),(R u65 Z116 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5037 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z1943 38),Z5734,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2849 127),Z6443,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4071 u76 76),(R Z7538 u88 88),(R u79 Z335 79)⟩,⟨Z1236,Z5187,Z1236,Z1236⟩,⟨Z2153,(R Z5872 u126 126),Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z6615,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4802,Z7839,(R u44 Z580 44)⟩,⟨Z1414,(R Z5420 u90 90),Z1414,Z1414⟩,⟨Z2351,Z6067,Z2351,Z2351⟩,⟨(R u127 Z3255 127),Z6827,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4916 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1606,(R Z5536 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6290,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3531,Z6993,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z173,Z3774,(R Z7409 u88 88),Z173⟩,⟨(R u22 Z1084 22),(R (R Z5053 u76 76) u126 126),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5751 u126 126),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6490,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u104 Z394 104),Z4540,Z7632,(R u104 Z394 104)⟩,⟨Z1298,(R Z5228 u90 90),Z1298,Z1298⟩,⟨(R Z2185 u108 108),Z5980,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6690 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4825 u90 90) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,Z5451,Z1478,Z1478⟩,⟨Z2378,Z6098,Z2378,Z2378⟩,⟨(R u63 Z3272 63),(R Z6887 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4935 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5573 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z6328,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3587,(R Z7054 u88 88),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7108,(R u65 Z24 65)⟩,⟨Z917,(R (R Z4976 u76 76) u90 90),Z917,Z917⟩,⟨Z1808,Z5643,Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R Z6366 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R Z7489 u88 88),(R u65 Z238 65)⟩,⟨Z1168,(R Z5108 u90 90),Z1168,Z1168⟩,⟨Z2112,Z5841,Z2112,Z2112⟩,⟨Z2978,Z6547,Z2978,Z2978⟩⟩,⟨⟨Z471,(R Z4749 u76 76),Z7689,Z471⟩,⟨Z1376,Z5265,Z1376,Z1376⟩,⟨(R u44 Z2246 44),(R Z6020 u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3190,Z6721,Z3190,Z3190⟩⟩,⟨⟨Z708,Z4876,Z708,Z708⟩,⟨(R u22 Z1509 22),Z5495,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u104 Z2494 104),Z6148,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3352,(R Z6943 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,Z7159,(R u65 Z68 65)⟩,⟨Z975,(R Z5006 u76 76),Z975,Z975⟩,⟨(R Z1919 u102 102),Z5703,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2808 63),Z6402,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z3976 u76 76),(R Z7514 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨Z1192,Z5169,Z1192,Z1192⟩,⟨Z2141,Z5860,Z2141,Z2141⟩,⟨Z3018,Z6586,Z3018,Z3018⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4772,Z7747,(R (R Z511 u76 76) u90 90)⟩,⟨Z1402,(R Z5302 u126 126),Z1402,Z1402⟩,⟨Z2326,(R Z6048 u88 88),Z2326,Z2326⟩,⟨(R u63 Z3238 63),Z6782,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4898,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5516 u90 90),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2528 113),Z6244,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3454,Z6972,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7332,(R u65 Z127 65)⟩,⟨(R u22 Z1032 22),(R (R Z5041 u76 76) u126 126),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1977,Z5739,Z1977,Z1977⟩,⟨Z2859,Z6452,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),(R Z4095 u76 76),(R Z7545 u88 88),(R u79 Z346 79)⟩,⟨Z1273,(R Z5191 u126 126),Z1273,Z1273⟩,⟨Z2167,(R Z5942 u116 116),Z2167,Z2167⟩,⟨Z3071,Z6623,Z3071,Z3071⟩⟩,⟨⟨Z618,Z4809,Z618,Z618⟩,⟨Z1429,(R Z5427 u90 90),Z1429,Z1429⟩,⟨(R u38 Z2357 38),Z6078,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3259 127),Z6844,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4920 u76 76) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1629,(R Z5540 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6300,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3539,Z7000,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3799,Z7423,(R u100 Z180 100)⟩,⟨(R u22 Z1091 22),Z5058,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u104 Z2066 104),Z5821,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2930 49),Z6498,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4712,Z7642,(R u1 Z411 1)⟩,⟨Z1307,(R Z5233 u90 90),Z1307,Z1307⟩,⟨Z2189,Z5988,Z2189,Z2189⟩,⟨(R (R Z3122 u108 108) u116 116),Z6696,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z671,Z4835,Z671,Z671⟩,⟨Z1482,Z5457,Z1482,Z1482⟩,⟨(R Z2396 u102 102),Z6111,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3296 127),Z6893,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4954 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5578 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u36 36),(R Z6340 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3594,Z7071,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3649,Z7117,Z35⟩,⟨Z948,(R Z4984 u76 76),Z948,Z948⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5651 u126 126),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u38 (R u22 Z2763 22) 38),(R Z6378 u88 88),(R u38 (R u22 Z2763 22) 38),(R u38 (R u22 Z2763 22) 38)⟩⟩,⟨⟨(R u38 Z256 38),Z3874,(R Z7499 u88 88),(R u38 Z256 38)⟩,⟨(R Z1177 u88 88),Z5124,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2121,Z5845,Z2121,Z2121⟩,⟨Z2986,(R Z6559 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z478,(R Z4754 u90 90),Z7696,Z478⟩,⟨Z1389,Z5288,Z1389,Z1389⟩,⟨(R u44 Z2254 44),Z6028,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3197,Z6729,Z3197,Z3197⟩⟩,⟨⟨Z712,(R Z4882 u126 126),Z712,Z712⟩,⟨Z1513,Z5500,Z1513,Z1513⟩,⟨(R u49 Z2509 49),(R Z6158 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3392,(R Z6947 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3704,Z7169,Z88⟩,⟨Z980,(R Z5010 u76 76),Z980,Z980⟩,⟨(R u38 Z1929 38),(R Z5707 u126 126),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2820 63),Z6412,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4040,(R Z7521 u88 88),(R u15 Z308 15)⟩,⟨(R u22 Z1196 22),Z5176,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2145,Z5864,Z2145,Z2145⟩,⟨(R u63 Z3036 63),(R Z6591 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4779,(R Z7763 u116 116),(R u79 Z550 79)⟩,⟨Z1406,(R Z5306 u126 126),Z1406,Z1406⟩,⟨Z2341,Z6056,Z2341,Z2341⟩,⟨(R u63 Z3247 63),(R Z6795 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4902 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5520 u90 90) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6256,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,Z6980,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3761,(R Z7359 u116 116),Z139⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5045 u76 76),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u104 Z2004 104),Z5743,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2880 u40 40),Z6462,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z359,(R Z4116 u76 76),(R Z7563 u88 88),Z359⟩,⟨(R (R Z1285 u81 81) u90 90),Z5211,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2171,Z5958,Z2171,Z2171⟩,⟨(R u44 Z3085 44),Z6660,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4813 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5432,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u38 Z2362 38),Z6088,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3264,(R Z6860 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z754 79),(R Z4925 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1645,(R Z5561 u90 90),Z1645,Z1645⟩,⟨(R u49 Z2596 49),Z6308,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3560,Z7014,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z194,Z3827,Z7432,Z194⟩,⟨(R u22 (R Z1099 u18 18) 22),Z5069,(R u22 (R Z1099 u18 18) 22),(R u22 (R Z1099 u18 18) 22)⟩,⟨(R u104 Z2076 104),Z5826,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2946 113),Z6512,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4734 u76 76),(R Z7649 u116 116),(R u65 Z434 65)⟩,⟨(R Z1314 u18 18),Z5244,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2215,Z5995,Z2215,Z2215⟩,⟨(R u63 Z3126 63),(R Z6704 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z688,Z4842,Z688,Z688⟩,⟨Z1496,Z5461,Z1496,Z1496⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨(R u127 Z3300 127),Z6917,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4960 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1736 u36 36),(R Z5582 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,Z6347,Z2700,Z2700⟩,⟨Z3614,Z7080,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z7086 u88 88),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4965 u76 76) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1787 u36 36),Z5596,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6356 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,(R Z7441 u116 116),(R u65 Z221 65)⟩,⟨Z1130,Z5091,Z1130,Z1130⟩,⟨Z2096,Z5832,Z2096,Z2096⟩,⟨(R u113 Z2956 113),Z6528,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4740 u76 76),Z7665,(R u65 Z447 65)⟩,⟨Z1364,Z5255,Z1364,Z1364⟩,⟨(R Z2236 u108 108),Z6007,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),Z6713,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z697,Z4852,Z697,Z697⟩,⟨(R u22 Z1502 22),Z5486,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6134,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,Z6930,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,Z7129,(R u1 Z42 1)⟩,⟨Z960,(R Z4995 u76 76),Z960,Z960⟩,⟨(R u38 Z1874 38),Z5683,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z6390 u88 88) u116 116),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u38 Z265 38),Z3879,(R Z7504 u88 88),(R u38 Z265 38)⟩,⟨(R u22 Z1184 22),Z5141,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2134,(R Z5851 u126 126),Z2134,Z2134⟩,⟨Z2994,Z6566,Z2994,Z2994⟩⟩,⟨⟨Z492,Z4763,(R Z7727 u116 116),Z492⟩,⟨Z1395,Z5294,Z1395,Z1395⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6040,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3202,Z6746,Z3202,Z3202⟩⟩,⟨⟨Z717,Z4890,Z717,Z717⟩,⟨(R u22 Z1518 22),(R Z5505 u126 126),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2516 49),Z6166,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3413,(R (R Z6956 u88 88) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3730,Z7296,(R u1 Z100 1)⟩,⟨(R u82 Z999 82),(R Z5033 u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u38 Z1934 38),(R Z5731 u126 126),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2841 127),Z6436,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4061 u76 76),(R Z7529 u88 88),(R u79 Z328 79)⟩,⟨Z1201,Z5184,Z1201,Z1201⟩,⟨(R u44 Z2150 44),Z5869,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3051 127),Z6600,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4799 u90 90),Z7813,(R Z562 u76 76)⟩,⟨Z1411,(R Z5311 u126 126),Z1411,Z1411⟩,⟨Z2347,Z6063,Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R Z6805 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4913 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5530 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6284 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,(R Z6989 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3767,(R Z7401 u88 88),(R Z165 u36 36)⟩,⟨(R u22 Z1078 22),(R (R Z5050 u76 76) u126 126),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2015,Z5748,Z2015,Z2015⟩,⟨(R Z2885 u40 40),Z6480,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4413 u90 90),Z7576,(R Z379 u40 40)⟩,⟨Z1292,(R Z5221 u126 126),Z1292,Z1292⟩,⟨Z2182,(R Z5974 u88 88),Z2182,Z2182⟩,⟨Z3093,Z6668,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),(R Z4822 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1469,Z5443,Z1469,Z1469⟩,⟨(R u38 Z2368 38),Z6094,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3269 63),Z6883,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4932 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1656 u88 88),(R Z5569 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2633 113),Z6316,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,(R Z7034 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R (R Z7092 u88 88) u116 116),(R u65 Z20 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R Z4973 u76 76) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u100 Z1798 100),(R Z5607 u126 126),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2739 113),(R Z6362 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,Z7466,(R u65 Z232 65)⟩,⟨Z1153,Z5100,Z1153,Z1153⟩,⟨Z2108,Z5838,Z2108,Z2108⟩,⟨Z2969,Z6538,Z2969,Z2969⟩⟩,⟨⟨Z459,(R Z4746 u76 76),(R Z7685 u116 116),Z459⟩,⟨Z1370,Z5262,Z1370,Z1370⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨(R Z3175 u126 126),Z6718,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z705,Z4856,Z705,Z705⟩,⟨Z1506,Z5492,Z1506,Z1506⟩,⟨Z2454,Z6140,Z2454,Z2454⟩,⟨Z3327,Z6935,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3683,Z7135,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z967 u81 81),(R (R Z5001 u76 76) u126 126),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1897,(R Z5697 u126 126),Z1897,Z1897⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R Z6398 u88 88),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R Z294 u86 86),Z3884,(R Z7510 u88 88),(R Z294 u86 86)⟩,⟨Z1188,(R Z5147 u126 126),Z1188,Z1188⟩,⟨(R u44 Z2138 44),Z5857,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z3014 u90 90) u126 126),Z6578,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4767 u126 126),Z7732,(R (R Z508 u76 76) u90 90)⟩,⟨Z1399,Z5299,Z1399,Z1399⟩,⟨Z2305,(R Z6045 u88 88),Z2305,Z2305⟩,⟨(R u63 Z3234 63),Z6777,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z721,Z4895,Z721,Z721⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5510 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),(R Z6238 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3434,Z6960,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R Z7311 u88 88),(R u65 Z117 65)⟩,⟨Z1023,(R Z5038 u76 76),Z1023,Z1023⟩,⟨(R u38 Z1944 38),Z5735,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2850 127),Z6444,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4075 u76 76),(R Z7542 u88 88),(R u79 Z340 79)⟩,⟨Z1238,Z5188,Z1238,Z1238⟩,⟨Z2154,Z5874,Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z6616,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4805,(R Z7852 u116 116),(R u44 Z581 44)⟩,⟨Z1419,(R Z5423 u90 90),Z1419,Z1419⟩,⟨Z2352,Z6068,Z2352,Z2352⟩,⟨(R u127 Z3256 127),Z6835,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4917 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1617,(R Z5537 u90 90),Z1617,Z1617⟩,⟨(R u113 Z2572 113),Z6292,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3533,Z6997,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3793,(R Z7410 u88 88),(R u100 Z174 100)⟩,⟨(R u22 Z1085 22),(R Z5054 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5752 u126 126),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2912,Z6492,Z2912,Z2912⟩⟩,⟨⟨(R Z400 u88 88),Z4544,Z7639,(R Z400 u88 88)⟩,⟨Z1300,(R Z5229 u90 90),Z1300,Z1300⟩,⟨(R Z2186 u108 108),Z5982,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3119 u116 116),(R Z6691 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z658 79),Z4827,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1479,Z5452,Z1479,Z1479⟩,⟨Z2381,Z6100,Z2381,Z2381⟩,⟨(R u63 Z3273 63),Z6889,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4936 u76 76) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5575 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2656,Z6334,Z2656,Z2656⟩,⟨Z3589,Z7066,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,Z7112,(R u65 Z25 65)⟩,⟨Z922,(R (R Z4977 u76 76) u90 90),Z922,Z922⟩,⟨Z1817,Z5647,Z1817,Z1817⟩,⟨Z2750,(R Z6368 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R Z7490 u88 88),(R u65 Z239 65)⟩,⟨Z1171,(R Z5112 u90 90),Z1171,Z1171⟩,⟨Z2113,(R Z5842 u126 126),Z2113,Z2113⟩,⟨Z2981,Z6548,Z2981,Z2981⟩⟩,⟨⟨Z472,(R (R Z4750 u76 76) u126 126),Z7693,Z472⟩,⟨Z1381,Z5266,Z1381,Z1381⟩,⟨(R u44 Z2248 44),Z6023,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3194,Z6723,Z3194,Z3194⟩⟩,⟨⟨Z709,Z4877,Z709,Z709⟩,⟨Z1510,Z5496,Z1510,Z1510⟩,⟨(R u104 Z2495 104),Z6154,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3355,Z6944,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3697,Z7161,(R u82 (R u65 Z69 65) 82)⟩,⟨Z976,(R Z5007 u76 76),Z976,Z976⟩,⟨(R Z1920 u102 102),(R Z5704 u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2811 63),Z6404,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3984,(R Z7518 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1193 22),(R Z5171 u126 126),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2142,(R Z5861 u126 126),Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z6587,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,Z4773,Z7755,Z512⟩,⟨Z1403,Z5303,Z1403,Z1403⟩,⟨Z2327,Z6051,Z2327,Z2327⟩,⟨(R u63 Z3239 63),Z6791,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4899,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),(R Z5517 u90 90),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2530 113),Z6248,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,Z6974,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z7341,(R u65 Z128 65)⟩,⟨Z1037,(R Z5042 u76 76),Z1037,Z1037⟩,⟨(R Z1998 u40 40),Z5740,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2866,Z6456,Z2866,Z2866⟩⟩,⟨⟨Z349,(R Z4096 u76 76),(R Z7555 u88 88),Z349⟩,⟨Z1274,(R Z5192 u126 126),Z1274,Z1274⟩,⟨Z2168,Z5954,Z2168,Z2168⟩,⟨Z3075,Z6624,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z619 15),Z4810,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1438,(R Z5428 u90 90),Z1438,Z1438⟩,⟨Z2358,Z6079,Z2358,Z2358⟩,⟨(R u127 Z3260 127),(R Z6845 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4922 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1630,(R (R Z5541 u90 90) u126 126),Z1630,Z1630⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6302,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3540,(R Z7006 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3800,Z7424,(R u100 Z183 100)⟩,⟨(R u22 Z1092 22),(R Z5059 u90 90),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5822 u126 126),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u49 Z2932 49),Z6500,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4716,Z7644,(R u1 Z414 1)⟩,⟨(R Z1309 u18 18),(R (R Z5234 u90 90) u126 126),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u44 Z2191 44),Z5991,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6700,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z676,Z4836,Z676,Z676⟩,⟨Z1490,Z5458,Z1490,Z1490⟩,⟨(R Z2397 u126 126),(R Z6114 u88 88),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨(R u127 Z3297 127),(R Z6898 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4955 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5579 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u36 36),Z6342,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3595,Z7072,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3651,Z7118,(R u1 Z36 1)⟩,⟨Z949,(R Z4987 u76 76),Z949,Z949⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5652 u126 126),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u38 Z2767 38),(R Z6380 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u22 Z259 22),Z3875,(R Z7500 u88 88),(R u22 Z259 22)⟩,⟨(R Z1179 u88 88),Z5125,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2122,Z5847,Z2122,Z2122⟩,⟨Z2988,(R Z6560 u116 116),Z2988,Z2988⟩⟩,⟨⟨Z481,Z4755,Z7703,Z481⟩,⟨Z1390,Z5289,Z1390,Z1390⟩,⟨(R u44 Z2255 44),Z6030,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3198,Z6730,Z3198,Z3198⟩⟩,⟨⟨Z713,Z4884,Z713,Z713⟩,⟨(R u22 Z1514 22),Z5501,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2511 49),(R Z6159 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3393,(R Z6948 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R Z7170 u116 116),(R u1 Z89 1)⟩,⟨Z988,(R (R Z5011 u76 76) u126 126),Z988,Z988⟩,⟨(R u38 Z1930 38),Z5725,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2826 63),Z6414,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4041,(R Z7523 u88 88),(R u15 Z309 15)⟩,⟨(R u22 Z1197 22),(R Z5177 u126 126),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2146,(R Z5865 u126 126),Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z6592 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4780,Z7764,(R u79 Z551 79)⟩,⟨Z1407,Z5307,Z1407,Z1407⟩,⟨Z2342,Z6058,Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R Z6796 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4903 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5521 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6260,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3464,Z6981,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R Z7395 u116 116),Z141⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5046 u76 76) u126 126),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u104 Z2006 104),Z5744,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2881,Z6464,Z2881,Z2881⟩⟩,⟨⟨Z365,Z4237,(R (R Z7564 u88 88) u116 116),Z365⟩,⟨(R (R Z1286 u81 81) u90 90),Z5215,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2172,Z5959,Z2172,Z2172⟩,⟨Z3086,(R Z6662 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z630 15),(R Z4815 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5436,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2363 38),(R Z6090 u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3265 63),Z6861,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4926 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1648,(R Z5563 u90 90),Z1648,Z1648⟩,⟨(R u49 Z2597 49),Z6310,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3563,Z7015,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3828,Z7433,(R u1 Z200 1)⟩,⟨(R u22 Z1100 22),Z5070,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5828,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2947 113),Z6520,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4736 u76 76),Z7650,(R u65 Z437 65)⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨Z2229,Z5996,Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z6706 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,Z4845,Z689,Z689⟩,⟨Z1497,Z5462,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6122,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3316 u126 126),(R Z6918 u88 88),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4961 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1763 u102 102),(R (R Z5583 u90 90) u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2706 49),Z6348,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3615,(R Z7082 u88 88),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7087 u88 88),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4966 u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1788 u36 36),Z5604,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2732 113),(R Z6358 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3842,Z7442,(R u65 Z225 65)⟩,⟨Z1135,Z5095,Z1135,Z1135⟩,⟨Z2104,Z5833,Z2104,Z2104⟩,⟨(R u113 Z2958 113),Z6532,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4743 u76 76),Z7676,(R u65 Z449 65)⟩,⟨Z1366,Z5256,Z1366,Z1366⟩,⟨(R Z2237 u108 108),Z6008,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),Z6715,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z702,Z4853,Z702,Z702⟩,⟨Z1503,(R Z5487 u126 126),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6135,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,Z6931,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z7131,(R u1 Z44 1)⟩,⟨(R Z964 u81 81),(R Z4996 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z1875 38),(R Z5686 u126 126),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R Z6392 u88 88) u116 116),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),Z3880,(R Z7506 u88 88),(R u38 (R u22 Z267 22) 38)⟩,⟨(R u22 Z1185 22),Z5144,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2135,Z5853,Z2135,Z2135⟩,⟨Z3005,Z6568,Z3005,Z3005⟩⟩,⟨⟨Z503,Z4764,Z7728,Z503⟩,⟨Z1396,Z5295,Z1396,Z1396⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6042,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3203,Z6747,Z3203,Z3203⟩⟩,⟨⟨Z718,Z4891,Z718,Z718⟩,⟨Z1519,Z5506,Z1519,Z1519⟩,⟨(R u49 Z2517 49),Z6168,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3417,(R Z6957 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7305,(R u1 Z104 1)⟩,⟨Z1004,(R Z5034 u76 76),Z1004,Z1004⟩,⟨(R u38 Z1941 38),Z5732,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2846 127),(R Z6438 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4063 u76 76),(R Z7530 u88 88),(R u79 Z331 79)⟩,⟨Z1202,Z5185,Z1202,Z1202⟩,⟨(R u44 Z2151 44),(R Z5870 u126 126),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3056 127),Z6606,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u44 Z578 44),Z4800,(R Z7815 u116 116),(R u44 Z578 44)⟩,⟨Z1412,(R Z5312 u126 126),Z1412,Z1412⟩,⟨Z2348,Z6064,Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z6807,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4914 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5531 u90 90) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z6286,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3505,Z6990,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3771,(R Z7407 u88 88),(R Z166 u36 36)⟩,⟨(R u22 Z1079 22),(R Z5051 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2029,(R Z5749 u126 126),Z2029,Z2029⟩,⟨(R u104 Z2888 104),(R Z6482 u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4415 u90 90),Z7586,(R u104 Z383 104)⟩,⟨Z1294,(R Z5224 u90 90),Z1294,Z1294⟩,⟨(R Z2183 u108 108),(R Z5976 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3101,Z6670,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z648 79),(R Z4823 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1470,Z5447,Z1470,Z1470⟩,⟨Z2371,Z6095,Z2371,Z2371⟩,⟨(R u63 Z3270 63),Z6885,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4933 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1657 u88 88),(R (R Z5571 u90 90) u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),Z6319,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,(R Z7035 u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R Z7093 u88 88),(R u65 Z21 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z4974 u76 76) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u100 Z1799 100),Z5635,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2743 113),(R Z6363 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,(R Z7486 u116 116),(R u65 Z233 65)⟩,⟨Z1154,(R Z5103 u90 90),Z1154,Z1154⟩,⟨Z2109,Z5839,Z2109,Z2109⟩,⟨Z2972,Z6539,Z2972,Z2972⟩⟩,⟨⟨Z465,(R Z4747 u76 76),(R Z7686 u116 116),Z465⟩,⟨Z1371,Z5263,Z1371,Z1371⟩,⟨(R u44 Z2243 44),(R Z6018 u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3183,Z6719,Z3183,Z3183⟩⟩,⟨⟨Z706,Z4857,Z706,Z706⟩,⟨Z1507,(R Z5493 u126 126),Z1507,Z1507⟩,⟨(R u44 Z2467 44),Z6146,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3328,Z6936,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,Z7136,(R u65 Z66 65)⟩,⟨(R Z969 u81 81),(R Z5004 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1912,Z5698,Z1912,Z1912⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R Z6399 u88 88),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R Z295 u102 102),Z3885,(R Z7511 u88 88),(R Z295 u102 102)⟩,⟨Z1190,Z5166,Z1190,Z1190⟩,⟨(R u44 Z2139 44),Z5858,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z3016 u90 90) u126 126),Z6579,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4769,Z7744,(R (R Z509 u76 76) u90 90)⟩,⟨Z1400,Z5300,Z1400,Z1400⟩,⟨Z2318,(R Z6046 u88 88),Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R Z6779 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z722,Z4896,Z722,Z722⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z5514 u90 90),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2526 113),(R Z6240 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R Z6968 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R Z7318 u88 88),(R u65 Z118 65)⟩,⟨(R u22 Z1025 22),(R Z5039 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5736,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z2852 127),Z6448,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4077 u76 76),(R (R Z7543 u88 88) u116 116),(R u79 Z341 79)⟩,⟨Z1259,(R Z5189 u126 126),Z1259,Z1259⟩,⟨Z2155,Z5890,Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R Z6619 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4806,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1425,(R Z5424 u90 90),Z1425,Z1425⟩,⟨(R u38 Z2353 38),Z6071,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3257 127),Z6837,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4918 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1627,(R Z5538 u90 90),Z1627,Z1627⟩,⟨(R u113 Z2573 113),(R Z6294 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3536,(R Z6998 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3794,Z7412,(R u100 Z177 100)⟩,⟨(R u22 Z1086 22),(R (R Z5055 u76 76) u126 126),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 Z2064 104),Z5819,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2920 49),Z6494,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z4665,(R Z7640 u116 116),Z406⟩,⟨Z1301,(R Z5231 u90 90),Z1301,Z1301⟩,⟨Z2187,Z5984,Z2187,Z2187⟩,⟨(R Z3120 u108 108),(R Z6692 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4831,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1480,(R Z5453 u126 126),Z1480,Z1480⟩,⟨Z2387,Z6106,Z2387,Z2387⟩,⟨(R u63 Z3274 63),Z6890,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4952 u76 76) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5576 u90 90) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,Z6336,Z2665,Z2665⟩,⟨Z3591,(R Z7068 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7115 u116 116),(R u65 Z28 65)⟩,⟨Z940,(R (R (R Z4978 u76 76) u90 90) u126 126),Z940,Z940⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5648,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2753,(R Z6371 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z244,Z3868,(R Z7491 u88 88),Z244⟩,⟨Z1174,(R Z5113 u90 90),Z1174,Z1174⟩,⟨Z2115,Z5843,Z2115,Z2115⟩,⟨Z2983,Z6555,Z2983,Z2983⟩⟩,⟨⟨Z475,Z4751,(R Z7694 u116 116),Z475⟩,⟨Z1382,(R Z5267 u126 126),Z1382,Z1382⟩,⟨(R u44 Z2249 44),Z6024,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3195,Z6727,Z3195,Z3195⟩⟩,⟨⟨Z710,Z4879,Z710,Z710⟩,⟨(R u22 Z1511 22),Z5497,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u104 Z2500 104),Z6155,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3357,Z6945,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,Z7162,(R u65 Z70 65)⟩,⟨Z977,(R Z5008 u76 76),Z977,Z977⟩,⟨(R Z1922 u102 102),Z5705,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6408,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4008,(R (R Z7519 u88 88) u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1194 22),Z5174,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2143,(R Z5862 u126 126),Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z6588,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4777,Z7757,(R u15 Z518 15)⟩,⟨Z1404,Z5304,Z1404,Z1404⟩,⟨Z2329,Z6052,Z2329,Z2329⟩,⟨(R u63 Z3241 63),(R Z6793 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4900 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),(R Z5518 u90 90),(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2531 113),Z6250,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,Z6978,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,Z7349,(R u65 Z129 65)⟩,⟨Z1063,(R Z5043 u76 76),Z1063,Z1063⟩,⟨(R Z2001 u40 40),Z5741,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2872,Z6458,Z2872,Z2872⟩⟩,⟨⟨Z353,(R Z4097 u76 76),(R Z7556 u88 88),Z353⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5208 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2169,Z5955,Z2169,Z2169⟩,⟨Z3080,Z6628,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z620 15),Z4811,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5429 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u38 Z2359 38),Z6080,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3261 127),Z6846,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4923 u76 76) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1631,(R Z5559 u90 90),Z1631,Z1631⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6304,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3542,Z7012,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3823,Z7430,(R u100 Z186 100)⟩,⟨(R u22 Z1096 22),Z5062,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5823,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2940 113),Z6503,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4724,Z7646,(R u1 Z415 1)⟩,⟨(R Z1310 u18 18),Z5236,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u44 Z2193 44),Z5992,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3124,(R Z6701 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z678,(R Z4837 u126 126),Z678,Z678⟩,⟨Z1494,Z5459,Z1494,Z1494⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z6115 u88 88),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u127 Z3298 127),Z6899,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4958 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5580 u90 90) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u36 36),Z6343,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3596,Z7074,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3661,(R Z7125 u116 116),(R u1 Z37 1)⟩,⟨Z950,(R Z4988 u76 76),Z950,Z950⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5655,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u22 Z2768 22),(R Z6386 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u22 Z261 22),Z3876,(R Z7501 u88 88),(R u22 Z261 22)⟩,⟨(R Z1180 u88 88),Z5127,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2130,Z5848,Z2130,Z2130⟩,⟨Z2989,Z6562,Z2989,Z2989⟩⟩,⟨⟨Z483,Z4757,Z7708,Z483⟩,⟨Z1392,Z5290,Z1392,Z1392⟩,⟨(R u44 Z2258 44),Z6031,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3199,(R Z6734 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z714,Z4886,Z714,Z714⟩,⟨(R u22 Z1515 22),(R Z5502 u126 126),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2512 49),(R Z6160 u116 116),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3395,(R Z6949 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3725,(R Z7171 u116 116),(R u1 Z90 1)⟩,⟨Z989,(R Z5029 u76 76),Z989,Z989⟩,⟨(R u38 Z1931 38),Z5726,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2834 127),Z6416,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4043,(R Z7525 u88 88),(R u15 Z315 15)⟩,⟨(R u22 Z1198 22),Z5178,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u44 Z2147 44),Z5866,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3045 127),Z6595,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4781,Z7765,(R u79 Z555 79)⟩,⟨Z1408,Z5308,Z1408,Z1408⟩,⟨Z2343,Z6059,Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R Z6802 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4904 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5525 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z6264,Z2541,Z2541⟩,⟨Z3465,Z6982,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z158,Z3763,Z7397,Z158⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5047 u76 76),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u104 Z2007 104),Z5745,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2882 u40 40),Z6470,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z4239,(R (R Z7565 u88 88) u116 116),(R Z375 u40 40)⟩,⟨(R Z1287 u81 81),Z5218,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2179,Z5960,Z2179,Z2179⟩,⟨(R u44 Z3087 44),(R Z6663 u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4818 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1445 u76 76),Z5439,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2364,(R Z6091 u116 116),Z2364,Z2364⟩,⟨(R u63 Z3266 63),Z6879,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4929 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1653 u88 88),(R Z5564 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2598 49),Z6311,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,(R Z7024 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3829,Z7434,(R u1 Z201 1)⟩,⟨(R u22 (R Z1101 u18 18) 22),Z5071,(R u22 (R Z1101 u18 18) 22),(R u22 (R Z1101 u18 18) 22)⟩,⟨Z2083,Z5829,Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z6522 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4737 u76 76) u90 90),Z7651,(R u65 Z440 65)⟩,⟨Z1343,(R Z5246 u126 126),Z1343,Z1343⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z6708 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,Z4846,Z694,Z694⟩,⟨Z1499,(R Z5463 u126 126),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6128,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z794 79),(R Z4962 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1765,(R Z5584 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R Z6350 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3616,(R Z7083 u88 88),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32948 ok32948)
