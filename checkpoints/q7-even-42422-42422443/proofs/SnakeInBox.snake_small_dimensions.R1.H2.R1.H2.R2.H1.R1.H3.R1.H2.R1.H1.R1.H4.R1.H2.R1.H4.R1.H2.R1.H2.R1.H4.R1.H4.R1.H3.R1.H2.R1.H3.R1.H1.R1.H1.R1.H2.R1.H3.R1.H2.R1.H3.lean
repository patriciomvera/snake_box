import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s25634 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335363) (lf 57349) (lf 57349)) (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 134148204068959) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147447) (lf 1062950674377801784) (lf 8121147447) (lf 8121147447))) (node (node (lf 112160656195725) (lf 95660598984728) (lf 112160656195725) (lf 112160656195725)) (node (lf 1499191) (lf 860278797688422412) (lf 1499191) (lf 1499191)) (node (lf 16644776136) (lf 7969939272735994298380) (lf 16644776136) (lf 16644776136)) (lf 16980549869)) (node (node (lf 10330573028833030774806) (lf 9150422815860589019164) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12953493661) (lf 105014367158308) (lf 12953493661) (lf 12953493661)) (node (lf 1990819) (lf 765702101975515172) (lf 1990819) (lf 1990819)) (lf 3391773)) (node (node (lf 10805813393) (lf 8855256909476329340980) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385855918146) (lf 1062972119954849848) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135039063399416036) (lf 8707755006783841157158) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293523))) (node (node (node (lf 2483134469) (lf 837769597188259894) (lf 2483134469) (lf 2483134469)) (node (lf 131954281660560) (lf 136353133035596) (lf 131954281660560) (lf 131954281660560)) (node (lf 133055538446547) (lf 7453223273088327909388) (lf 133055538446547) (lf 133055538446547)) (node (lf 66527500640313) (lf 118754235842640) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10035389081661512728588) (lf 819754091852234776) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653868811560468630) (lf 76972794044428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 6789140490831622602772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105535)) (node (node (lf 1286173) (lf 11677319212) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 105014501179430) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 7748461263454904713252) (lf 7047274567) (lf 7047274567)) (lf 3522861)) (node (node (lf 125356406513826) (lf 136351522422836) (lf 125356406513826) (lf 125356406513826)) (node (lf 1053955576194228362) (lf 1098987168514957382) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040911023) (lf 8117396148228301717546) (lf 16040911023) (lf 16040911023)) (lf 3277149))) (node (node (node (lf 1638534) (lf 16912769148) (lf 1638534) (lf 1638534)) (node (lf 6863008549520194945170) (lf 14362001492) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 8707610877302113878028) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 9003002018643323879512) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 1080966172666970136) (lf 12013756563) (lf 12013756563)) (node (lf 8120639541) (lf 909808494965243924) (lf 8120639541) (lf 8120639541)) (node (lf 12839492372788972978204) (lf 7969822183543728963604) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 8657969217)) (node (node (lf 8117288054694580748428) (lf 981890277923356716) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15302492360) (lf 1099000915765919782) (lf 15302492360) (lf 15302492360)) (node (lf 1925227) (lf 972867685371740196) (lf 1925227) (lf 1925227)) (lf 3473723)) (node (node (lf 7046897703) (lf 131953610063926) (lf 7046897703) (lf 7046897703)) (node (lf 13758980237) (lf 122610042732624) (lf 13758980237) (lf 13758980237)) (node (lf 16846332147) (lf 7969822200036403380274) (lf 16846332147) (lf 16846332147)) (lf 3309933))) (node (node (node (lf 24740957888523) (lf 112159850332176) (lf 24740957888523) (lf 24740957888523)) (node (lf 12416622771) (lf 136354072559706) (lf 12416622771) (lf 12416622771)) (node (lf 1777753) (lf 828739304229896204) (lf 1777753) (lf 1777753)) (lf 14020102025499227619436)) (node (node (lf 12080873621) (lf 14362001432) (lf 12080873621) (lf 12080873621)) (node (lf 11585104751532957909018) (lf 1004396186398179364) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827023) (lf 972858890352525332) (lf 1827023) (lf 1827023)) (lf 3178765)) (node (node (lf 1269911) (lf 14630469676) (lf 1269911) (lf 1269911)) (node (lf 1035945575865450695) (lf 1004418177570586674) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 68727060930605) (lf 9003074047650059616292) (lf 68727060930605) (lf 68727060930605)) (lf 3195211)) (node (node (lf 1053944579064422562) (lf 9150503900445091135552) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532684431) (lf 990910671653404760) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434676543674628493180980) (lf 909828286778523704) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3449251)))) (node (node (node (node (lf 90119) (lf 100066497314840) (lf 90119) (lf 90119)) (node (lf 16040452263) (lf 113263388508236) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 6051198665889813790732) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1062958370959196230) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956875) (lf 105557411594264) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 1004403881369075724) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 972854492306014220) (lf 51133398212635) (lf 51133398212635)) (lf 1056891)) (node (node (lf 6107144219) (lf 109961632350236) (lf 6107144219) (lf 6107144219)) (node (lf 105565599989916) (lf 1098968476817285156) (lf 105565599989916) (lf 105565599989916)) (node (lf 7852597349) (lf 765702103586127908) (lf 7852597349) (lf 7852597349)) (lf 3522845)) (node (node (lf 352291) (lf 105565196386356) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 1004413780866187334) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399366860) (lf 1062940778772955174) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3408215))) (node (node (node (lf 1171591) (lf 1116994973108994106) (lf 1171591) (lf 1171591)) (node (lf 32439150206995) (lf 13825114190) (lf 32439150206995) (lf 32439150206995)) (node (lf 1089990970954113170) (lf 8117306059743079727116) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775554745) (lf 129749620686928) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805715085) (lf 12080021528) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813337) (lf 1098955282677751820) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294605) (lf 738671709728833556) (lf 51133398294605) (lf 51133398294605)) (lf 2023663)) (node (node (lf 10478164982626875818004) (lf 98961684070444) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441222253865320504) (lf 972882534013272102) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040911015) (lf 8707691955289546227748) (lf 16040911015) (lf 16040911015)) (lf 3457327)) (node (node (lf 6912598055) (lf 864791189650931766) (lf 6912598055) (lf 6912598055)) (node (lf 51132727140427) (lf 1004418179181199434) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129722695761) (lf 8707773023381373927466) (lf 62129722695761) (lf 62129722695761)) (lf 3514795))) (node (node (node (lf 5033271307) (lf 9664036880) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 1117012562409111636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151126) (lf 7969759128750899150860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 1098999263142936668) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 1080969471201902616) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 1004418175557320724) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053652125) (lf 9002839851673342902292) (lf 139103053652125) (lf 139103053652125)) (lf 17249018097)) (node (node (lf 778273) (lf 13422362668) (lf 778273) (lf 778273)) (node (lf 47834058006599) (lf 122606955659306) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 7969939285930133831716) (lf 16040960235) (lf 16040960235)) (lf 3440961)) (node (node (lf 162734700691494) (lf 105565599039546) (lf 162734700691494) (lf 162734700691494)) (node (lf 15906611405) (lf 129757338239056) (lf 15906611405) (lf 15906611405)) (node (lf 16577880243) (lf 9002839868166017318962) (lf 16577880243) (lf 16577880243)) (lf 3408241))) (node (node (node (lf 42334217805837) (lf 117657408552976) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170901) (lf 138554572243056) (lf 12148170901) (lf 12148170901)) (node (lf 48934106505241) (lf 7969885229540465754124) (lf 48934106505241) (lf 48934106505241)) (lf 14020102025498824900700)) (node (node (lf 5838921751) (lf 16643981336) (lf 5838921751) (lf 5838921751)) (node (lf 16845856947) (lf 891802892548751396) (lf 16845856947) (lf 16845856947)) (node (lf 942187) (lf 6272640672762163413028) (lf 942187) (lf 942187)) (lf 3326221)) (node (node (lf 1237135) (lf 1117024657037197356) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442438) (lf 97863514972210) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 110016382146554406048989228) (lf 765703203097755686) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342667)) (node (node (lf 24741897609229) (lf 119859653066816) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998018190) (lf 1062968266563772504) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028069) (lf 990893079265935416) (lf 139104933028069) (lf 139104933028069)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 819744752848519196) (lf 1138823) (lf 1138823)) (node (lf 12953444497) (lf 13690896460) (lf 12953444497) (lf 12953444497)) (node (lf 102158438020456222141603906) (lf 7969660049559096819724) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 972888577166475338) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 360472) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 1004413776973873164) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439179) (lf 8707854071681992327180) (lf 121510733439179) (lf 121510733439179)) (lf 1007711)) (node (node (lf 12550643867) (lf 117658213859356) (lf 12550643867) (lf 12550643867)) (node (lf 138550948823196) (lf 860285396503117862) (lf 138550948823196) (lf 138550948823196)) (node (lf 7852564517) (lf 801730898994544676) (lf 7852564517) (lf 7852564517)) (lf 3260709)) (node (node (lf 1400995) (lf 8855337974269622157364) (lf 1400995) (lf 1400995)) (node (lf 129207314784459) (lf 972886377539240006) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449731119) (lf 990883184466690086) (lf 7449731119) (lf 7449731119)) (lf 3227993))) (node (node (node (lf 11208351879) (lf 13825761358) (lf 11208351879) (lf 11208351879)) (node (lf 92487031319405306755432466) (lf 8855401038958056620110) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045651) (lf 6272640659568023879692) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641107641) (lf 972892975212986450) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5570207763) (lf 864791188308672536) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 860278798225293332) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398229021) (lf 6789149498030877360148) (lf 51133398229021) (lf 51133398229021)) (lf 1958079)) (node (node (lf 10537361557) (lf 918834384642424876) (lf 10537361557) (lf 10537361557)) (node (lf 1581217) (lf 105014501376038) (lf 1581217) (lf 1581217)) (node (lf 1108016365720617126) (lf 7969885242734605287460) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309875)) (node (node (lf 127005875364007) (lf 9298023804341949300790) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688525) (lf 1004423676739420234) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194349) (lf 8117540263416377835562) (lf 16175194349) (lf 16175194349)) (lf 3309923))) (node (node (node (lf 11476770955) (lf 8855247882485865283600) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 1117024657037197396) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415315) (lf 7453286323483111211020) (lf 135804250415315) (lf 135804250415315)) (lf 16846315739)) (node (node (lf 46732801187861) (lf 13690830872) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184567) (lf 81370840555540) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135028616763637916) (lf 81370840432660) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3162371)) (node (node (lf 188431) (lf 1080976068271767596) (lf 188431) (lf 188431)) (node (lf 98531217821732469624815622) (lf 1004423674591936554) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 972867686445547556) (lf 16040943819) (lf 16040943819)) (lf 3547567)) (node (node (lf 58827026571307) (lf 1116994970223018042) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 990907373118521426) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 8707836078174203740210) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539313))) (node (node (node (lf 81000834017453136398098442) (lf 138548129792016) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416622741) (lf 105015306608690) (lf 12416622741) (lf 12416622741)) (node (lf 66526426865689) (lf 7969903243938975268876) (lf 66526426865689) (lf 66526426865689)) (lf 16980599021)) (node (node (lf 14429642887) (lf 810733698323677212) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 90166329475108) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 7969741127546529169444) (lf 1925349) (lf 1925349)) (lf 3490065)) (node (node (lf 1826959) (lf 100067235512366) (lf 1826959) (lf 1826959)) (node (lf 57730333745223) (lf 1004411580903374904) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104396091627) (lf 7453313359374526644262) (lf 139104396091627) (lf 139104396091627)) (lf 3244369)) (node (node (lf 1351139264859291684) (lf 9150666030031676768320) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 62127843434569) (lf 120953259155548) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135043461982863588) (lf 7969939296925250109496) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 136350381572140) (lf 1335435) (lf 1335435)) (node (lf 12886327440) (lf 8855401037858544992332) (lf 12886327440) (lf 12886327440)) (node (lf 102158438020456222074355730) (lf 6272631652368769122316) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440295481) (lf 1098989367538286666) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892968591) (lf 837765192095219736) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 972854491702034444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 9003074034455920082956) (lf 120410684874907) (lf 120410684874907)) (lf 2105595)) (node (node (lf 12550627467) (lf 138548935098396) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 891817740720455718) (lf 516151) (lf 516151)) (node (lf 2007269) (lf 9002812838871671652388) (lf 2007269) (lf 2007269)) (lf 3162411)) (node (node (lf 6778363941) (lf 12080283700) (lf 6778363941) (lf 6778363941)) (node (lf 120410416439435) (lf 108858631249990) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 8707664936990316838954) (lf 16175194287) (lf 16175194287)) (lf 3539291))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (node (lf 133602945179827) (lf 136353267253326) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133264076821) (lf 747674509326467084) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445854497302812229816) (lf 1098993765584797778) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013707411) (lf 1116992771199516696) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 828743701672427540) (lf 4362543157) (lf 4362543157)) (node (lf 68725718556701) (lf 8707628896098669903892) (lf 68725718556701) (lf 68725718556701)) (lf 8658067569)) (node (node (lf 10537312397) (lf 864793387331960876) (lf 10537312397) (lf 10537312397)) (node (lf 680003) (lf 1062940778773078054) (lf 680003) (lf 680003)) (node (lf 8121098345) (lf 7969903257133114802212) (lf 8121098345) (lf 8121098345)) (lf 3522871)) (node (node (lf 1035927981061849222) (lf 12214501430) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162573) (lf 1062972121162809418) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679251) (lf 9003001993354556440618) (lf 7852679251) (lf 7852679251)) (lf 3309929))) (node (node (node (lf 13624369291) (lf 102264245534736) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 136353804124246) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 7305739392490930634764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846119099)) (node (node (lf 98966516703378) (lf 1080977167783411736) (lf 98966516703378) (lf 98966516703378)) (node (lf 136352328261814) (lf 1098959680724262932) (lf 136352328261814) (lf 136352328261814)) (node (lf 778327) (lf 8117513229723985657876) (lf 778327) (lf 778327)) (lf 3285391)) (node (node (lf 1319063) (lf 688172) (lf 1319063) (lf 1319063)) (node (lf 113812943986823) (lf 1098971775352168490) (lf 113812943986823) (lf 113812943986823)) (node (lf 15772246187) (lf 8707854084876131860516) (lf 15772246187) (lf 15772246187)) (lf 3260743)) (node (node (lf 102816082649227) (lf 138550948364346) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 1062964968028889170) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867061) (lf 8707755016679445807160) (lf 68727597867061) (lf 68727597867061)) (lf 3342709))) (node (node (node (lf 112710479126669) (lf 10469212184) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148056213) (lf 134153237332063) (lf 12148056213) (lf 12148056213)) (node (lf 136354006221000) (lf 972854491232206860) (lf 136354006221000) (lf 136354006221000)) (lf 141304224653533)) (node (node (lf 10330428900450345598996) (lf 9150368772665060474908) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16980123835) (lf 972867685841567780) (lf 16980123835) (lf 16980123835)) (node (lf 1990887) (lf 6567806592340562624548) (lf 1990887) (lf 1990887)) (lf 3326229)) (node (node (lf 4362346525) (lf 9150666020136072118318) (lf 4362346525) (lf 4362346525)) (node (lf 14564270279) (lf 972882535221231672) (lf 14564270279) (lf 14564270279)) (node (lf 132507057823949) (lf 8117396146029278461990) (lf 132507057823949) (lf 132507057823949)) (lf 3162451)) (node (node (lf 11142112669538808283150) (lf 113263120072776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388905489) (lf 1098999263142862940) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135041812513980596) (lf 8707836081472738623544) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 10939924496) (lf 90117) (lf 90117)) (node (lf 11745452175) (lf 131954818023496) (lf 11745452175) (lf 11745452175)) (node (lf 101553901283135817486237712) (lf 134155384815720) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986667575) (lf 1098979471933636664) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 98959536521240) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 1004393985764278284) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 945832894541742092) (lf 1794139) (lf 1794139)) (lf 16980549853)) (node (node (lf 10330573028833030774804) (lf 105563585773596) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980123829) (lf 90166933577764) (lf 16980123829) (lf 16980123829)) (node (lf 1089999768121016482) (lf 7748398213060121411620) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3440925)) (node (node (lf 12953329821) (lf 9150404814656219037748) (lf 12953329821) (lf 12953329821)) (node (lf 99739700883462732043010058) (lf 1098979471933562936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080994218402152652) (lf 8707773021182350671910) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3342675))) (node (node (node (lf 2483200005) (lf 12215148598) (lf 2483200005) (lf 2483200005)) (node (lf 16107700368) (lf 138552156323916) (lf 16107700368) (lf 16107700368)) (node (lf 119861130453138) (lf 738667310071709708) (lf 119861130453138) (lf 119861130453138)) (node (lf 113643749955258445950943288) (lf 1062968266563715152) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956877) (lf 837768490630152216) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 122604942589964) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 738671708118220820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056439)) (node (node (lf 15944730714125) (lf 819754091852234796) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564847) (lf 122606687223846) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 7969822192339821985828) (lf 7047274535) (lf 7047274535)) (lf 3359023)) (node (node (lf 125356406513826) (lf 138550545711156) (lf 125356406513826) (lf 125356406513826)) (node (lf 1053962173263995018) (lf 1099000917913403462) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16040714415) (lf 828755796904312874) (lf 16040714415) (lf 16040714415)) (lf 3293533))) (node (node (node (lf 1638544) (lf 9663873040) (lf 1638544) (lf 1638544)) (node (lf 8929061901273753084066) (lf 1080981565829988436) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106587207) (lf 6789167508031340363788) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 1062968266563846232) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 1116994970222805016) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119897) (lf 1004413777510744084) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766861) (lf 8117396136133673811988) (lf 139103053766861) (lf 139103053766861)) (lf 17249050873)) (node (node (lf 270363) (lf 12885426220) (lf 270363) (lf 270363)) (node (lf 1867976) (lf 1004403883382341674) (lf 1867976) (lf 1867976)) (node (lf 7315742795) (lf 90166933454884) (lf 7315742795) (lf 7315742795)) (lf 3350935)) (node (node (lf 7046897701) (lf 138550679928886) (lf 7046897701) (lf 7046897701)) (node (lf 130306960629963) (lf 122610311200848) (lf 130306960629963) (lf 130306960629963)) (node (lf 16443662547) (lf 8117396152626348228658) (lf 16443662547) (lf 16443662547)) (lf 3342701))) (node (node (node (lf 24740957921293) (lf 113259361976336) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740181) (lf 138553095848026) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882133) (lf 8707691942095406694412) (lf 66526426882133) (lf 66526426882133)) (lf 14020102025499227619420)) (node (node (lf 1237015) (lf 14630469656) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 1004400584444756004) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876645) (lf 8707836061681529323540) (lf 876645) (lf 876645)) (lf 3195149)) (node (node (lf 1269903) (lf 16107044908) (lf 1269903) (lf 1269903)) (node (lf 963883583378350214) (lf 972875382422962226) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 62129722466349) (lf 6789167522324991524902) (lf 62129722466349) (lf 62129722466349)) (lf 3244363)) (node (node (lf 1053937981793255562) (lf 113262583201856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998051014) (lf 1004423677678944344) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028083) (lf 8707773031077955321912) (lf 139104933028083) (lf 139104933028083)) (lf 3473785)))) (node (node (node (node (lf 155655) (lf 102265520603160) (lf 155655) (lf 155655)) (node (lf 96218744414351) (lf 8855365009061525962828) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 7305577262904345001996) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 972888576092667978) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956871) (lf 112155286667288) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957911) (lf 891789698409218060) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 8707836057283482812428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056887)) (node (node (lf 6107389979) (lf 112160655638556) (lf 6107389979) (lf 6107389979)) (node (lf 138551351525556) (lf 1099000915631702052) (lf 138551351525556) (lf 138551351525556)) (node (lf 7047258149) (lf 8707628904894762926116) (lf 7047258149) (lf 7047258149)) (lf 3490079)) (node (node (lf 417827) (lf 8855301945472603127860) (lf 417827) (lf 417827)) (node (lf 120410416455883) (lf 122608834707526) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 8117540261217354580006) (lf 1957999) (lf 1957999)) (lf 3424599))) (node (node (node (lf 1237127) (lf 12886237248) (lf 1237127) (lf 1237127)) (node (lf 63225878454323) (lf 1080977167783460942) (lf 63225878454323) (lf 63225878454323)) (node (lf 51133264076883) (lf 738667311682322444) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905775325369) (lf 134148204068944) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1319057) (lf 1080962874132037656) (lf 1319057) (lf 1319057)) (node (lf 66524279136309) (lf 1099000914021089292) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605909) (lf 8707601874500905631764) (lf 68725718605909) (lf 68725718605909)) (lf 2023647)) (node (node (lf 10478164982626875817996) (lf 12080021548) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11806492703664705568800) (lf 1004421475300212774) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 9002839860469435924516) (lf 16577781959) (lf 16577781959)) (lf 3522863)) (node (node (lf 3691307015) (lf 105565330604086) (lf 3691307015) (lf 3691307015)) (node (lf 59928820162635) (lf 972888576562495562) (lf 59928820162635) (lf 59928820162635)) (node (lf 70926084153425) (lf 972870983906623530) (lf 70926084153425) (lf 70926084153425)) (lf 3162467))) (node (node (node (lf 5033517067) (lf 7379508356586416799760) (lf 5033517067) (lf 5033517067)) (node (lf 1482805) (lf 16107044948) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 765688909446594572) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 1099008059235991656) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004497941) (lf 1116998268757737496) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 972858889748545556) (lf 8120639513) (lf 8120639513)) (node (lf 138553297944780) (lf 7969885233938512265236) (lf 138553297944780) (lf 138553297944780)) (lf 17249018049)) (node (node (lf 221207) (lf 1080973869248479276) (lf 221207) (lf 221207)) (node (lf 98531217821735768226848834) (lf 972870984376451114) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 8707809048879858073636) (lf 16846266603) (lf 16846266603)) (lf 3473729)) (node (node (lf 162734700691492) (lf 112162668904506) (lf 162734700691492) (lf 162734700691492)) (node (lf 14832738445) (lf 134155384815696) (lf 14832738445) (lf 14832738445)) (node (lf 16846315731) (lf 97863514849330) (lf 16846315731) (lf 16846315731)) (lf 3457393))) (node (node (node (lf 80999653353768227677749252) (lf 119856431841296) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16443154611) (lf 138555109113976) (lf 16443154611) (lf 16443154611)) (node (lf 66526426882073) (lf 891789699013197836) (lf 66526426882073) (lf 66526426882073)) (lf 139105067245805)) (node (node (lf 12282159251) (lf 16912449560) (lf 12282159251) (lf 12282159251)) (node (lf 12550758555) (lf 1004411579561197604) (lf 12550758555) (lf 12550758555)) (node (lf 942147) (lf 6789149506826970382372) (lf 942147) (lf 942147)) (lf 3375377)) (node (node (lf 1564823) (lf 1135043453861691436) (lf 1564823) (lf 1564823)) (node (lf 1646665) (lf 1062947375842844722) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630434348) (lf 8707628905994274553894) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3359055)) (node (node (lf 59926403964965) (lf 131954281152576) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523156041) (lf 1062972122102333528) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104933028021) (lf 101162049732664) (lf 139104933028021) (lf 139104933028021)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (node (lf 16174817455) (lf 1080976068271833164) (lf 16174817455) (lf 16174817455)) (node (lf 102157552558725185994768402) (lf 666609717644263436) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 8707836091368343273546) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 131948911886360) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 122604942393356) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 9003001976861882023948) (lf 121510733439131) (lf 121510733439131)) (lf 974943)) (node (node (lf 14698127515) (lf 119857237147676) (lf 14698127515) (lf 14698127515)) (node (lf 138551351476380) (lf 1004400584578973734) (lf 138551351476380) (lf 138551351476380)) (node (lf 16443613413) (lf 7969795170742057713700) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 1466531) (lf 112162266251316) (lf 1466531) (lf 1466531)) (node (lf 120410282221707) (lf 1004421477447696454) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194347) (lf 1062940778773151782) (lf 16175194347) (lf 16175194347)) (lf 3293529))) (node (node (node (lf 13355835527) (lf 1080977167783411747) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319406406267060242) (lf 119860592590926) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51132995624981) (lf 6789149493632830849036) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956054201) (lf 8707836095766389784658) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5570453523) (lf 100061195714584) (lf 5570453523) (lf 5570453523)) (node (lf 3825655833) (lf 1004393986301149204) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605853) (lf 747678907372978196) (lf 68725718605853) (lf 68725718605853)) (lf 9445859000902036996286)) (node (node (lf 10537361549) (lf 927841584031383596) (lf 10537361549) (lf 10537361549)) (node (lf 2105537) (lf 91266445205542) (lf 2105537) (lf 2105537)) (node (lf 7584161895) (lf 8117459195324550135844) (lf 7584161895) (lf 7584161895)) (lf 3326259)) (node (node (lf 819750800901554310) (lf 109963377180726) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 111057654505546) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952557) (lf 972870984980430890) (lf 17248952557) (lf 17248952557)) (lf 3342691))) (node (node (node (lf 13624254603) (lf 819734302656217104) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 1135043453861691476) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 801717704855011340) (lf 135804116164807) (lf 135804116164807)) (lf 16846315707)) (node (node (lf 83418980840614172431630340) (lf 1080976068271767576) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532897460) (lf 122605479460884) (lf 105565532897460) (lf 105565532897460)) (node (lf 138553297830044) (lf 1062930883168305172) (lf 138553297830044) (lf 138553297830044)) (lf 3187075)) (node (node (lf 778263) (lf 1117004865827602476) (lf 778263) (lf 778263)) (node (lf 98531217821735768159698950) (lf 93465468461098) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 8707836070477622345764) (lf 16040943787) (lf 16040943787)) (lf 3162439)) (node (node (lf 58827831877675) (lf 119859250413626) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535523139655) (lf 1004423677276291154) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 1098976173398753330) (lf 2007157) (lf 2007157)) (lf 3178869))) (node (node (node (lf 81000834017453136196747268) (lf 85764859985944) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16443187381) (lf 105015709261880) (lf 16443187381) (lf 16443187381)) (node (lf 66526426767385) (lf 909804097522712588) (lf 66526426767385) (lf 66526426767385)) (lf 16980599005)) (node (node (lf 14429905047) (lf 864776894657429532) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 122606553006116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 8117315080136474017828) (lf 1990885) (lf 1990885)) (lf 3522833)) (node (node (lf 8191210140627507527822) (lf 9150503890549486485550) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333810761) (lf 1004413779926663224) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507057873101) (lf 828753596270444582) (lf 132507057873101) (lf 132507057873101)) (lf 3260753)) (node (node (lf 1351139264859291660) (lf 112163608428616) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 44535523123217) (lf 122610311299164) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298276040563618513076) (lf 945857083797553208) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 11678277678) (lf 1335443) (lf 1335443)) (node (lf 16107700398) (lf 119860458373196) (lf 16107700398) (lf 16107700398)) (node (lf 133605361377491) (lf 6567779557548658819084) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077785) (lf 972892974139195472) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7600842263877932630150) (lf 11677319192) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 1004421473555382284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 6125057704176870785044) (lf 138003407855771) (lf 138003407855771)) (lf 2105591)) (node (node (lf 14698111115) (lf 9150666010240467468316) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 1004411579695415334) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 7305739405685070168100) (lf 16443547813) (lf 16443547813)) (lf 3309867)) (node (node (lf 88255274414894044026257412) (lf 117659824472116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 129206509461643) (lf 122608834904134) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 7453313361573549899818) (lf 16040943823) (lf 16040943823)) (lf 3178845))) (node (node (node (lf 13490069639) (lf 14631067738) (lf 13490069639) (lf 13490069639)) (node (lf 102816619585683) (lf 138552290541646) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610133) (lf 7969741114352389636108) (lf 64327403610133) (lf 64327403610133)) (node (lf 1121531563521802424) (lf 9003074072938827055186) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161191059) (lf 1135007169977434136) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 1004403881905946644) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718491165) (lf 6789203541226405904404) (lf 68725718491165) (lf 68725718491165)) (lf 8658067521)) (node (node (lf 121506572181645) (lf 12482723884) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369609417) (lf 1062972118746890278) (lf 15369609417) (lf 15369609417)) (node (lf 7584161865) (lf 8117477209723059650596) (lf 7584161865) (lf 7584161865)) (lf 3359035)) (node (node (lf 8486322024707295297670) (lf 1116992771199762486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468941) (lf 1098989367538212938) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679219) (lf 1062942977796407338) (lf 7852679219) (lf 7852679219)) (lf 3178861))) (node (node (node (lf 13624500363) (lf 7600923328666862616592) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 138552827412566) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 7453313345080875483148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9298289549712696230074)) (node (node (lf 10470203538) (lf 1117005965339246616) (lf 10470203538) (lf 10470203538)) (node (lf 136352328261812) (lf 1099000914557960212) (lf 136352328261812) (lf 136352328261812)) (node (lf 778319) (lf 945837292588253204) (lf 778319) (lf 778319)) (lf 3293443)) (node (node (lf 1319055) (lf 136347495596076) (lf 1319055) (lf 1319055)) (node (lf 127008023060679) (lf 1004411580500721714) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 9003001990056021557284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293511)) (node (node (lf 129205167055019) (lf 109964048269376) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532717255) (lf 1062972121699680338) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528305913909) (lf 9002902921859335503928) (lf 66528305913909) (lf 66528305913909)) (lf 3252619))) (node (node (node (lf 85771571798154) (lf 1080949679992307736) (lf 85771571798154) (lf 85771571798154)) (node (lf 16443154581) (lf 1004384090159480844) (lf 16443154581) (lf 16443154581)) (node (lf 14564376776) (lf 76972793921548) (lf 14564376776) (lf 14564376776)) (lf 17249050861)) (node (node (lf 10330573015638421454868) (lf 7379508363183486566428) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12550840477) (lf 1004421475165995044) (lf 12550840477) (lf 12550840477)) (node (lf 1892515) (lf 6789167521225479897124) (lf 1892515) (lf 1892515)) (lf 3375385)) (node (node (lf 2214797329) (lf 6863008549512073887796) (lf 2214797329) (lf 2214797329)) (node (lf 1777865) (lf 1004421476508172344) (lf 1777865) (lf 1777865)) (node (lf 139104396091597) (lf 828753597881057318) (lf 139104396091597) (lf 139104396091597)) (lf 3195219)) (node (node (lf 11142328850567594852390) (lf 8855365006862502707272) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843418129) (lf 1099000919389798492) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135043461982748852) (lf 9002983986652628320312) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 10939105304) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 136352864600136) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540220432) (lf 1099008059235991647) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130803) (lf 9003074058645175894072) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 100059182366744) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 1004396184787566604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 8707809035685718540300) (lf 51133398278219) (lf 51133398278219)) (lf 16980484317)) (node (node (lf 1269787) (lf 7600959364060951412764) (lf 1269787) (lf 1269787)) (node (lf 16980123805) (lf 1062939679261450276) (lf 16980123805) (lf 16980123805)) (node (lf 1876069) (lf 7969759141945038684196) (lf 1876069) (lf 1876069)) (lf 3473693)) (node (node (lf 303139) (lf 102266661453876) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 1099000916973879352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135039063399416012) (lf 972868784883367974) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3424597))) (node (node (node (lf 1105927) (lf 864793393975787578) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 9150666036628746534988) (lf 1466419) (lf 1466419)) (node (lf 133055269986450) (lf 7748371178268217606156) (lf 133055269986450) (lf 133055269986450)) (node (lf 113643749955258445950812216) (lf 1098997064119550032) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1187983) (lf 864790088797028376) (lf 1187983) (lf 1187983)) (node (lf 35737953558581) (lf 1062926485121916940) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 7748371182666264117268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056431)) (node (node (lf 18143888187405) (lf 864790088797028396) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 945860936248999974) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 8117396144929766834212) (lf 6912794663) (lf 6912794663)) (lf 3408175)) (node (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212746) (lf 122609103142986) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8855513644349823500462) (lf 8707691958588081111082) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342685))) (node (node (node (lf 1138699) (lf 85771570872336) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 1117010363385823316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003847) (lf 7305676342096147333132) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 1098997064119681112) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 918839882200645656) (lf 14161436819) (lf 14161436819)) (node (lf 4362543129) (lf 122605479264276) (lf 4362543129) (lf 4362543129)) (node (lf 121510733389981) (lf 828743702276407316) (lf 121510733389981) (lf 121510733389981)) (lf 17249050865)) (node (node (lf 270359) (lf 1080969471201902636) (lf 270359) (lf 270359)) (node (lf 1867980) (lf 1004411579963850794) (lf 1867980) (lf 1867980)) (node (lf 7315742763) (lf 1062939679261327396) (lf 7315742763) (lf 7315742763)) (lf 3375425)) (node (node (lf 162731479318564) (lf 9150666024534118629430) (lf 162731479318564) (lf 162731479318564)) (node (lf 121509793849485) (lf 6980100176) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443662515) (lf 828760194950823986) (lf 16443662515) (lf 16443662515)) (lf 3285391))) (node (node (node (lf 42334217707533) (lf 9664364560) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025331) (lf 9150666044325327929434) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106603545) (lf 9002839847275296391180) (lf 48934106603545) (lf 48934106603545)) (lf 14020102025499227553884)) (node (node (lf 3691192343) (lf 1117012562409111576) (lf 3691192343) (lf 3691192343)) (node (lf 12550824107) (lf 860288694903832612) (lf 12550824107) (lf 12550824107)) (node (lf 876647) (lf 9002983966861419020308) (lf 876647) (lf 876647)) (lf 3244301)) (node (node (lf 1564827) (lf 16643981356) (lf 1564827) (lf 1564827)) (node (lf 1035941177416278150) (lf 1004421476105519154) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 68726792233005) (lf 7969759143044550311974) (lf 68726792233005) (lf 68726792233005)) (lf 3260747)) (node (node (lf 1053944578863022218) (lf 12885590080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999912930287337614) (lf 118754235899992) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641320629) (lf 9002920936257845018680) (lf 136905641320629) (lf 136905641320629)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 1335320) (lf 286739) (lf 286739)) (node (lf 131403384971407) (lf 9150512914241415659596) (lf 131403384971407) (lf 131403384971407)) (node (lf 63227623530515) (lf 7453151215494289850380) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577880279) (lf 111057654382666) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 5637505048) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 1004411577950584844) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 9002983962463372509196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056879)) (node (node (lf 10537361555) (lf 113260167282716) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671697354908) (lf 860280998456541222) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7852630117) (lf 9002776810074652622884) (lf 7852630117) (lf 7852630117)) (lf 3178789)) (node (node (lf 1351843) (lf 9150449850652492824628) (lf 1351843) (lf 1351843)) (node (lf 129206509478091) (lf 945864779774967878) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211023) (lf 972868785957175334) (lf 7584211023) (lf 7584211023)) (lf 3490135))) (node (node (node (lf 1368199) (lf 13423108168) (lf 1368199) (lf 1368199)) (node (lf 63225878470707) (lf 1117005965339295822) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327403610195) (lf 8707601870102859120652) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303956283609) (lf 1099008059235991632) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1204243) (lf 1116991671687872536) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 738671709124853780) (lf 4362543159) (lf 4362543159)) (node (lf 51133398294557) (lf 9002749779680795328532) (lf 51133398294557) (lf 51133398294557)) (lf 2023615)) (node (node (lf 10478164980977407000588) (lf 1080962874132037676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441222253865320480) (lf 990896932522786854) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577781927) (lf 7453376408669798318116) (lf 16577781927) (lf 16577781927)) (lf 3162419)) (node (node (lf 6912663591) (lf 8855301946572114755638) (lf 6912663591) (lf 6912663591)) (node (lf 44535388921869) (lf 1004421477716131914) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577380161132323242088) (lf 1062942977796210730) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195235))) (node (node (node (lf 9597722763) (lf 810727103401459728) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 16643981396) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 6789203536828359393292) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16980599003)) (node (node (lf 46731190542357) (lf 1135012667535654936) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719541) (lf 1004421474092253204) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510666272924) (lf 7969903248337021779988) (lf 121510666272924) (lf 121510666272924)) (lf 17248952513)) (node (node (lf 221199) (lf 963882476215304236) (lf 221199) (lf 221199)) (node (lf 98530627489893313900199942) (lf 1004421475568648234) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726091) (lf 9002956954059747770404) (lf 15906726091) (lf 15906726091)) (lf 3506497)) (node (node (lf 1400875) (lf 113262180548666) (lf 1400875) (lf 1400875)) (node (lf 15906480269) (lf 972892974609006674) (lf 15906480269) (lf 15906480269)) (node (lf 16846315699) (lf 1062947375842721842) (lf 16846315699) (lf 16846315699)) (lf 3482023))) (node (node (node (lf 81000833945388945089052676) (lf 131951059927056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702322573461) (lf 9298276037806919712880) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426865737) (lf 8707754992490189996044) (lf 66526426865737) (lf 66526426865737)) (lf 16980599029)) (node (node (lf 14429642899) (lf 1117024657037197336) (lf 14429642899) (lf 14429642899)) (node (lf 16845856939) (lf 909817291058266148) (lf 16845856939) (lf 16845856939)) (node (lf 106994141370981130044981282) (lf 7305658340891777351716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408145)) (node (node (lf 1826967) (lf 6715425586424339398702) (lf 1826967) (lf 1826967)) (node (lf 48933703852103) (lf 1062972119552196658) (lf 48933703852103) (lf 48933703852103)) (node (lf 110016824868412175078228012) (lf 6789203551122010554406) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3178833)) (node (node (lf 59926403964941) (lf 136352327729216) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434573) (lf 1098997064119607384) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905641205941) (lf 1062950674377605176) (lf 136905641205941) (lf 136905641205941)) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 105564055535660) (lf 1335431) (lf 1335431)) (node (lf 16174669969) (lf 1135019264605585484) (lf 16174669969) (lf 16174669969)) (node (lf 102158438002440724053245970) (lf 8707529812508821061644) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 990902975675990090) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 136347495268376) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 945832893937762316) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 1062926485121990668) (lf 138003542139083) (lf 138003542139083)) (lf 909407)) (node (node (lf 12550627475) (lf 131951865233436) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 860288695038050342) (lf 532543) (lf 532543)) (node (lf 1941733) (lf 8117369123332002562084) (lf 1941733) (lf 1941733)) (lf 3326245)) (node (node (lf 1351717) (lf 113261777895476) (lf 1351717) (lf 1351717)) (node (lf 129206375243915) (lf 990900776048754758) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194343) (lf 1098969576328986662) (lf 16175194343) (lf 16175194343)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 1335380) (lf 11208417415) (lf 11208417415)) (node (lf 102816619602099) (lf 8855419053356566134862) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158293) (lf 7305658327697637818380) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284696) (lf 9002984000946279481426) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10134659219) (lf 12214255640) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 1004396185324437524) (lf 8120639543) (lf 8120639543)) (node (lf 68725718556749) (lf 747678908983590932) (lf 68725718556749) (lf 68725718556749)) (lf 2105473)) (node (node (lf 14832345243) (lf 12214255660) (lf 14832345243) (lf 14832345243)) (node (lf 581699) (lf 122606687420454) (lf 581699) (lf 581699)) (node (lf 7047274569) (lf 891802893152731172) (lf 7047274569) (lf 7047274569)) (lf 3359031)) (node (node (lf 1035927981531652258) (lf 112162400469046) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625501773) (lf 122609103339594) (lf 59929625501773) (lf 59929625501773)) (node (lf 140753663541484) (lf 8707836073776157229098) (lf 140753663541484) (lf 140753663541484)) (lf 3178857))) (node (node (node (lf 11476787339) (lf 100065222246416) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 119861129461846) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 801717706465624076) (lf 118211661586583) (lf 118211661586583)) (lf 16846250203)) (node (node (lf 83418980840616371454885892) (lf 1117004865827602456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1116998273120780468) (lf 1062930883168428052) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826911) (lf 1098959680724140052) (lf 1826911) (lf 1826911)) (lf 3219847)) (node (node (lf 516111) (lf 1135019264605519916) (lf 516111) (lf 516111)) (node (lf 118211393167559) (lf 1062942977796333610) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 9002983975657512042532) (lf 16846250187) (lf 16846250187)) (lf 3211591)) (node (node (lf 90068884478223274941366282) (lf 131953878499386) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806795) (lf 115455701016658) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528306159701) (lf 7969885253729721565240) (lf 66528306159701) (lf 66528306159701)) (lf 3277173))) (node (node (node (lf 81000834017453136398098436) (lf 810733698323546136) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101716973625493) (lf 122609103093823) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601495457864) (lf 8707773006888699510796) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 141304224719069)) (node (node (lf 963870385950048390) (lf 85767544471580) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953542837) (lf 945846088077295652) (lf 12953542837) (lf 12953542837)) (node (lf 1876131) (lf 8707610890496253411364) (lf 1876131) (lf 1876131)) (lf 3178773)) (node (node (lf 2214830105) (lf 11677630510) (lf 2214830105) (lf 2214830105)) (node (lf 14564270279) (lf 122607895183416) (lf 14564270279) (lf 14564270279)) (node (lf 139104127639757) (lf 7748461264554416341030) (lf 139104127639757) (lf 139104127639757)) (lf 3293521)) (node (node (lf 1433647) (lf 927851480038883400) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 1062970465587028060) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135043461982863540) (lf 8117540271112959230008) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3506557)))) (node (node (node (node (lf 89070240874630) (lf 819754099167117364) (lf 89070240874630) (lf 89070240874630)) (node (lf 16107552912) (lf 8855419052257054507084) (lf 16107552912) (lf 16107552912)) (node (lf 120410953375891) (lf 6789140486433576091660) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306077753) (lf 1098993765584617552) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 1080959575597105176) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 990868890211549196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 6272631656766815633428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105583)) (node (node (lf 14698373275) (lf 9298275991627431346204) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 909832139229970470) (lf 1581247) (lf 1581247)) (node (lf 1876133) (lf 7453313358275015016484) (lf 1876133) (lf 1876133)) (lf 3391789)) (node (node (lf 12080947362) (lf 119858847760436) (lf 12080947362) (lf 12080947362)) (node (lf 1053962173398221003) (lf 1062958370959122502) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040943791) (lf 828755795293700138) (lf 16040943791) (lf 16040943791)) (lf 3195229))) (node (node (node (lf 1179782) (lf 16107462768) (lf 1179782) (lf 1179782)) (node (lf 133603213631667) (lf 9150666037728258162766) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 8117315066942334484492) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315055288) (lf 990910672257384536) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12013723795) (lf 102260219002904) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 891794096455729172) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839492372788973043788) (lf 801722102901522452) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 8658034801)) (node (node (lf 14832345237) (lf 918839882200645676) (lf 14832345237) (lf 14832345237)) (node (lf 15302492360) (lf 1098983323579875366) (lf 15302492360) (lf 15302492360)) (node (lf 8121032777) (lf 909817291662245924) (lf 8121032777) (lf 8121032777)) (lf 3391803)) (node (node (lf 3825524773) (lf 117659958689846) (lf 3825524773) (lf 3825524773)) (node (lf 14832738507) (lf 1099000918181838922) (lf 14832738507) (lf 14832738507)) (node (lf 7718199347) (lf 9003074050948594499626) (lf 7718199347) (lf 7718199347)) (lf 3195245))) (node (node (node (lf 7453250302387237781643) (lf 105562780467216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 9150666042126304673878) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 828739302619283468) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072701)) (node (node (lf 12080816274) (lf 688152) (lf 12080816274) (lf 12080816274)) (node (lf 1531963) (lf 860278799299035172) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 9002956945263654748180) (lf 1827035) (lf 1827035)) (lf 3318163)) (node (node (lf 1564833) (lf 14362001452) (lf 1564833) (lf 1564833)) (node (lf 118210990497927) (lf 1004413779524010034) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 1062939679261524004) (lf 1941613) (lf 1941613)) (lf 3342663)) (node (node (lf 129204361715851) (lf 112163071557696) (lf 129204361715851) (lf 129204361715851)) (node (lf 113813078204559) (lf 1098993765584724050) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 909828285167910968) (lf 68727329169461) (lf 68727329169461)) (lf 3408249))) (node (node (node (lf 112159850864778) (lf 1116978477548142616) (lf 112159850864778) (lf 112159850864778)) (node (lf 134702322458773) (lf 738667311078342668) (lf 134702322458773) (lf 134702322458773)) (node (lf 16644776150) (lf 1062926485121794060) (lf 16644776150) (lf 16644776150)) (lf 17249050845)) (node (node (lf 84628054252200188107210772) (lf 98966515908636) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980074677) (lf 990882084351082532) (lf 16980074677) (lf 16980074677)) (node (lf 1990891) (lf 7305676355290286866468) (lf 1990891) (lf 1990891)) (lf 3424537)) (node (node (lf 4362346521) (lf 7084369478396991160372) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 105015709335608) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 8707691956389057855526) (lf 139104127590605) (lf 139104127590605)) (lf 3227987)) (node (node (lf 11142328850567594852366) (lf 13422461000) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843385361) (lf 129749620686943) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023543) (lf 990893080071340088) (lf 2023543) (lf 2023543)) (lf 3506559))))) (node (node (node (node (node (lf 548869) (lf 98966985670680) (lf 548869) (lf 548869)) (node (lf 11745419407) (lf 138551887888456) (lf 11745419407) (lf 11745419407)) (node (lf 12396716465226405969936) (lf 1099008066416705644) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16712130791) (lf 8707836089169320017990) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 102258474057752) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 1004400582834143244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978123) (lf 8117540246923703418892) (lf 67626206978123) (lf 67626206978123)) (lf 9445872513900345131228)) (node (node (lf 3959660571) (lf 8043681221830785957916) (lf 3959660571) (lf 3959660571)) (node (lf 16980025501) (lf 1062972118612672548) (lf 16980025501) (lf 16980025501)) (node (lf 7315726437) (lf 8117333094534983532580) (lf 7315726437) (lf 7315726437)) (lf 3490077)) (node (node (lf 319523) (lf 7527136372163099492404) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 909835982755938374) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135037413930598604) (lf 91266445082662) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3359063))) (node (node (node (lf 4765048839) (lf 12483584058) (lf 4765048839) (lf 4765048839)) (node (lf 32439284441139) (lf 963883575726997582) (lf 32439284441139) (lf 32439284441139)) (node (lf 133055538421906) (lf 7969732107153134878732) (lf 133055538421906) (lf 133055538421906)) (node (lf 136905775554777) (lf 120953259130960) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1187981) (lf 927840484519739416) (lf 1187981) (lf 1187981)) (node (lf 3825655861) (lf 1062972117002059788) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 7969732111551181389844) (lf 1810525) (lf 1810525)) (lf 2056415)) (node (node (lf 51129237020685) (lf 900818886352863276) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441187619047669792) (lf 1004418176765280294) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040911047) (lf 828752498369429540) (lf 16040911047) (lf 16040911047)) (lf 3440943)) (node (node (lf 3691372583) (lf 7527136373262611120182) (lf 3691372583) (lf 3691372583)) (node (lf 1679437) (lf 945866978798223434) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 8707755008982864412714) (lf 1974385) (lf 1974385)) (lf 3318163))) (node (node (node (lf 2885787659) (lf 79170474704912) (lf 2885787659) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 14630469716) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215151174) (lf 765688907835981836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255135803) (lf 9003074076237361938520) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 12885426200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 945837291984273428) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766813) (lf 8707691946493453205524) (lf 139103053766813) (lf 139103053766813)) (lf 17249050817)) (node (node (lf 270351) (lf 1116998268757737516) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 1004413778987139114) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 1098968476817162276) (lf 7181262891) (lf 7181262891)) (lf 3408193)) (node (node (lf 162734700544036) (lf 9298276005921082507318) (lf 162734700544036) (lf 162734700544036)) (node (lf 130305886871693) (lf 14966128720) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880275) (lf 8707691962986127622194) (lf 16577880275) (lf 16577880275)) (lf 3375473))) (node (node (node (lf 24740957888517) (lf 1134986279256752144) (lf 24740957888517) (lf 24740957888517)) (node (lf 12148170917) (lf 136355548954736) (lf 12148170917) (lf 12148170917)) (node (lf 66526426882121) (lf 891789697402585100) (lf 66526426882121) (lf 66526426882121)) (lf 14020088513050675347548)) (node (node (lf 5838675991) (lf 16107044888) (lf 5838675991) (lf 5838675991)) (node (lf 12550824091) (lf 1004403882979688484) (lf 12550824091) (lf 12550824091)) (node (lf 942183) (lf 1098959680724336660) (lf 942183) (lf 942183)) (lf 3293453)) (node (node (lf 1826971) (lf 16912449580) (lf 1826971) (lf 1826971)) (node (lf 1035945575462789254) (lf 1004423675128807474) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 110016824881924623630630988) (lf 8117333095634495160358) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293515)) (node (node (lf 8633913991695749628042) (lf 117660629778496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 122610042863704) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664576181) (lf 972878680488017976) (lf 139104664576181) (lf 139104664576181)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136350381572120) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 981896874993287244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 666609716033650700) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 1062960569982255178) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 117653515894808) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669479) (lf 909804096918732812) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825607806998102042) (lf 990868890815528972) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1056863)) (node (node (lf 10537361547) (lf 10469670940) (lf 10537361547) (lf 10537361547)) (node (lf 138551351525532) (lf 1004396186532397094) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315693605) (lf 6789203550022498926628) (lf 7315693605) (lf 7315693605)) (lf 3227941)) (node (node (lf 1368227) (lf 109963242962996) (lf 1368227) (lf 1368227)) (node (lf 113813212455051) (lf 1004418178912763974) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584210991) (lf 8707836071577133973542) (lf 7584210991) (lf 7584210991)) (lf 3178841))) (node (node (node (lf 1630343) (lf 13691543628) (lf 1630343) (lf 1630343)) (node (lf 92487031301390908245950482) (lf 117661569302606) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369429) (lf 9002749775282748817420) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956283577) (lf 8117540285406610391122) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 1135006070465789976) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 1004392886789505044) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 6272640663966070390804) (lf 68725718605901) (lf 68725718605901)) (lf 1958111)) (node (node (lf 10478164982626875768844) (lf 864791188308672556) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1581241) (lf 1004423674323501094) (lf 1581241) (lf 1581241)) (node (lf 15503777959) (lf 891802891542118436) (lf 15503777959) (lf 15503777959)) (lf 3277107)) (node (node (lf 100617059360903) (lf 9150449851752004452406) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625469003) (lf 990902975072010314) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242064) (lf 7969939289228668715050) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3260771))) (node (node (node (lf 10403029131) (lf 98965710602256) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 16912449620) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 7305712370893166362636) (lf 119311441748167) (lf 119311441748167)) (lf 16980598971)) (node (node (lf 46732801155093) (lf 13422362648) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297269) (lf 1004423673115541524) (lf 136901614297269) (lf 136901614297269)) (node (lf 138553297944732) (lf 972858889278717972) (lf 138553297944732) (lf 138553297944732)) (lf 1157563659344281792)) (node (node (lf 778267) (lf 13690830892) (lf 778267) (lf 778267)) (node (lf 98531217785703672605851654) (lf 990885382885965866) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 8117540260117842952228) (lf 15906726059) (lf 15906726059)) (lf 3522881)) (node (node (lf 32438747504683) (lf 12482936890) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970472097464460) (lf 1004421478253002834) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16309182643) (lf 972875383026942002) (lf 16309182643) (lf 16309182643)) (lf 3506545))) (node (node (node (lf 81000834017446539126980612) (lf 136349106503696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416622757) (lf 105013293342740) (lf 12416622757) (lf 12416622757)) (node (lf 48933972287513) (lf 9002902897670079692812) (lf 48933972287513) (lf 48933972287513)) (lf 139105067180253)) (node (node (lf 12282159239) (lf 1135043453861691416) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 1004413778584485924) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 747687703466000420) (lf 1892581) (lf 1892581)) (lf 3457297)) (node (node (lf 1564815) (lf 98967723868206) (lf 1564815) (lf 1564815)) (node (lf 57729796874311) (lf 1099000916571226162) (lf 57729796874311) (lf 57729796874311)) (node (lf 110016824881924623227781164) (lf 7305739406784581795878) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3211601)) (node (node (lf 59926403915789) (lf 138551351017536) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523155985) (lf 1099000919121363032) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664461493) (lf 1098979471933440056) (lf 139104664461493) (lf 139104664461493)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 1335340) (lf 1204363) (lf 1204363)) (node (lf 16174817425) (lf 117661435084876) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020455122562727954) (lf 6125057699778824273932) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 1062960569982451786) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 810743593928343576) (lf 13892706439) (lf 13892706439)) (node (lf 135801968320663) (lf 1004418175020449804) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855819) (lf 1098955282677825548) (lf 138003407855819) (lf 138003407855819)) (lf 115457138689183988937637950)) (node (node (lf 14698111123) (lf 136349911810076) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 1004403883113906214) (lf 516155) (lf 516155)) (node (lf 15906676901) (lf 8707664933691781955620) (lf 15906676901) (lf 15906676901)) (lf 3424553)) (node (node (lf 3557138469) (lf 963869282075836468) (lf 3557138469) (lf 3557138469)) (node (lf 129207314800843) (lf 1004423676470984774) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 9003074048749571244070) (lf 16175194319) (lf 16175194319)) (lf 3490139))) (node (node (node (lf 13355901063) (lf 688195) (lf 13355901063) (lf 13355901063)) (node (lf 100617462112403) (lf 131955220676686) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672078421) (lf 7453232280287582666764) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153058410315284664) (lf 9003002015344788996178) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403094675) (lf 1080963973643681816) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 1004400583371014164) (lf 66524279136281) (lf 66524279136281)) (node (lf 51132995575837) (lf 765693307493105684) (lf 51132995575837) (lf 51132995575837)) (lf 8658067577)) (node (node (lf 10805813397) (lf 1116992771199516716) (lf 10805813397) (lf 10805813397)) (node (lf 614467) (lf 1062954526560845862) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 8707755005684329529380) (lf 66528037642313) (lf 66528037642313)) (lf 3424567)) (node (node (lf 1035923583015338118) (lf 113261912113206) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140365) (lf 1062960569982378058) (lf 51132727140365) (lf 51132727140365)) (node (lf 1990771) (lf 990885383489945642) (lf 1990771) (lf 1990771)) (lf 3211625))) (node (node (node (lf 11476885643) (lf 837748701165731856) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 131955757547606) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 8707664920497642422284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846250171)) (node (node (lf 99516339626131) (lf 13825064984) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998273120780468) (lf 1062972117538930708) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778331) (lf 7969939277134040809492) (lf 778331) (lf 778331)) (lf 3260675)) (node (node (lf 86441664369572614215221262) (lf 13825065004) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486189767) (lf 1062972119015325738) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250155) (lf 990882084955062308) (lf 16846250155) (lf 16846250155)) (lf 3227975)) (node (node (lf 90068884532266470469812234) (lf 136351925076026) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523139599) (lf 122609640210514) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727597867093) (lf 891813888269008952) (lf 68727597867093) (lf 68727597867093)) (lf 3309941))) (node (node (node (lf 112710479093899) (lf 837755296490422296) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025317) (lf 120959097626716) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762043081) (lf 9002920912068589207564) (lf 136903762043081) (lf 136903762043081)) (lf 17249050869)) (node (node (lf 48932092846101) (lf 10469343260) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953542813) (lf 1004418176631062564) (lf 12953542813) (lf 12953542813)) (node (lf 1925351) (lf 9002758795676143108132) (lf 1925351) (lf 1925351)) (lf 3293461)) (node (node (lf 2214830097) (lf 1116988373153251374) (lf 2214830097) (lf 2214830097)) (node (lf 1646791) (lf 1004418177973239864) (lf 1646791) (lf 1646791)) (node (lf 139104396091621) (lf 7969822193439333613606) (lf 139104396091621) (lf 139104396091621)) (lf 3342673)) (node (node (lf 25841409253391) (lf 8043708267617806041160) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418185) (lf 1062972122370768988) (lf 62127843418185) (lf 62127843418185)) (node (lf 1117027414004498612) (lf 972878681561825336) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3539325)))) (node (node (node (node (lf 1409392645) (lf 12080930868) (lf 1409392645) (lf 1409392645)) (node (lf 131954281660560) (lf 131955086458956) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605092909203) (lf 7305649320498383061004) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305946681) (lf 990910671452045392) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1224996691971784716) (lf 1116988373152940056) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651826838) (lf 1004423672578670604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 6567779561946705330196) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105567)) (node (node (lf 8043618171440365453450) (lf 918829986595848236) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 1004413778718703654) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 828752496758816804) (lf 1892455) (lf 1892455)) (lf 3457325)) (node (node (lf 15302172834) (lf 131953475846196) (lf 15302172834) (lf 15302172834)) (node (lf 981897982156300426) (lf 1062972120894373958) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040911055) (lf 7969822195638356869162) (lf 16040911055) (lf 16040911055)) (lf 3244381))) (node (node (node (lf 13422952582) (lf 16644333688) (lf 13422952582) (lf 13422952582)) (node (lf 133602945163411) (lf 981902372551442516) (lf 133602945163411) (lf 133602945163411)) (node (lf 12544308436063486623764) (lf 747674510937079820) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153058410180837560) (lf 8707854113463434182744) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14161207443) (lf 12482723864) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 1004411578487455764) (lf 3825639449) (lf 3825639449)) (node (lf 12839352759550854397980) (lf 828743700665794580) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 8658034753)) (node (node (lf 14832345229) (lf 963875879145439276) (lf 14832345229) (lf 14832345229)) (node (lf 1671368) (lf 1098969576328912934) (lf 1671368) (lf 1671368)) (node (lf 108807751488355205487820872) (lf 8707773020082839044132) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3440955)) (node (node (lf 7046750245) (lf 119858981978166) (lf 7046750245) (lf 7046750245)) (node (lf 15906480331) (lf 122609640030288) (lf 15906480331) (lf 15906480331)) (node (lf 16577896691) (lf 828760193340211250) (lf 16577896691) (lf 16577896691)) (lf 3244397))) (node (node (node (lf 1155085) (lf 109960827043856) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 131956025983066) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 7969822179145682452492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329366109)) (node (node (lf 98966516703378) (lf 136347495596056) (lf 98966516703378) (lf 98966516703378)) (node (lf 11584834533905444192282) (lf 1004393987374891044) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827031) (lf 8117540251321749930004) (lf 1827031) (lf 1827031)) (lf 3326211)) (node (node (lf 1826977) (lf 1080981565829988396) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 122607492530226) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930637) (lf 1098968476817358884) (lf 68727060930637) (lf 68727060930637)) (lf 3162443)) (node (node (lf 837765199679471754) (lf 8855355995265201438784) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717199) (lf 1099000918718709842) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434528969722038816768052) (lf 7969903268128231079992) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3424633))) (node (node (node (lf 112160656171146) (lf 1134992876326060056) (lf 112160656171146) (lf 112160656171146)) (node (lf 9002839869819446395028) (lf 1004392886252634124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354006221000) (lf 1098955282677628940) (lf 136354006221000) (lf 136354006221000)) (lf 139104664527069)) (node (node (lf 10330573028832560988180) (lf 8855247889082935050268) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16980074653) (lf 1004423674189283364) (lf 16980074653) (lf 16980074653)) (node (lf 1925283) (lf 7453250307880231714852) (lf 1925283) (lf 1925283)) (lf 3490073)) (node (node (lf 4362346513) (lf 100067638165556) (lf 4362346513) (lf 4362346513)) (node (lf 50033081294923) (lf 1062950674377728056) (lf 50033081294923) (lf 50033081294923)) (node (lf 9298240007368016167116) (lf 9002839861568947552294) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3277139)) (node (node (lf 11142328850567594819598) (lf 117661166649416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716465226540220488) (lf 129757338239080) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8121147479) (lf 9003002001051137835064) (lf 8121147479) (lf 8121147479)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p25634 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa7a150c32105410bce18f82f28373063c0dc41b5831e06d20ddc18f037507960c881e484170154105424183260902122c193048906ce0c781b288bf137c22f445d89be117222dc4df08b50a661908298853b0c8414e424983260922121c1930485091e0c9824683cf06440f3445789be115a22cc4df08b1129626e84a489431374250449f89ba127a251c4dd094526360c8898c8343146c0d04e7d89be39f2742c1931d093a2e1908e8a9def04f407046fd8fc21bf238bc7e10e2d1e363d4878c8e6f1f8439b4e659cca08ba3ebc6f70fad3bd629686368f6f14543db4ef38ae215dc2814ef1807214bc1b44095812a024400e4eef831a3b04776c4ef033d3bae08d808902e51c263a887089dd3042c323840b091511e626f84789dcf11c423188e09dcb16542c985028fbf1f843ef48b185960ad416388b09dc708040f04ee18a3a067a76ec69b0d461a1a769c5cf1db926be4d78ed29dbf137c308835b08b93b7606284249db71b147448ebd0a053b662ac85029daf00b401e4ed5877a0d124d7c2c5056626ba769c8b9055a232a768ce4f08162962767c0bb084d3b3675e8ec09d97036c764c01300793b1e217837b15f53b0e7618afe9d8b137c23e4ec395ee10ac57d4ec1805a06e275fc4dd09be108275ec52d0a521aca117c18b045d3aee05d84249d131b147444eb98a2e067a75bc29f01de01024c6c55900b60792450c8a103ad260e2d0859d0a05075e0c4804703ad25f623989fe915b11ac2348a04914339bc37042ab85562284456897d0592260a456c2af056e2632450c2ab115a228415888a49d6b1a8c34c863c9d670c7c2e085c505e51c6e19b85470e36062402581d68def1e9c37b4eb18d0617d237cc7430df13abe28b85b49d5b13dc27c865a9ca714bc7294eab81a204a2041c58f0636020c0fe427d8d760caa0d0c18d04fa0682754ce950d861aca753c4e109be0da2396c7e90e593a9675285610ac6288a752c94f0abe259a751c0c508510a1618c8284847f007472b823f05393a86029839e9d37137c2c4801d021a05ca391c7fb0e451c063f887009d2b192c3248502836f063c0db4e53831e394a1f3c4e101320f9a748c05307453a36323810b05c13a262c986b29d0f137418f86590d653a162e780c5048939ee2df85030c0e17da6f8c4ed1d2215b21a8c525004e0d42275c4eb1bed1dfe053803c8c7f193c359463b8c7e1a6c31d4719813a01f236cc7bf0e1d1b4e362864d0d0d13ae28c8dfb0db239ec2dd8dc10a3a14546918df91d0e13ac6ef805318be0084746870d0da61c643bf8e8889d71b6428a8df90a3a348c74385191bf639ec2dc8df109d613a402280170a0a13cc2138de709060eac2d483871cbe15a273dce7b0a2a37e273dce7b0a3a348a73dc6d90a0a06147438e7b066e150c74283771bce37541d585a90a4215a4749c4ed1d231eec3f487aa9d0b150c74283ab1bcd39ee28c86d91d0e37ec2828ddf00a6317c01081bf1aee1dfc38c86d30e1a3a3474e82551b811dfe36c8ddf00b6367c2a28e87030a011400884f509de07540fa81b68db33a4c28c8dfb1d2a13d428e8d231d3600747508e911982008c28a8df9030a141427884ef1cf606dc6cf81f50a8a07ac0cd870d0e221b4c36c87190faa075474f804b1bea377c1de877e9d4316e42dd8df1018a370274fc65f087a17823bfc77f07453a4628e8d231d2a13d42778b7916f606fc6bb81b7040e3a4274ec185004207bc0cd4e9b89ea097c12a8cc11b8202e400e4e99814e01f274bc54503da15a23dfc7db0f7d3a560168e939aee14740df8d229d2313d400e80b5015600f2744c1bf1aed39ee27a84ef037e3a223bfc77f087a10d46fa84911be11dfe3bf87d51cf6178432f8df49d1f1b643ea85e09d1b37dc0c2850509ea13cc2778b7916f639fc0cd8cc1037e092c05c8d77048e09140168293036e0b9c00e809102e604dc06c4e8b8c2a03cc14e4e899aee08040db4e858a2a37e428e8d231d0e37dc28284ef008a0cdc6f385a91d0a15a472f83849d0f07ac0f78d9f00a2317a742c01107a20f4c1b28dd49d070f2c1a24e81886a02c406a4e7f8a22097c0cd4e7d8c2a03cc22d4e7b890612446f883390b7202c420b475f8ebe1fa437047e58dfe1ea43f2456f8c9a12822b5c05100f5001e1d5800689c715bc271856a9cf302d406c4e778a860ebc2b64e758ab2016c1d040b780a208040f140b5816e02d40b94e658e5a1fa43e943e78b460f9a003c00700063992739c4e107cd1d6e3d3875a9ce31fa43af47538da61d4a737c7e90e3139b600b80de9cd71d543b04e69865e0b6a733c6d90efd000600380010a420d3a3dbc3c906891b5636a87b6833b063413c819c8e5f1b6439747558daa1d52732c5430709398e0c6827503391c6e1c286dd0e3539862b68e5f8ebe1fa43dd4e5d8a320d1272dc18d03391d9e05c80de8dbb1b743b3419f831a067a0d1c18d0345396605d80de8ddf1f34377458981da03c400e45858b1213c42c24e5781de03ac00e4e558c9a044c2504e53807206e20aac155029a191417186650bf71cec3fd87ec865b0c5419645f58bf613cc2fa42ab9ca6395416182ab1161395672989af0552232a729c2bd054a0aec45c420b831e082c0ef42d785120b5a1f5c3f907d6218a728c031006a05ca727ca6108c62952726c3c10689) (q (ReplayFast.packedGroup 6 0x7bc5404fc586420c741698fc49f8f1a041854fc59f8a0c7458a82ad056622927e2cfc116220c8418e8fc515ba3f0e1268fc29f8b3f045888321063a3f1459e82511f853f167e08b1106420c740d08ab1049e3f0e1698b149f830c7c19082431ed213cc2e28ab103462cf412f8adc9f7f0c841918fbd805a06ca7d3c46b1f4d3eee18b86450f5d1cd639a87449f731b04378c17f0de13ede50189f907ea217a7a2c41f08bd17362e68f449f6b19143324fb3997e37bc12f8d1e9f631a6c22e4faf82c2129278dce7307d20e5c78d4fad823a1964250408b8112022c00e4fab8c260a827d4c60301d20a1a79fc1cf1e7d3e9e07385ff08911cfe39b873e9f43395c00e823705393a967d08ea512c53e9625984ad149d3e8e15b80e50c020a1a7d0cea514d2159450f497d92fa380430f8e4a92fb186c3108e04915b11ac2388a4088cf22b447488cf08ce2382456c8ad12fa29627cfc0f308bd030e2ff8624817f030c05f81729f3b21bc1f78a38895f1aec32184af1e6d3e6e18f811102e53d4604b85971ea13e66089839109453e5e533886f07ea28e27cac5a301320fa2782c0931e090a1607482849f27073c78e4f91826e02d27c7c2e31f160cb27c6c2e31f171cf43a34f8980a23e1e2a781e29f0b191c085873b05c53e0e4378a6707f628827c0c5c50bed3aae08484ad1d553d2e3d78f4a9eff13cc0d14f7d8aae07927bdc14b05c53de632186649eef245c25d8a209ed302e4120473981e6117234bc7390d2d05560e781548107073c0418f6905c50a1630182849eeb0e4c08d84a29ee30e2c7b84e8981d2180c7444f73822e05ca7b8c6990d3a3dbe2518f6d82c639ca7b5c70902553da639e87249e43041c3228f2102553d9e38486629ecb058c2514f638daa1eb27b0c0b501b93d7e74f801c9ebb3a7c01e4f5b8dfa1d241954f098c9a3c227acc35907c93d5e2bd85b49eab13c427e85f69ea7146c0d14f5186b20fa2087c32d02561c1c3a6410d821a043c00e4f4f8b863aea7a6c1730526083a7a5c7c70b5d3d2628c85f68ed71ba43e143d98ed60f627a3c60d0d653d162e486b29e8716440fe4f418d52083a79fc1070c8a0b8a79ec54f03c13cee28c83429e731aec79bc32d1e6b1994799c7c50e8d3cc60bf80650de13cbe36a86e29e5b044c7844f258d823c92246c64706fe1232795c32b0dfe0402794ce57053d3c9e32c84a48de30cb437880a09e4b3bec791ced10b5d3c8633287098e121fda78fc05f03de07a41e7898d1b59311e0f78c469e3b042c32382e2989331240f78db49e370d5c2814f19805a06da78bc14305c53c5628a833c9e27039c0804f118d760cb2787c51703453c3608984a29e170424259864309193c261c584a29e0f143c0f78e9d0db215b2782c38f00b93c0e1c583e69d9b1f1c391873b1d9a07f20aac6450cca05543f6872303f93c0608e865909453bfe06681289dfb0d541f486a908b93bee0bc8ef98d820cb2775c5990b691bc6378874c9dd30f9c10e4ee3820e04aa76dc05300fd3b463a787d08dff1bfc3a64ecd829a0b8a0ffc59103fd122e321848a9d6f01e40a04e9f805200ac0b946db8db61b7a744c1570f611bce05085af0de61f4273fc59707d126be03d88b1802200f23ffc561195513b63d984ec8ffb069c67547fb8b2e16d23fcc35508b91fc606285cf048d1fbe0c78eda847f0c8411f47eb86423ada3f4cee71da11f860c78ecc8fb7143474f47d589ba3baa3e6c4d71dd11ea63258e888e37012c38d47a7831e3b8a3cbc8b1135d09f618a827c8ea3008c73f40b7832202da0fec31b03f907560c481d487130cdc1c4434b866a0d2a143c319050d07fe18d81fe83f30c6c0fc4385866e0e120fdc31b03f5066e0c2819a8467062c1194231831608c2195c31506550ca618a8328864f0c541934415867210521a6c33506990d3e19a834e86a70cd41a944118672104220cc3390831104e19c8412891b135c24643d989b60f623a7c7510e9d1ce63a887388e571d4439547218ea21c82379c7510de5055e3d481568e0f1ea438347438f521e5a378c7a90de11bfe3d486fe801f1d0c00747158e861c52374c7430dd11cce3a187328db71e9c36d47a38f4e1e8a3c9c7a70f251dd63d387748dcf1e9c37347818f4e1e023e5c7cd0f951ca63e687288e3f1f3438f47858fc21e123c5c7e10f151f163f887ee8f2b1fc43ca473d8fe21cf238ec7f10e391ebe3fd87ae8f0f1fec3c3476b8ff61daa39dc7fb0e751cd63fd87348f671f143ea47a18f8a1e823cfc7db0f3d1dc63ed87708ec71f6c3b146e58fb61b923b7c7eb0edd1eae3f487aa8da31fa436847798fd21de234bc7ff0d2d1ec63fe86968f5f1fe434b44ed8f5e13b23d6c7ad09d91eae3d584ec8e171ecc27646df8f6213b20abc70b02ad003e36f800e8db71b6c00746d78dae003a368c6d1001d0b7e18b82de85c30c5c17042e3862e0b8a247c4d7091d122e26b848a888f1364223444989b21122226c4d90899112e26c844a87070cdc1c14387866e0e1a1c0c3370701105e19c84168adf13742b74ec1831e3b0276cc1911db13a8e2e78ea29d3b143c74e4e8d862e3a321a8c33506a139562638e54841f0c8c10741df8322077a0f1c19103c507860c881e0893b137424e43e589c20f921f1c4e107c50fa627083e885370c8414d429f8642) (ReplayFast.packedGroup 6 0x137c2708bc707a628b42358a26a0e7137c8374ea789be13742118ebf002613e475350719806137c8398ad3087641c283ac7631f8d41ce60184df207e2f5c216907197ce41be1bd847aa0db13c40f2506b805e3a9a834c4dd079604fc266436389be13841b14ffb89de3fea1b1c02f06ee0d8a833c4dd148d419613d85f8a0c71374270906180b615641d2505d8b8a091a829c3bd20bd412e34184cea08f197426747e9a08e1fa48298bd68fd33afc27987e912da2f9a3f4c7e92096411c829d0530816237281dc65d20751fa6230869f0d56417431a8ad30fd240fc5eb505f89ba13841ce84f106891fa626f84dd08fa2f9c3f488dca0bb300c5f3843b11b9416e172830aa0b3137c26e8ea2a0af02e406e47d78fae178282ac2730d0d414e26e88e2a0a321e447184b311d5413e1258f529e87021c7a1504d86f240c2825d04117ad41263608328a08f137c4704f339e66198a822c3f5145d410e05d842885af0cbc16b503f89be137481f50418b863afa81fc0bb084540f6342903b827a133a28bc51704de068a81cc6171d8940de5468ef1150540d613c81a2a0671374270854d073940c601783629e6f1aec3218f3696431b2431e463f8d8a18fa437cb2110dd40be2848ff8a05b07bc3a849df8092150c4ef502b89fa07923c0cfad07491cc63c08730a0531b2431a90278d5216d2812c61b08e9408e2a78586a043153c2c1501f8ab20e8a80ec3b90b5215a280dc201036d406602483b300dd405e08984a4a02b1204304847aa02708040f14b378a8616a459b4fc78092150c7e344d18cba048426850118a8a07b40eb500f851206e27e3c3b307093e7e30a8f9e9cc301242a183b31cc20e127c0c26d1f0106b618f831d04e63f1a0d5c187035606b436d4eb184e618c4758410f82f2043a806c5130bf1402e2a68586962b1d3c3f34733878a2c52385c2310e661c2a804c6bf0655401e05d80daa00b13f42f85003874e01fa735c7d701a92ac62a2856881a70f1c558400781ee034a000c3d3000e39ac00050019cd60e127ffc5c308493ff615b82c9125d3fee27b8586961b078458681de82bb3efc0ae4ff58a2617c427e857e9fe71f9407e467f8a2619fc2f84fef802603727f4c6810bf13f4e023806e9d230c7c19181e78ab2016c0f34b3d8f1a1ec259bc3ab0ad12cc62a287aa96532ca450b4b2d8a8e0e12594ca2108d6234258ec50904ae2c72592ce670eb12c862358868963b16ec7fc4b198f021c4a588c3eb13f20fbc42f4b0d89ee00440dd4ab18a9a3a420aec15d15612b7628a834495030ddc1a149df8e1a1c4c3878e710dce1efc1c2806f07ea15a2491c52106950576590815d12462cf45888515166e3f4c278843d165a277c5868b310e1e1efc21a8b251dc22b7428885a90ad20e9c1dc83ab15022c7458ac4911d212c460ae8923167a10ec4b68b289247248c1398ff491e7113c1b3c02f06cd05767f78ee115ba008c479892304960c840ae8b2d161a1c3438987110e5a1bdc3d980d501a62c645888b3d04e62c5407b82af05922ca44dd8fc98bda25b2588c8f302f2248c1258fe90bc2177c35d82c906562c543a482610e6e2c447d1822e96333b847f98adc961b277c7708add0046248c1258ff30335277e7708add063e0c747e48b0d03d607a459b8a810d0a04fc187415d9dc22b740c28323063a057459e89df16321d424efc15d167a3fa47708add0a223fbc011892304961c4c38886f70f66277a7f9c50b16612c667e48b0d03d208640538a8082bb146425380c90d6205bc0ae816506860d141bb8b1916420fa451483d3163a0f045408ff182823f46093890e91e73b8456e892304962cc42858ff31562008c7f7819b0e261bdc7e88b3d04e62c5447980d301ee3fc2479cab11fa22cf44798b2d08723fc67e08b289fa323cc5968ee115ba2cc4285892304963fcc558802303361c443d987130dee3fbc7f4843d13bf03542f0865d1fe123ce4798ee115ba2cc4285892304963fcc558802303361c443d9870d030a277c59e8fe91ff22ca41e587b7067e2cdc1ba8fd316320cd429087aa93bf23cc09f831f063a1a0c18748f393be1edc5408ff3156203240ae8165063a2cb40a0812711e5277e59b8a8116621ac4350831d1fa22c842da85a90772277a7fcc61b0876177a7e8cfd31dc22b74598850b1246092c7f98ab10046066c38787bf074e3f442b44ff78a323a0a558cab1124609c47facb151dc22b740e18b309fe73b8456e8fc9161a07a45408323063a3f827e6c3cd06893f267708add1f9a3f647e44ff182420c7c18e830e9fd316ec7f48b109fdf02c40578b2516220c7c1908fed818a173c1244feb8a9a15fa7f4c31f064216dc2dc8249018a2c927e9c5451fa62c327f3c6e500dd3f961e683409fc7124426849f193e20adc4d6451b8a36067a7f0c0a704313f3618f83231f993f7e4a382b5125d3f7635086ad0c6d3f6e4a382af126d3f6618f83231e793f5e2e282429fab011c0394fd3863e0c8c2a0854303ce016c58e46e58dca1c3a7e8c5a916413f3e18f831d06153f3602881de9f97113c75d4fc58b7a02cc20a4fc3817603727e0c51912db0dec1a1492392da2c447e0892292f7066c2ef87b30e2125b672d8add06420c747e1892386420c8c7e2896d063e25ec72d8add1246073c58681e103be153c0288fc9966e))) (q (q (ReplayFast.packedGroup 6 0x19740e181bf04962dd4591832f005a42240db82db06f60cec27c85f90c6909e61d386e30a8a00048318aa3170200843f4850b04f23f5437086e90dce39bc3e18713202240742b68e9d05ba19740e1824b16ea0cbc186427980022a8c13c86e2956b0cbc1104279874e15140239063170200843f4850b156a09e481e4ab5874e15148318b810a162d0c80e856d156a2f0a5a1c545008e1a9c0b6869f0d561eec3e18e6f0e2a40440ea8e9d05ba07d40e181bf04960c24188832f0d0e2c5c136802d20712ad626e84b312c11b8e000906315461b8c55a4b0f89c61b6474e46e3a0c62e045ab87e9161e2f5c5a18b510dc61abc34f85b5169216a46f884e30f861c5481ece9d2067092c0704df189ba12cc52f4b438fd2418c0e1906716852f5e26e83a7077613345a846e38042142c83184dd09c21b8c389870f0dce1efc0398045074a15045eb46e39d3a070c1258b43065e1b8a5ebd06317ad2c3e8318b0f03862d0a5ebd01d16912c3e0909063027a09c41978b5107761b8e010850b09be13840df8b0f1de200b4844803d05b62d141b5809d0c2e148403a8b490dc616a45eb4b8183de07a45ab4aa3800227de1df90328bab1b9c3898be704960372299c3f512ad103e28e896c84eb0f4c5514001a11627dc2ea903d081e09d45c090470766150c024833700021fa4283903f04f2423474e81c3037e092c299908f1be2419c5bb508f8a0e2f2c5a08b3707a640ee3dd90199ce23f1a6f8c1850b7237c2299c3b30a86141c29985690f821b9c80c809d20f937c628384dd207637c2846c9f70baa40f42078b81208e09d43f4850715e62cdc3dd8e711f8e0f4c419508b93ee412c2ea427989ba1c4c38786e704f141f676480dca08f2bbc8239067827a09c407050478fd2070c5b94b81833a175213cc7bf00e615b40909046800300840008ee115dd000601082750fd206740004275977209d47f78041179240fc5ed836306f62e7c5698bea84eb012419b903f17b61fa4125827904ea098c5838b6d030a00845f380b30e1a1c4c36886e7004a00f404e806f075a2f222efcb9f1de22cea13cc27b1702092c81f8bdb0fd21a7c3558c070c6e14242dc861d04f22c1c5f387110f66177c2168ec517d5103e81e89f70baa103c3f4813d1dc22c1c0f480e104e2419a825c13d09ba412a207c5d503de103c0ce8aee881f07bc2ea840f033a2bca207d03d0baa40fc3f486af0d3e16d42078ee110670d8c575440f8b52150c19b850709be1374270852107a63f1c5188833146a1b7436f840f20f73b8457b400186c62bac579836f000140f62ea89f709ba40f2833c16d0d56070c0df8b43162e09a4016820120730a740d94adf8a9e0792524c5230a422b7c7788aea8bab27dc56185d514913376197822293f7088c1808e5a8dab137434184ca8bab0cdc3f490390d5e1a7c26f84dd09c22b141d683d306de419c1e48ad70b6a141c2a185a91f8e27ec4198a3514621d8473886dd06761b543dd86df145614fc2b385b7081e175430b865d1d7e17c466e506789c22822509c5f904e618f24fbd07d14262b3c4fb8ac2a073137c27085230a422acc7788abe93ef2b6c3f4869f0d5627dc56686350c36419a4fbca1515921214562837b13ee29261b18abe93ef1374270836f07a627da50acebf09e625b2509d07d1426285481c90731491410e26f847a949340fc34f86ab09ba18d4821907b090a10ac524507b97be419e21b8a4ca08713745f78bcf0862410a81cca1320fa285481f903909ba419c5f78bdf085641ea833c7e90c362f3c218906697ff2ffc30e861b16f52ffe5f786211709285681f8bff207e2ea45de843100be1a9c34f8ba5076e25b428a868717720f3c32f8a14a09b137c270904c9657137c2708b2b1de22e4a844c02d008141ee2428a469683137c2708b411de22e8a821c4851491287626f84dd2085284e83e8a1294330d8c5cb4a13976241ec56e903f17a61fa4357869f09be13745fb83b3178616d42d48a1d1432102c509507b97f6017c1e7903f17a62ec428a907b12da2f8a83dc42d20f5421e26f84e10a4614845978ef1172d421626e84ad1435420e2a78580a0fb3974820805f09be13841e78fc117fe41f45f18bd317860d8c5cb844320ff0f4c517507b9786137c270836320f62e5a83ed04109c241f45df907f210628a283fcbbf20fe420e1e9908186c62e3a83fc4dd09c228cc2558681147541f6242906708562f0426e84e106c62e4c1e98a32a0cf12148334bff89be2ea45d68bb108562904221836317112fce26e896097cf142c010819a97af1b5429f426d8b8a02e4136824695a7110c1e98ad2978f293426f88ac95a7137c2708a2e8fd32b4c3f48bf29737137c52047e98fd241045eb84df1f820d8c5f38b9b08562ed62218a4095a71fa48208bd709be13742708683099e132c09e83bd15a62f1c5da8bff17ce10bc1b18b9b20f7110c83cc3d3144d2ffe7e087e89547009c292834e8fd32f1c3f483a720f22a8c1d683b9176a40cc5ff50798fd20e9c26e84e11d422ed41d583a917fe1edc5f950778d0e197c5274fcd8a2a3f32838cebf180713cc1a247e9a0e21fa434f86ab20e62f9c31a8c0308d62932601cc0320e241cc5f386ab0d3e18d483b8bb50d4e137c83c83bd077e2fcc5ff86870cbe296a83cc4df142d41de1b18b9b0fd2) (ReplayFast.packedGroup 6 0x67451f842b08862e6a51fc4a7146a41040af8167152e000409380c903aa05044874a358a32410451a819d1fee0d140d086af0d3e137c27083cd0b6a28fc5e18bd317622fdc521c5a907a6110c5184a3f8d5e1a7c2da84e1147e1b8c5218ba9163a2efa521c4df088610ac2428a430b522e9251fca3f0d5e1a7c2da84dd17b62efc2d48a5e947f137c26e8443085628fa51acff7034241047e0819d09ba13845d68be3179e12147e68b1317d62f042d483d314692c7e2218fc48be717142f94b1b9e3213dc0f04b1784e639a2541cb1715062c6c58f819d09c23f3459d8b1316462c762d483d3146d2c5e58d8b1f033a00040ea8b169637414c0d08a83000207540648b2f02be059c0d08ff115052c5e2708b2307a628a2524c0af0b76399458e41d583aa13cc28c851d1d7e2924585843515ed29260ce81d509e63afc28c8a490a2a41a48298b2b086a2d020eac19d12da0d0c0ea87b71d06414c7708b17163610ec2178b2b20822d065de8aab180e07bc8474b1b8a162eb454d8bc116362faa595c50b152e2ea45df8bdb16370f4c81d8a1c962f3b1c57d8af7087641045854a4994922fec21a8bd2949310f42198bde83ab0754820892d17f610ec5f1492d887a10e45f741d583aa11e621c8433179d07565e9842f17c506761b18b8b033a29245a4419d86c6067458d851b15d62cac357869f00022d040ea8b9f0b6a07bc496825304b211e45ba8b1683ab2d040ce81d509f213bc7f44b4186c6067428d8aeb04e639b2524c36314912cae1b1819d03aa13dc27785a70b522e7c593c6810b0128760f78b3691bf01440538361827201ea0cecb4106c20d8c0ce47d9978e237a1b0c4df09ba16e42dd8b271d4611e20cece6f15d6061458d8b410a12075427c84f701ee0d840ce800114f62d2450e8abb164e2e2419c87ab0a8e02dc5a2419d9cde2bac7368b1b005a2d047378aeb06c21cb412f819d036614240ea84f709de1a7c3558201168a398c59586350c363fe44d087d90e2a3a840f481eb16922e7c05383cd0b0e0c1c0404361963614243e9836104be37c2761c36b06853a860c2875106c139be77681d5a0d607547708aea97af0dac02041d583aa11e45eb8e6d83862c5a003c0b1085e001a0ead06b163600b40b686ab044a075414e81b883ab41ac58d8ec11e320d840ea8aeb04ee2d0412b827716821424736427784ee3d4a736cb1b0b76067439687d31be33fe47318b2a83ab0d8401182530a1607d458d8a49169208045a281e9008e066c3868e6f0e5a0754274819c94931dfc58d4361963600043bf8b4881ef147c291852101ee092c8358a4906c12f5e8358df09493148c29080f70496147c58d8bd71492068c7a984f31682097412b8b171cda11e25ebc25304b211e45eb8b169cdb2c6c14482450026403a23cc4df09c211e21b0c00114f62acc5a440f78a42148c28f80f716560d8458d8e6386f642221b0c4df09c20dd41b0419d85020a245ad80af045d03de73185210a4603dc5a0861b08c21aac34f8635033a237a731c6ab08c21a7c07b8635033a2f1a6f8cb1b17af00b480740f7833a266413980f696271abc34f85b4833b14842918b13033a2d02589c5210a4610b421d8b13164d0676290852320822c9c217842b0002421c7fb8b4881ef148c2908b1701ee06745eb4b13a07e29ea23ccb5b1de22c4a07bc4790a42148c5958b1701ee1aac34f863d0c4223a2593c4df09c22c9c7788b8e88f30dec34f86ab1f8218dc23c4bd7838629225bac28916e30cbc1694b1789be13845b88ef1162d2d5e09c856a9693137c270903684c729ec13190569493137c2708a48968701440f14b318c623b12559c13901c129ee0ce80010fd229ec55781bf15661dfe016877e95af14547f24abb89ba138402983a48343137427083c11d4106760d0906903392a160ce81a10276137426681a107960672532c53f0a863d8a52ec7b50a7d06860ce800114f6398c0d04a51950a418c54841a195121edc55387e90d3e1aac0d0863714a216a45494a5183422aac3f4861d0f6e1abc34f85b5207e2a5c26f84dd14ca29742058a50881f06242838b30833b06742074aa38576294e7ad80fc8dc72ee42428bda881f2b3c75c8ad70a362b6c32f86a70d3e1a1c20785bd84de396a207cadb0fd21a7c3558abb0c6e187453541d7816616f43854001800227dc0eb4279802e036a0ebc6e304f22b340eb840f155d09e6371827900021fa4353869f0d5611845518adb0c6a186c8298acf0d0e197c21b8a529547000482986e3154641045644aa38dc62b3c21582790dc61fa4357869f0b6a177c56246e384f2075c00087e90d5e1a7c0ce9053207e41cc76185b515e6177e2d48a4a8bab12cc523427995ae075c0ce8b0683af00043f48aa30dc609e456b85d503ae40fc5ed45d589be138429185210bbd075e26e84e1030a142c8318b811686075c2a0839d074a005c1d38021037e2cec76b809d0baa3f4a5a1c04720c62e0401084dd09c21b843868be7037e092c59d8ed7013a3f4c03583a7024239b41cf41d7867239bc3d581d70b7a16e416e8b6d04da301a13cc2790002418c5518b810fd21abc34f8ac50b5216d44b142798002417c3718545008e00048318aa3170200843f4850b0d3e1aac1d3827902423f5437086e90dce39bc3e1871303aa40742b68e9d03ea)) (q (ReplayFast.packedGroup 6 0x2cb271bc42f087238da66cc43b086e10b466c50c38a2a430a36dc0270db544e613082a0a26f142c72545298a5206da89ac529041206da22ac4550949274616c89d0a26716e42f0513193fe119446751278b46449a2f3c5ef0bce3b92897c82d105e0fdc41e512d85b20984478512b8bd62caa894c209224f0c0c10d5111969220d2886cc2b0b52308a6ddc1e91b7543562a990d4989307ac62450f5915a29327c9cb491f25438e34e86a92221435e0c990f4a0ab173c86b49d193a209fa58ecb1d21c54046352869d20a916be3608563221a16ba7edcfdb20222252892cc63075a378a891ce0103de349a890c7410e523d0a869c9ed21a6231a84dc0bf0845276e0be880c88e7276c84d89ea88db11cc46788dd08da23a2456c8ad11b9447e36085aea23b270415788e6a23702e406d5119839e07ea88bc501084220fc41c8835102620ec23184ad081638ba88ac69d0d52444e2f58636a22317ac31c510f8d8216b4886ced11df13e4e4ac89cf148e3e4c4ba510ba1a238f2884c1e91a9d111e2ff8446a1df14dc2d64b1d82fa05e443c46658c8a041c33247098d4a045487782f28ccb1c2433249d1a1de0922097cb1d025e230c06689d0a20f299c51c83f1140943fe23090fea20b405c26551039982348c1298dc0a2031fc47cf4eff89723bfa76fcedf0a0543fe85f8466a1fb0fbc51b40c3962a030a87dcdeb0c3637ba87ccde721ef389430e8e208aff15242bf50f5a1de007286bc0c5084d11ce86b847308e227f2879c109020e274a878c8cf07e2235a81ec6b10d5e1aa41508173207a43be35886af017a4262876c6c1065543ae24084eaa1d311cc4164f779eee29aa873ca6711ce11ac52b431989b20c62872c08f07c9429645b82b1119127c685289f09b9f373c6a850e3918e05d448150e193d6278c1f689dca1bf15441d050dd81820b9c12050db8aa6078a86cc05702e5034643c80d11151435e526846f1409435617e81e0a1a711c44f250d18c3a3902867c55303c1383e1f6837f1c1d433601580f481fb05d419587490e9a1bf438380fca18f0aec4d04b3b899215ec59d47ef8d621a9435786a91dca1fbc0c88193218d432e14e829b01de06da864c6a50d5208f4863d0c7054142f64b290bd12b1075e0c581d6a18f058417950c58a921602847c18f03260a6a07ed08f01f9430e2a48582968b167c5a24ffd8d621abc05a80da94a70abc5294fdb9ffa3f6a860c1930b9e140a446c071110621ce44680d110e542fe2c4845ca17b11c444850bb8b8617da85cc5d70cc542de26184a2a14711748518456a16b01540f147098e1204a2859c0e71e5542c607987d4a15f42bc16482bd110542be44482c312490c663228318a15b131c7864ff39fe61892855c2e503c124a6204845e8137005c009809a91e303cc15040e981d21122038c92900e223c2494c0cb019a24a2854c2d10c6d429e63d861d18fd1a5e17c8303048d0c6618c86030d2e3ea2852c2c9055e2712851c0ed084d4286251849d022e109284fc6ff17351f763e287dca13b02d407a509b87e2278a84cc0c102e5425e08e8115084d1f9608087e50c494256079829e826704cc4b24dcf99c2094c6e75093818240f27b5c1091ed63de2848c311094504b6172827e820704b40a1812e81ff040c0a280fea11f052c094508d8d7e3caa845c0350371421e22080f49e5705f4795407b809e01ea842c7f105411f4626186868e431c843e85047a08e299a835c11d05e500e601c81b6a0d309cc31882daa0cf01a461647358d7e05f439a504791ce11c45254311823a044c188503d85ce091a81dc47b084e117a81cc1e3206f0044020502d805a00ac150501d9a8e09446884fa385ca2d02099c46b12b901ee099807a8e6b3e8c39a832aa0230ac4442444b85d607921a4c3490895403e09f808091eb18747234075802e01ea038c0cf11e9000e03a800300e10146028807c86cb00bc1b24ff98022078a0ebc33903ad277e1d589de86bb18341ae4a1d8a1e2872773c50720391f867df87e096933b9c5a44ff1814e01ea593c513164d292612b8a488c7f0c7c31f4fe9830a40b259bc507166d3f9625b90849e8b18347a24f99898a3e62784c4c31e113cb62628f2c8ea306143a84a8581922a127e8c08f1cfd395626e8e54966b2a0c59a4fb7832606447b9c30b1ec70c4c778c11105e50d762808589003a0d7422e4eed871e024c1f24ec7805e0de402047398c2a1ce21f9c3f31f6d3a8608984a082b305840ac814087e73a841f983fd146d3a8643183f110d939be2a883a49cdb149c1b24033806605ca1f5c3eb10c20fcc5044e699cd221b41fb88609cd30ff41fc8a1e9ccb03740a04df182ba06fc0de8b7c978f17341234b9b82fa03f25c4c79f0ef9296626c8a58969323a42328a58968b166c2814b4180a2079259dc69d0d4a1a1a595c6c30c692c8e26e8f72963b05e47714a0b87560f4c5054ad38a3a0d12117c5bb045d28fe12f825715c528d60ce815f02ce3f0451a8a3f1536000406481d515a605040008fd117c52b4e357869f09c2414c36a83c9175a2fac2da8b1d178128fe51a9041033a1abc34f84e1147e2b4c54b8bd30002414c36a83c903aa2ea45ed85b5177e2c761e985a914552b4e51f819d146a2c740648001153e414c5488ad315252c760ce844309be29ec0ea8a40947f) (ReplayFast.packedGroup 6 0x28445048a1f08563d441cc8bdd017600721c8d15717f2136c26c843f07260e441c58831145228bc2c4878517da10ac5ee841b125227e453cc373180124a619d8ede8f0b0dec26d8c05180216a451b848113f21b241b785b51cda2e8221fd157180a2fe40648a7909b6135c26a81490d1e136452a8a331076291c1c7858922b2118460085a914be165c2da869b0d8a1b3453189e909720cb44898749026204dc3c28173087e0f74494515997da10ac5ee80bb1d9e13cc1ae8342a2ab0dac09d84db22a9455e28a9003877e0d1209dd00302762eea801c3ab0752400a09dd15702762aa28abc3b9076e400e60287b717f104ee1d38053200604ec5fc83b515ba3012012c4db09b20094017834d174145563b783ff0b5230021e2c13b07890e1e2a18386a2a70fd44ca4b11962227ca0f3d0cf03ce39ca8a8c5e30bd22d128a7c3210c161aca8a6c1970ac234a280fc05b203d452e30486369ca339440dd4f7d8c2211724bdc2ed1ef9172e288897a8b8f172c2e386b296f717ec17147318b8216fc35940c382fe1afc061832a882b16ec059822f0e6210520ffc64f05e5021e04381fe96f32dec5bc8172a28f1c043a38326a287181c3028502a2771b2477986050bc618da89cc6091f4f0d543fc816907d12e6e07385ff0d7e0cac3a486fd0f161f7c5cd8fa7086a1892345c68b0655192632686490d4611dc59585e921460d6c74a512d865e18da894c6c30d0d449e1aa8f94a22b3f4401791150081447e0c08685028144561bb8fd0a21b178c59550e39b8237ec12a8d22a1a737c457250c18d8a16d2856c60908b9425629586b2a10b1bfc1e750118a3a0d0a802c18f041d3ff67a082a09f7313bc1a147dd8fba19827ccc513200a16027c9c5c308413e3e27784f70b013dae1fa8fb89e9b00bc01f4f4582ee018c7b54ef98a9616020fec0f30e7239f401c9084828f073c360858f1df207f40a3814d1f1d3be639287230e7a1d1417181431df128d651a87e89e471b047918328881b0ce41c287690dba003c20686de9db70b1415688b49c4304ec8034d8d8c9a42b2613c615212900e62978038969303b47a2470b8caa3e622f3c18b0e1511fe1918f4c81fb11fc2f390e301fa0c0c3549037222e0104016802f0fd61e5c87f84eb0685179e07e847f223d04be09781c3038233c2097cd51037a363207ec37706f6388423f911500760c0c3548ee1014e03f43cb908f0e7244d414d8239025e3b9419d88ad0bce44346c283b90bdf32240e18c26825f3b8410d85a31db60cec09785e7a1a62d2416288dc825f36148a390e081fb029c770847f222a0ddc1bd8e2100760c0c35480a5015644d407e833b025e164c2ca85991b5a434c17e8307163a3ff419387490e8a1bf439d85ef0bce1a0c8888c7d08ba038c41a880d087203e22f7c6a50d3a1aa4343827f0986430422b8f92825f450c6d690bd2076411a07ecee106ee445407e812f0bdd27461dc83ab18b504be2ca85930d4a1a74354908f05fa1ce480885e709d60c1c34390bd1652129c09740fd9dc20ddc88a821b228603f42f7c5ef068904ce09988908bdf13cc2f7830705fa3ff44e840fd8b421674352869d0e7240442f7830701fa1a1a886cd53037a363a4f0cd291afa06fc70048ada21a22b44f0510d858e0b2c46250d79bd635cc0df8d1ea1ab07bc67d503b988e36942d4910c9c4316c423f91150d020dec0538eb9007611fc1818307218644a405280ab228638840b083bf00ba3ff486b827ea0231aa4847829b0472140a76dc6a90f2e423c14d82391305388623f83030d520a7c3cb8dad06ee117487a4dad9a4635fe6bb81bf1bed33ce0e081c319e535e66bf81bf1a5531f66bc8dfd037e3492456c2c511a911fe354847f115a44aa48bc013008122b64569117206e38848088dad0b2a165c1b286a908f601042c4801318f911fe0538dad0b32388486a826f115a36d410b82a30d5211fc89c912d01c6119c76d48ad9b5a0dec710859921aa09bc6da821705461aa4053912b227244b407190f51db504be5a48b1d21a60c9c3a68707115a245c034812e9db731244b28943211a2242710c5b11b5b449c6d6447f860611fa6d6c273227639b489d8e21060640443548041002600b40159139165631f619f8343098613cc81d4c47988e36b463e81e91a890f161e28edaa2771aa41bd912b22523884808826f05460c1c181912d014e450c07e4d899c5236240df8d4481fb1aa489584a721ea312407e45518aa20e72886d10d03da07bc684510da21a07ac6254dbb9aba36ec64a40fd9122258c47b894301fa256288bc015008139b60178e6c9c430c0c88b4d859a8236140df8e20a22f1a148a486a90d0244ec8a4830704c244a42a486a50d520b3c150912d02c205a405391430a2a160c1df84a300ba445c72b514986f61bfe28a83428203040437f83269b6b00b429444b18962291a624cc491b6934066808da4a27344e416c5147858a451616388e89b5b311c6d651398d5244e207ec6c101f9340667d81ed1839311e68081eb188d340661181ed1a0103f606680fca287081410d4da59a52318c0f48da49893312468281ed184d45060f48d6a9b6b36d464581e91aa544fe1dc83ab18e144f61f68a389da33b4477c511fa22a120223fc6a9225a11fa87acb4921e93b46768911ea2772cac16c4b2d8096)))) (q (q (q (ReplayFast.packedGroup 6 0xf041ff8bab0eda39c420245d980fe16a400584ef09b612fc1d3833b07960f041ff876d0ea639c44918405170e2ebc1b38a0f089e2e9a25fc37b067d11d60568418880300bc4fc407f8a2a002c03f840117d101fe03f878f0ea6248c5ce80a7070d10fe00980da8803029c1bd804280ff01cc21b842d08762fd45ec8e2115a901ce26c90248017145428e84f309e2141403f800b0b522c14200843f00e61c644f94073954a04845fa847500e60f3c4f9447589ae1c3438987530f46248c25f8b9d087a10dc2188ad517d23f2c5ec4073838601cc5bf824b04be095456a8b6b0172091414481bf1671100600585a90a2a2a9428e8b0500fe0484278850509ae0ddc5ce89230eba1d643ab87150f421d8c2008413176e17641bd8bf517d210dc25f4401876e0eb45fa85d9176d002e03f85150a3a13c428284db08ea1e4c1ff876d0ea6248c3bb84db07fe1db43a989230802002c1bb8ae88f271e4c1dc84008f272c1455283b7075a2fd45db85d90e1a1d4c491877786ee2e722ecc07304be15a609e8ad488eb0cfc03f81210a2a1474278850509b6135c1d3833b07fe1c643bb8773079e1c543d0856908ea2a945fa84c1097e1774039447589ae002c23a8a9c8ad3135c5828afd08eb197c260407f8a2a147427984db09ae01fc5828a7d0b520ee41ff876d0ee61d4c73887a11246104c5748aed06ee27cc1de8afd141e197c260813b15ea049c21b8a79155901fe28a850509de01fc55285a909b6135c200833f074e0ffc3b687531ce2248c2028a8b151e0d941c58a0088030ddc1bd8a8b15320d3629089230c361d4c52e407f8a2a13c4282800b069a0eb45db807f0a0a002c1a683a7067e1454386875312462e74389879309b20dd45f4861b08ea10b421d8bd9200e2b521a6c5150a0a002c26d834d0e1a1c4c3a98775124610045ce809d070f0ddc7a6434d8a2a141400584db03862dfc197834d0eda10041ff809d0b4e088a1a6c5150a0a13c47388413176e01fe039824b04be095456a876716d501ce010819b03d206fc5aa8b3900b6404a005c4db0b520ee40f783ff0eee1dbc3ba87150f7a1ee474e856909c613942ec853e8007009403f8aa10006002c5f885050a2a1474581807317fa0ee45078bd50cbe135c19f813f0e261e8c25e843706f62f9209fce9d1fd2092c72c8ad08017141428a851d160601cc5fe83870a3a2c0c010851517fa07bc1dc85050e1a1c3c4ef87530ef21efc5d9833f0a2a2ff428284db09ae13641bb8b9906960d3427284e7001615b420c865d1fc62f52039c02117fa07bc1dc84db09b2048409f8bf10f361c3438987530dce01cc004834d17321e761bb833e8f373fa409e8ad0827f048401081ef09b6135c32f8e6109822ecc3d286e91faa2d4c4c682ff12a9000e28e8b031542008428a8bfd03de0ee428284db09ae136419d813f02421c645f8865f09821e6c3d287530dd201cc0018009013a0d347a68b988e33135c2628a00827f2a840108bfd03de0ee409f83bd1766277c1c3ce9d1fd2092c0708ad0827f2a845fe84db09ae2fc41e78a0f17aa04fc482838b120d04fe093900715a101fe28e8b030a2a2ff4282802509b6135c03f83a707960f045f88bb30cbe10143b287611ce21e843b787bb0982100473b8121013a07ac2b58b5280ff14545fe802509ae01fc0908b3f027e2fc432f871909820114029879b176639c41c3471989b6135c32f84c10f3a1dbc38c8400967f0ed409f8bf080ff14545fe84db09ae01fc02280531766150c1d583890ec21dbc59f840096af029c8074b3f813a0202584c0531d312b661e3807d80a601f2209c4db09ae104a554c4d7148d04ee26b813a94f33f2c57c441189ae13642dc8410941f135c26c85b90862283c5c48410941f135c32f843109791cce125825f1f862af209dc65f0979009609d836b004a10fe1d3833e87230e9c19e413b804a0e9c1a28c01004a0e9c09d8ad909e2145460283b9076a0eac5548bf917761ccc5ee833f06f60ddc5f68ba1085e248c5928390804b00945c18c01038610fa026c04d00a639ca21fcee11611101626d84d70a860e02012cc01080a10fc3b68753004a248c5d089f986ee0102491c4db09b2248a21fc40509b60ffc20085a7013a3372209c049070510161b5813b15b21bfc6028405155229e45f6834309de30041b785a9174200bc1b3844f17ba104c73383c488270e44219833f07962fe2202c13b15b20dac37f8c0509b6135c26c8343067e404460084ef16120dbc1b985a903de2e845f6802f06ce113c5ee80b1078a399c1c88419086613a45fc8ee7077a1eec80c8bba878b136c3b98405013a00fa1c8c4d709b202c4209413b980204ec1c88bbb087e1db426d89f9180a16a41e28ec307fd27e609d83911776136c26b84d90a2a3f347618aa900920e0c3b08a810eaa248c5d04785879a020221fc4db09ae39c41c083830a8601246028fcd15510f161c88bbb0276136c26b851d0a2a2c24602854307021d84738876f0f76101459b8a1d013a07ac5548b5716b10e4609d84db07221edc1de8c051daa0cfc56984ef0a0a0dac8aa8b0918021ef42d483ff0eda1d4c21f83c5155110fe0f78ab1037e2d6459f802520350e4609d84d717f2455c6028391067e0d1427984f5180216a41bd8bed087e283c767842b17b910fe5fc84db17da) (ReplayFast.packedGroup 6 0x170c22e808f08c2165c00186930292054c3478f830836165c1ac8b45107a0fec401441b8ba6234416587e4883313d41a2441389ea14042f84411856e1f92202c0cd05963fca1edc4b91ece3bfa1e2c51906790e4679d8002827f167c1af83e880e704fc03940b38006170c2e284f30b6e0e44059413f9f82000a059c4d709b22ecc5b48bd5016610643be8763080a04fc2098bfd16a63e2455040738006135c26c8073078a166c2cb85a3082216dc2e285c30eb60d541ed8a0114be238c1fb846f17562f345b180b308321df43b1813f08262d2c5a18a9888231aa4001838921450f1600183e907130d5479d43818a260e22039c0731ce60fa41c5835506b20cf20b5c7310b8616fc0b5845a8177170c417850280e7000c28c80030176170c2cd859f00e6140a1acc519000502ee35487650eb501ce09d86a500e60584417838b08aa0f92039c6a90ff20d0a012c69d0d363e9a006c4f909f60d7c3b740038ee61b7c00683810006136405d8025078a1364520841b106a1dba012c7730dbe01cc05d802506d6136c26c83771f2a2e645ea84110ef61d541a583510a3e3c6459940bb8f1e00940018381001a1dcc3c986df00e602ec5f2843b15a102ee3c884d901760d143b886dd06aa0d6441c801d09ca3dd23c7c02500e61e3c1c0807317c91e4e3b986df001a000c1ab859f07c61e461c583448f1f10b45ea4117822e00723b9c025000601cc1c0800d09b62f945148345086e10ec2168bf115a22f543b8c4c5200d1dbe5a283e307d20e5c0b48f7d0a051d9635283db1f5e116a3b0c16307ba12923adc45908ae05a435483e88eb33cd4195400d89ae0034500838100e6238c523846f17c900361c08003001a0d12266c3070999003626b84db1466003426c8a5510763bb42c48f7d0ff21aa430683e30e670e34281471987c60f94354870f82d2117a36fc00306851b761f183e50d4a3d9232ac49d093e1a947b6465193be3a722ecc11d1e4d159e26c8a408a6b0f8c739844f06be058c28ec4a509cb194432a850289c7165c73944c18abe2fd225ec08f07d111d635483db08bd0ffe15b8e8b137d0d3626b84d914a904ee1d3834480e70e0401280730b52142400184db097a138c2ec813b069a11d429089230eae1d6c3dc87710a7e0ffc30d83b9098111d676a8b868277138c2d484db076a0ffc3b687730ea61e8423a813b086e2e421a6c50917c20d345ca44e386de0dcc5c844c19d062a6225ec003150111d61b7892280e711d41d3800300e612f41e683bf07022a645d584130ec21d541a18a8106d61d6225ec07317d20e06001896c80e711d41d38003004a0dcc1c08073086e2fd41e583bd154a2edc20987610eaa12f2039c47507020dcc001802500e61e3c3a984bd92462a045ce4381874e0f341e483bf06e6000c0128381086e2a745d784130ec21d544918a8117290e061b98003004a136c039878f0f221d4c73887710f3e248c1ff85a70702104c5408b868703136c26b8a9d151e12f41c0865d0a82160223ac00306890f161aa8a4087131534281436d8ee21d5a1a9c5b10d6504fe26d84d70096151c1c4400d89b6135c26c8a5506aa28ca001c0250a2a000c0068bfd06de2e740178bd6801b0dac28a851d09e613c428284ef09ae0034581835317ca0db45cc83650f2604fc1de838b17e210dc523435386d60cfc28e800d1606145427984f10a0a136c26c83a7027e0f041de8aa117e207bc0108a0f0cbe2f541e2870d0e261c3c3a986e70f461efc09d856d09c610f427283fd15a201bc7e5800906a62e621e2cfe91d3a2b441258fc2827f0e9c5d984050ed21d9473887151cce1e843dd83c517aa04fc5f883cf0cbe04ec73b843d03d62b445a98ecf1e022d0209fc3cb15421e6c09f43c589ae13642dc8719082210645f88435015a02cc5688b69027a09a406f400d86d614141b78373078a11d43c983a7001a2e1c7638baa801b16e419c84d709b2150c20287650dba399c20c800d0a6a1b7a23ac5a90a3a13c428284ef09820cfc1d384750ede10142b38e710cbe1eec3998a1d07962a2c4798a988edf2eac4798b868acf150c2028e5f0acd1cce5ca87a506cd11d61d385a9174e2e342a1840506ca39c41f387bb143a2cdc2b38a9503d6197c1e58b43169d0f161b9836f06d61dbc23a833f09de147426084f3077a0f12260cae915f223cc57a43c5874e16a4399836507160f142dd83670f4a13045e6905516c51cce5458b95171a07bc32f8733161d0f162d4802f06ce1e942608bcd1d9e0f1456587b304be1f6a260c65f005e16a426b844f152a07bc27183c50f861e8438a84c10ea23a740909033158d1e965e8844f17c111d62d4836f06d613d427784d709b216e438c8793074e0ef45ca802f06ca0f141c78e6708ea00723c9c36b067d1dbe1b583c1067d1c661da8a0e8bb3136c1d5840507fe002e3b787608007009400185d90016186c23085150f2601fc38c8a048f27136c26c8a2f14b2165c3bbc6c90b691c6601280030bb2002c30d84610a2a136c1bb807f1472165c73f85b502d23ec203fc6c90c1218d2005c003004a01fc2d4800b0676280a005c003004a01fc2d48a1f004a000c005807f076a0eac5848b57175d1766005807f0b52176405387190eee0ed48078be08eef136c1ff89f30eda0ddc3a9875992462e4238cc4db074e)) (q (ReplayFast.packedGroup 6 0x136c26b8a3309b228bc1ac8073068620c403b84110e16140c308835b016642fc22e839302b200941e740b3882211dc2f883070bed01de3858411078201dc6c68589068617c423b892880e7136c006816b14110096208868120c900360018519017601cc1958025016604ec34e800d068205bc8978503072e39cc047834d9cd2125a0b7c073027605bc0014341817601cc1958025016604ec34e869900063dc41c58f2d0cea39cc0b7808f069a0d045348a0707fa21c21a6c9fd14960ff44324341817601cc195802506be0d341a0435f921224541fe8844869b000c2e98691029e052434783da8683233c47383fd10850cae05980730d32000c2e98691029e052434784d906563dc479686751222296c1f08a4086570d6426c8839016604ec039869d0006285c0b78a5707f60fdc43489ff011e3c6a0b7c6c90d8a17c205dc0b300e61a7434c80030c5a05bc1c583e30176113c23e416f80e605ac001862d14421184349814902a61a3c20d416b86be000a09fce8b20aa39f2059c4d7027e05ac05982c713d102ce26b8073027e05ac0598a010c2e04ec00186c70d9a298c2f88a5f069a144c29b8bfc8167135c26c8a5505461a7434d83550166238c82a83fe82d704fc30b813b00e6000c2e9869309ae052434784d914aa05ac500802508c2189428c87e70be21d3c19586c713d105ae09f807309ae0d040b78a630d8e1b144f4816b14bd05be1a0813f02de1f9c3a784d702920d3480489e8869b01cc26b86cd14be15844b04341827e05bc3f187cb00e6000c2e986950d22135c347834121de297a1a0c6c50fba298a0b7c0030ba61a4c347862506e6188a0b5c0030ba61a4c0a4868f0b521d9209fc073069a04ec34e800309ae20ec530862d0d9244e452f8a0106b20fdc1fe8a1b10d6023c09f87331ce504ee09d80030b8613cc039869d0d36135c26c8a55150202ca09dc07300061a6434e85c301760e2c72e40bb87c61d8473940b38e1e0fa2039c00300e602ec0b785c10b8604ec1f3871906aa2aa43b08e730b2e27f4525853b016504ee03984d7148e0e64001816f0b86140409d80bb00e605ac2c4847484fb032c4cc416b8b8a1354398816b0642057453889b905063ac4539416f817601cc13e816f106a0d645a28535072e0e2c281861108aa04fa0b7c0030a3202ec13e807309aa20d45a2800d0ede139428183971ce605bc23786b284fb01cc554413b80e6135c52380bb000604ec1c486dc827702ec039800309aa0e2c09d816302de0f7c1ee873108aa1a8c2508451106a1d6a09dc38b072e02ec001813f02761a942e083e906aa09f427a834084fb0fe4001413b89aa000c05d813b027e0e5c13e83f98a32140a13ec073106904ee2e184a102c2059423a87308177159c039c0bb0c2e01cc00184d709b2295413e813b07f2244420e84118b82170c75043f989b2296c26a84b914ee0fe42cb8731082617c21fcc4d914b6135c52a8a5707f2285c7fa84c087f30e2c32a85c3083904ee0018519000609f403984d914b6135c52a85d30d22053c0a4868f0276285c262891107c30f6c470427d80e6135c26c8a550c9a000c341827d0716285c1afc519027509f685085c30ca902ee03984d911c201cc52c84d709b2295400180bb122209f44cd80cf07c2296c72a8f4f14de0d7a1f0c65d09b201cc0018a5904fa266c06780bb1222135c52a83590bf217042e183e11e5a3a842cb857f142e295c2af856887c313542e085c30e623a8409e8a6e84fb136405d89111072135c52a85d30d22052434785ed0bd617941808a5b168a279c1f087f70e9e0b1413e43e19072198c25a8a1707163cb41f184e506ae0d0a05dc4d90ba61a440a781490d1e02ec4cd85eb07c102ee26c80bb13ce0c7406681210ba61a440a781490d1e092c070835f07c30f6c52d435f89b220e426b8a5509aa19348a8914f0d6626f431482a9157102ee066812109b220e426b8a550d2213540a781490d1e02ec52d864d22a217ac4cd80e1057629bc55c86290d6502ee2e983da80e701cc0b4816f011e02ec1f0800309ae135441d886b14c218242088a0107f20ff450d8a5f0b2e1cc435985b50a26152c281835f077e0f8a208c60908ee1fe21f0c0bb09ae0f8423888e287c3135c05d83e114020d5400185d30d26135c0a481530d1e238c28f8411137d147e2e98f9f20aa3a2c15187e487c3135c05d8073011e21ac00183fd14be165c1f084138a2616d21f0c16f09aa000c26b808f10d60ff452f85970e620fe450d86171eae17c205dc07307c2104c22a851f08a211bc1f18491072e1844304816f09aa000c398867f0a3202ea33fc67f0dbe1d6a3b2c32b162a188a3adc0030a321dba36fc83f08e2203233fc00317c20edc54c85191c99147e1f080730826115423786090c2a1a8c0b784d500061cc404781630eb61284230867f0006174c349814902a61a3c2da8f830a3e1b7c1fd89b50822234236fc8550822210a28fc9c10822239a24bc9f310be0fec501446f8d46114c3b04455811e05bc0b484d50d6611bc1af835508aa0d64272446f88be125c1f14455905e20b41fc8802883b14642f8441387c20e2c1f1835507210f86039816900061aa41f0845d082611dc79d44138d5201cc0b483e108be107400180970126058c22a8f090826007222ac6a900e605a41f0845f0006) (ReplayFast.packedGroup 6 0xe9427a84c9094e0f3c2c080fd0eb6058438783430d5206340c7837b06ee1174169853b22220aac6d6475b803639922c5c19303223bc2264c81b0e7e08443a7883d102e20ec4138647099221044ed8f388993206c3288831011a006427f83a502de162c0c680fd0992207c15c81971e4634ec1f883d3105a0ddc699474f90561c84409883d02f2206c046816f1df61d34383883b1e6e210407e881f1d5620d239fc0a70e7d1c8641d872110251cfe2ae801909fe206c32883a5079e1ccc27a8343103602340b786a904221404055837721461cfc264855d103605bc357869d0d520c8c0c6818f03221c6409a911102e604bc62480e3102a201484688188e7f006427f881b0ca20e94046816f032606340c78191099e03f4184868303fe1b6c38791110f2e0b6c6c28c5f1bbe348c33c83588e6713d44b64721895a20d238cc50109ea284c31a470f8326063c0c8816102c63ff2385c0150079194604c85a302dd01ce03987cc8c031ae4328411d823a18022cec59d041d19a6245863b0c160b4a333c6690d12199a372c1cf0b1e3b342d646df84760bca171c10b0c8e0b8c0f9871f0e81111e18a86bf0bfe2cf422346dd8402086a316c8ab0ac222ba313c6270c5a1aca36dc6a90d3a18d234ac6070a61149635d8f33065102de29280b68c4b12b425c8a628c03064c0c8865905e5176e68d8d1d07a6347a245c6c90c6903a630180e888930f4c69e42bd8d86444a061c5db057a030a0a5c40b0892052c245412b80d204aa158c601056218920a1c14316f51a4e0be90ec81d3102c0744663810a1bc2321c6430d76198a348c1670d651a3e0f78c5e8cff182c14d46799b8209546fd467588f6405422f466f8ac6383a32ac28f037119462b08fb48c47356c68a82511a49165e2cb83e28b973e2c746456fa0ba1fc4060856e81df0b443058321053a0a6c0b680ef226a1aca03fc47700fd15fe25c890a8adb2474165887e8ad319e433786b28acf17b431d452b8a5618241b3455f8b2e39b22a4c5490a961aca2acc6c30c7910462088ca689c7125c0628e7c89b3136427182af0552262a29dc6a90d3a18f21cdc093073514d62f185e90a05147e6a8861d1aa9139647a8e42872f1b2c1cb44e391560a9446444db9c5a29246e644d9930222dc15d89ac81bf04f406f445b8c160a8220fc3ef13c50d6e1ad80ed083d08c62dd8230883f116c20f850289af349c30d8d2a87370e6c73944c1811e138a24bc61511e111d602d855903c511be2e3842688ab440474541e783be024c0f3445189e213f42fc444f946a1cc220ec4df1e8d106e1738248882f27c4476441391ce23441f688d68823104421e84391aa910466ad843b1a9d10160428f6a87ff183c14f82a104720b6a1fccefb020e3e321f0c71d0e490f7e5578a3f16150a1e0f887210b5905360d3814c83f313bc27c85f8836b06d40d984f71ff1053632281cf03f205340a882e30e7e0a1a1edc1df00aa43620fcc1cf0c8a07e439387250e6e1cf47bd828687330b34613439785a2182c31e43598a1e0d621c8c2bf059626821c5d0551f3d03fe07f817d1eb50e263548db5053d0e0e46289a70552261a1b9d09d02e50d7e27f84f50b0d053e0a78fde80d700840cd86e500d50d66010834183de1942195c32b227e382c1d98c788657388c64583ad1c2508de107821a82df0644802416b8e7200e46134159864203ac84c860b0539054e11b8298829f0c947ed414982fa05fc421413b8a8a15b201fc03f1dc22bfa069c189008e1b4205bc1870db500fe01f87e902b206fc011814f165d00fe01f87e9037e28d201fc0b716a207ac0f48bf7153e13740698bb1178605bc59780a7005a00fc1e68bfb0d3e1aac27080a706ee0dec5cb87e917c618d41e9861b1f3a283205bcbfb20c62ec40b580b7153e07bc0248bf70a9e097c011813b0292061419587d302de2cbc3f4902f02a50cae8318bb1066e1cb4368832b0f4e2cbc0138a1886570b74172823116cd02de195816f016e2cba195c4f702de2cbc1008f1882df06fc3f4416b959e000446f8a9e827702c4057813a82b31fa40df8a3515062fec0a4814f03aa097c2e5861b02a7398c5f1414f80021dfc54f41498b7616e409dcb6720b22f4a08dc0b1086a16e420b40bb8a2a3faa059c60908ad01ce3ca8788804b0c8c2d086b2801b09ec07040038722136426d800d145e01cc23b8609004a243400185d30d22053c0a4868f145202cc886813a8167136c0068a290722136451780730c1202cc1ad8025121a0d6441880030ba61a4426a814f02921a3c28188d7019a02ec5378ad107b628ec75487a90a9228dc2d48ad48177235c514890d0ba603842f583db147501ce26d800d072200944868359000601cc46b84db145228e426c8a2f0ba61a4c0a481530d1e033405d847105460acc56589b71f023a2a08bc11b022d04ee51d83db11ad02ce1ac8343001a136c012890d06b2000c03984db09b228bc5148739136e24342e986930292054c34788d701660acc51c80bb819a11c47f940b389b6136451788d706d6243441884d71466182485680ed1452033406d8abd068a2b441d38923217e1d5c02283930ec60e0c56040778d9618f2039c4d909b628bc2e986930292054c347846108ee28a451c840511ad00961ac800d09b6135c5198025098a0d12012c003001a))) (q (q (ReplayFast.packedGroup 6 0x2a9c53f8a9703d61214528477b844e065c57144a995de121457b43df89be137481f90591f260f7a1d8c4a9076213743bd8a1a895312a41d8877d13ba1e2418389928f1323440be84df142e0744508477d8762137450d83050ef7288c2558a108ee3083c0d2819c8e9f2f7c12f8af68e7f12c456d8aaf04aa2ada258ca3f16de094c58543b18e7e417c25883b107523f3454944b189622e941db8fcd15211cfe82f84b189620ed41d78ba489632ee41d48bc889531374258890f121612a448944b189ba3f942588a108e6737c43be414b8fea1d0c3f9878b02950d4e2d983528e4315cc2bc85028e170fd452546eb8602086a346c5ed0bca140a33fc2170f2d0cb62388a3881db0cb407684588ca30fd44cf463f983a319412a8c4c8bfb097c65d45e78c9a1f422d7c0e71545162e23590b28a4f073c8908f3e885313140898428806f2564448846512b900ce01b803288b712cc7a243d9821a05021bfc08502fe0194798837f01421a341ec86ea8853060475b44198b1a16ba1afc09700390cb622b87390c1a09120ebc6a90d3a18da0e8c0cf05761194073909f064d03a6293909480e701cc07441a983d201aa0c6c01b01b9047600a881681b314ec3bb407f982e33d40f68ce8802b05bc1af81cf00fe005417e8826802b0d7c06c81e9002a06340b781f5065e086410d81d7061e04740c78721099e323c0df8c3c831b05bc0fa832f1fc1036600a832f0e6601fc1af873f04e609c4151816f039e074406c870b1056208c19381a70e921c5c0e240d9849605bc0c9818d031e35446788d13194e35540d480af0a1216ec40085e6802b01fc0b7835f039e1ccc00a803d014e1dc406c82f5104d036606c845b10560ab441140d982de06340c78d230cfe33aa03fc01500fe036401e80a70ee101fe0b781f5065e01fc10c40d982de0d7c0e780d908b60cb440482bf10390cb615982a7100d036600a818d007a029c39984ff1a460cb406c8b270c76194421440d982de06340c78ceb034e348c00d81d701b219446508809103a032c408435f802a06340c8803d014e0d7c03f8771083233ea03fc16f03ea0cbc2c5821b00fe0b6a1afc73302de064c0c6818f03220d7c6748d0919f2341420c81a719f609c41398c9d149234321afc733002a00f42fe80a702de06441af81a7037e18fc6d9435f831e064461881ef1ad61a141e4835e8bfb029c0b781f5031e06442fe874f0ee20cbc138821b03ae1dec6188caf024e204a3bdc16f0322069c0df8db3196e312c385812710211d3e0b7818d031e06446748d050cff069c31fc70b104517f60c6818f032236dc6b381bf1a0d162e0b781f5065e086c280819309ea063c5b882db06120c4c30587ef054205b431f44fb81fa1322080c17d0201116e0b781f50326063c27d81910cfe0a6486581610d460bcc41482cb101510660c6818f03221062214c16f031a063c41181a719d60e4415a880e883333a40e08d08865b06340c88d0083af01fc0c9818f0852125c23e801b0a02063c0c98429092e109403f8419222213d419685f100f2205c0b7818d0322085c097845b1aaa35446788d051a2635246918509035207440e782db0496075a22dc16f031e06443b882db05f6209c0e78d65037e36ca214c41900f201fc40b816f031a063c10b82d90f2e208c3b887fc829b30b40df8c4080ff029c10b814d102e10a40c0801b00fe050413880dc80ff129c39f832d0d9201fc2c586410d4a16d42ae882b1e72210203fc32d102e00540208429030205bc00d818f06160b3c139807f01ea208c0d380a502ba2cd40b9414d802a01040b081110226116c10b837b102e0cb44138501085213fc32d8fb704e60a8c24585fd029910a600a8041030205bc2808193003606340c782170cfe029c05287710ee603d43bd877d02e604d40898f9b026210a43c4874f0ffa20823c4c16f031a06440e788351a0632742198d068efb057458081c115c91dee0c6818f15ce2cd40e087e88ee7182423b8b208e9f1d3c4124771831e06443b881c3037a30fc0f48d688ee3063c0c8869103d2358c3b7c1bf1b451a4661981bf18c105360b78841029a208a0b2c1650d21116e0c9818f08b503be36580ee889f057422743eb87d62c4211fc501047d1b7e08a86de8837030420d47658c9a42da0a9c0eb02a502ee1df80ba8b371814886439b8b360e6a001c00317891d8e0018af0812b07d40b78094847f183c11f44b1896e12c23b0c43b1c6d1cd60bc8eaa8d130abc39a432d82de0cb434481cf102d1a2617f8826865b0c140b781f504320bfc1838305222a207c0b78827105620c415c8f430e4a1c8c39e8745065a0c9c3448f168eb7023c739474f8326063c15182ad0cfe20820a1c6450d763ed40a18f388e7f276c415432d93b60cb2395c72b0f311c660bc8f388e1f04bc6d6470b8326063c24b8651059e4442328c193031e125c33f911083ff07fc184416f82de206c10a870a89931b147ab416f883205bc38542ab9a22347c1278ca282df13d427f82ab0992160441e881b04220474187881b011a05bc34e86a90326063427a818f032201e40c084c5022605043ad827112da1c6414d87972076205a264c2ab0986206c046816f01fa0474108830900f20604089875a8557206c108882b103602340b786a504221cfc3a7858b00f2060400c84ff0ca2) (ReplayFast.packedGroup 6 0x98c341824b14f609641278ae30b8a14642fc426384c62c2c12e8aae84c7096412d8ada845f0a8c355869f04c618dc76282a30d56098c34f822f0c72137c87a4263801a412c01f422f97de096c57d419d83d604ea0a3c44300f22c947e24145855226aa061c305044501e6221835080bf137426f873f1d461d3c564400d80f21fa451a81bf00f2030c13b805f001a410426f8af710662ed457d41398e1628a2061c079146a1fa402f817102da1a7c26f815f02ce1aac31e90f503822de202fcfc100f1003603c80c30866017c0068a7a82172d745af83d316b5030e03c904100be030c0068ac8818701e48208fc108f101e606184a70d4e1a7c34389f700f1030e02f810b0186293a085c4dd0c4a042c255891882171374050c625122501e602f83b109ba028403c8109021618942bd8a5e821713744894109895612b448c857b122901e6050810909ba138408584ad14660fc4500807907a60514218842b17460dd45f7407987620f3403c410b8142042402f84df09ba04e41f8891112262424205814507a62ef45d4903f021505160a28437021640fc5e78375171d05165ef8ea7174504e6270890c821304245df903f1796042e21e8a7a821310c45e540a180be028448784dd09c228a4523848702120f4c11741098fd215740618a4f076215ec525895909ba291c24381091332122424284e1145208bc1fa886504c604e44f28179021504e62d5819d034a1384514858d09be290426a814702721ec40a2878d0899098e18a831b13ca08444ba422f89c228a41d880c3149e15ec525858d0aba3c944f282f9045e0c5c4e7422f828e1384514858d0aba1a7c26a86ab1e961af48968a4c828f137c520869f0d5617fc3018a4d215226e209cc4e11452163426f8a4102da135435584dd07ae16ac74489b905420a7c28b8ea30e9e098a085c4e11452163426f8a4109aa0c5477d8ed10e9a0f5c0ab80e711b904262708a290b1a1abc0b8830305fa27944e78179028e3c941fc910f12ea0f4c0e687708143017c0618a4f076215ec2ae86af02e2137c26a84dd09c229d4050895906060bf44878a29148e290452589e5139e04242c68efb02f21b0432383f9221e1d343a28147039a1d0c3d78975091e11143b840c380be243c26e85d48143017c5de89991e1e2bbc12f825515861d9c5ae40799522049c000405f845e01e4061899900be01e40508bbd0506097c12e8aef0b7a2dca050c4a702ce057c09c81a1028101e602f8283094e059c0af81390282410403c843303422ea203cc4a702ce057c09c81410a36017c11783b100f20f1c340900d15de17143c4899880f3146c050805f050608bc1d884a702ce057c09c814100f213745238a4f05fe273c323810b05c2068457740a1894e059c0af81390282146c02f822f0f2219742288abb15de2ee40f58999168e3e8c3c4405f80be0f541be8283045e129c353869f09ba2664523848501420f7c3a78bdf1e1e41dc37143df89be13742108f7f07bd0f5614184330186410428d8af681870a0c2d7892c8143017c1be90410a3612a202fc22f0f22137437a805f0956065c4ce405f85061bd411783b1094e059c0af8139028201e402f87910142030c0cb89a281870c140cb898881430ec4061877b0d5e05fc1ea8085080a1bc405086bf0dde1d2c193825913461df44cf43d589ba13841ea40c389ba13843bd817f01860f565198a3b132a0bfc12c8253139a172c19340c388720ec435784df09ba10141ea8a5514c6267452f80c30af61ddc53043d587aa0f4c21c843307621abc26f84d5090e065c4d1899b0ca2111c3bec57b0eee26823bdc197109d0b864328999149e096412982ff060a273c4f282e102fe3e2c19346f5845e1e440cb89988de702142c685610de50a0e09c8a7a845f04e4117826b208209cc28d87e914f628d40df816d0d560a745718af715ce10cc14189b8845f1bd41bd822e8deb410c117442389be137405680b108462f7a2d7c13914f610f42198a1517bd08be117869f0d5618d2137c5b70b7216ec75f8b60845f16bc130826f0602092c09c812109be43d45f78acd15f62d9421e8023015e035437a872d05b20a0411745af82721a7c26f86ab0c7243d45f78acd087a1fa45ff8a4c82732a1409c426d802e037209cc26d09ba291c09c8791207e1df40648795090a0ec400083bf152109b681f813901921e4426e87990b5e0bfc5428001152e10ac2188a9b15561a04598877d151209b44ce45afa07e04e406485af0f1e1e522d7c799027203243c884dd095626742ee85af05ee274c13687930f360b447b489bf1cb61dea136c0c9150a000453f8aab049a09b454345af89ba1e64255813913d21aec26e84ab133a40fc06485af08561e522d7c4df09ba295406485af11c51e6e0008a888f3340fc064816d09be1aac26e8307060209c4134829d0f3212ac52a89e911c626fc35d817d08ca039c52947998f1e27bc47589c3055e2dda3c8c79112b22fcc25583b1094e1abc0af816709c2050402f80791092255c4b383051286101426489628f23032409c903f0f221e560008a968b5f05f42d7479389be137472785f508fa2fba3c8c4df09ba25744b0840b12b11e3e26f84dd14b6298c2058a4e8f170fd4514477d8efa1e2c8318b81160e07b4570478b8dc607bc254478996ba04e41298ac28efb)) (q (ReplayFast.packedGroup 6 0x184428142b791520adc4bf46f18de2279237ac46510d11bc6463846513cd1b8e28a90228dab14d40eb46578cae140a272c97d09c91ace05f84248d5f19f408546ab98be186c63046a78876187471e460f8c26183c281469f90de210a333c6c303ea05bc31480250a6919561298dc683b707d40b782e503b61a3413f465181ee107407a46478c5218bc0854639802e03d2132c265026e04c42a4463385d6015c56f462785d603da301c6710cf6042a2efc62b0c66042a2eac0fd218903563eb80d48b9b450c31b45cba14e31721b9c3b106e6161a2e3c6a3057916be29686548b57145c2c0458d9b3a366c1d48da08ad31a8c34c86368aab126c651400988061db43a98e7100121eaa1b6c36d0805152607a80f68a2f450c0b644ed85ae140a273c36f1a6d138e590863b0a26450a270c10d01ed137e26f8c2d0a0e30aa26fc50b0a1e325226ec8a11fa50dc61b8836f1b0913560c08111028113360b18169018d12c674a86868953096412e8d54894302f407a449b84b209746a3441793e2429420b40b183de02c2069cfd301a61b82247ce9d16322c7a244c26f0489121e4c7899507e2267a237c46f090e31b40f48da6890f07ac0f78c44890b15541d24165893605921c9c1170726017223fc6cb0c7111e623c8259049a32f223cccbf04a636fa237cc1f1a6e07b467e444d9a0e30a40f68d58888f046408a801c888b163c88c442b8302098a02fc4b900bd108e2eb84b90ccd00d604a820e806300d401880f6881b02ac07b440b85de03da204cc271da510161f6895687f3015c07b43df8c1642a21edc3a1073e155425043d78a26403422885bf0b820d4c2c041fd8c1211dc31e408b8c2a03cc0fe84e3003a022c08c80f68067262417c89848003000401943d580023d72074c00101d10d4e0008352878f000431343b1800215221c2c00108dd0dce000856886c700041b9434f80023d8219cc00107b50096000802482b300040ac43178002426a18ac001178d0b8600085c685af000439842a98002394213bc001229d09be00085cc84cb00047c8426380023e6a05fc001017d08be0008f5e83ab000423f41a180023a7a0bcc0010f5105ce0008ebc82e300043f0416d80023aa20afc0011cf102d600080b48217000435940f7800205ca02fc6b7217101260bc91470e6900fe010801f1941002627484e7070a00241a7400d8b523a5a000c00d007e1edc000400f9f3a2882000d073001a00fc08583cb077a00040af8ee115f5001e52b83f1145d0006003800f085a41cc000869f0d561fa431a861b0fb1003e00380f7001a00fc08583bd06c60004357869f09be13845d18c07177a110c1e987e90b6a16a4518400781ee003401f810b077a0f2c1b1800100be2e8c6038aab177a2f7c19a83d3009240fc82c8fc7000e2b6c5b784230ed2007c0c587e9001e009c0ea405fa0e6000434f86ab00be40fc3f48a7b0c6a186c21d87d880bf03dc006803f02160ef41e5805f17b62ea454b835920f503de006803f02160ef4839800117962f245d28bc10a1a150c0b680f7177d05b60008bcb06c62e2c221842d0fd211840008bcb0d3e137c355861b0c6a291207bc36317160cd402f903f20b22854562826f16be2f040c587e901ee13b4817410b8d3e000435584bf0c6a017c3f4810b02da2f2c30d89a1001a00fc26e84cd099505b6085869f00021aac25f86350fd213840b685a9180e186c89e8a2082db042c34f80010d5612fc31a86af0b6a137c873410b897e1fa407b86af0d3e16d41b1800109ba13848388bef17262f3c5f58bc1066a16e42d48a0b175a418c0d0839d169a2a6c2a081ed0215059e7f38be68217103c3dd8ee681633a740108fe6800f13845144001801a00fc82084e11f820d8c7fb85190daa1edc1a18ed5074e0dac3f48a35162603dc0c381670002007c058800717262fac5d68bc1004e150c28385a900920f4c2068a2a816342045d48bbf17b609d41e990750ead001e006803f20823f041b18ff70f6e146476a87e91626059c000842f000e2e2c2ef8b9e800f003401f90411f820d8c7fb87b70a323b543f483431626059c000842f01620ce400f8a35030e0dac02f84df09c201e4013844304c61d740078a27132e042c37c804904ca001c5b9416789be138454d8aa715222a4c54b8a431519057e02f8beb175a2a6c1ac8bc0827b13e42fb405f80be16f40af405f8496003401f8ef702ce04f402f816d02e22c2c55787e906f62bcc21a836f001a00fc270905313ea0f4c5774171827a1cfc0af824b0fd206fc5ba8b3482db059c0b8904d02d905c60b3904d15d505b609e8abf04be2e8a0b3c24b001a00fc77b8a7b0d3e04f435586350962057c125816705ae2cd20b3c69f027a1aac31a87e9037e2c2c57d861b027a059c3a78b0b086a1f6457d413d82da003401f868302be3ac4820813d04961abc34f86d50a3217e41e487e90b8a16d45af8b6d16c22d942d4842f149505b6006803f209629ea0b3c409208240fc02f40df8172037a0afc2770d561a7c31b822f09be05c40b6815f02ce43d423e8b7884ef08bc3f48a35209e06fc573413d827a09dc1178257170a094c8278ae6850710bc1314277827a0324112824b02da1aac2de873f146a06941508b7084c70dc40a3413d94f6003401f813d206508be117824b1cb508be117800d007e) (ReplayFast.packedGroup 6 0x16dc1898121000a137c0c485210a7e1ee43ba823308060f4c3fc8c208467308c0df8c3883131fbc63d400583de1f3428385210a7e1ed43dc872d0dce01b4002801f0466327a004c7e7066a085401885b51b6a029405585930d523f4410b85a7013a139c77080090fca0b6c138824b04e6098440785070a421134368818903d6151460b8c2f183630242dd840f0f5a1f4c3aa902f06a23124220847c8da3200c60c444d9dc2311c19a8db50d6207bc0f687af077233a46868cf9193a061c01380af0b76007c36883bd089a049c3ed843d1cd51b4686f839d008a1f8436881210dc201b2407c7ab0feb07ac0f78c4a8fcb3b843f24009814a02ac35886a9013a11d486d800900ae0b6c3d780f705b20a2c13982710fe91f9e10a80310b6a164c07e8db5014a02ac2ca82170b4e1f9c405837b0cd214d600a853490171aa431e80150a6a18d402082d312da00ac279903c900f07ac0f7880690131aa40c890db0a6a0044020837b0c6918f631b8fc10c79201e6258803837e30c23fcc1bf186d1f9e07e8e5b0a1236d435482db001211d43f2c7a70f2e309c3f5837b0be743d4624450986d61f9c0f581ef20721f92018c0a70061141628285091ac209cc2f98f728fef385c6c983ad06d91f366a187f71a79002e1d6800a8f2302e42f7c26901b9078e0f787f91a3500c67708215042e1b242f7803103c611d46dd880106f61f3416d8c4905022c5c13882610f221f2c0f48c99182a292462b47cb9b3236f45248cb88f2332ac6b08a491a2d150e0df914083c700c42f78215042e1a8436484e70b4e150c0c282d903c60dec3e88e06830b0294055809d05b60b640f1837b0e720dec1408ee10c4e2c5c1388261051a061487a8e1306560db46c744db8f96136c1d68c95037e30b226dce17037e34fa0c2ce290f7a136c66940318bde02940558ee1042a085c35086c9030a00c42378dd90f2e1e44313837b01e643d470340318bde3b8410a82170d361b2427385a700621e9c3cb908f100e0dec39c8802900f1b2434d82170fb900c605280ab1dc21a8404e862702c21e441bd803101e6200e40190f51aa5200e87a8df90386390a018c797006237b43d887f28bdf029405586c90d42085c10a85a70bde150c23a8803100b3b8416d862704e20984139802b05b2010414080f306f620146358c0b189e31bc5248c68900b07bc87a8d308a871b247708542900702742d38215042e1a8436484e7015602942f787af1dc20b6c138826104e61fd4313854390020dec2a187cc90031b2434d8217002a1f343eed0890fb91ff6223830e8feb3b8401582d900820a0414680f306f61fd43fe83ab0656314463b8c73149230323fed0f518e20db461d47f598f6303c6298c7f14921ef23d7cee103de07b43d78627188e1fdc67f47af9dc200ac16c804101e60dec3fa45ef9dc21a6c2738185001211bc2f78d1b03de31622f7c0ab0f2e17bc3c8837b0e7243d463445ef81563b840f7879106f61f4469841859dc211d43d38797030a0dec2a1c7d11891061634d90890fd5002619a8ee1013a17bc3d787b10ff2316c63084df183a150c1e98521030a00223fcc1ef0f7e34723fbc3b90f7d17be3cb85ef0fd63ee478c45ef8f2e3b8404e837b0e721fd487a85ee8feb07bc3fa83b90f7e43d469c47f5a1ea1ef23c8c6a10f211fce6f68de306da35f23f8c4ef09f217c23f7cc3f06da31ca273c7ef0fe23b846ae84e71a891fc677087e78fce311c237836f0f551fbe0ca87e7188e11bc1b78dbb03d607bc3f247e98fce311c6dd836f08dd1f9e1b581e3a06e078c27883428fcb311c237836f1895002e1e9840300162cb23f1ccf11a62012c69c45479cae0b621b6c27507a60db2025c54700951f86189830f04c21e52025c04b07a6400413a47dda06e1f6672b874a8faf34bc0f78c668fa31ce487a426f8642140c307826f21951f3610b867f05b21e9a3e5cc41075a360a3dfc3d31f8e002c20147bd9a82388c0f78c788f77451446347b193a244923d7cd1f18ba07bc6f647ab985607b468447a983be18e419c4791808240dc0d082eb03bd1096212832105da0bac3c844258642078419c855708491e9e6d287a703da43523d3cc1d03d6310a347cdf90d1e348a0d7c1af003915562b885771d2a1d722a5c6710a96161a24dc5550936096c66a436182f6211213cc27906c1112e02b844a8f4b238c78e88be8f430c4c3d0830e86bb015c0f2435b86ba0d6c5a4465785ae17da329c2f30ca6195a11ac235061d014e029855a8f371a8c3cd46278c4e0ce2044cf870c663f6404480f68f47450c31a47a184c20bca3cfc5872046153402e41bb9dea18dc30581ba8a5714ac1f442ed8aae0bb23cdc55b0c1d1e6605e84888f2b196483547938b76306a27fc07b07a913d627f84f50b0118e600886388f2303dc212c29102150bb617681e085c30b84212478f871e39ca3c6cc890c3a32323c4c06311fd1df6214865a87bf1b2c1ef477b89de432a018c03103651abe33986ae8ee34284210476d8ae21b143b4c5770ce21d76307810a8eaf0c2c11e8f628e9f0b3c346863684af34ac687825719411d2e14f82a104c20b6a39fc6db0a761a3416946559a52195466347358d8609da398c59903ea05bc19186c92286042a385c17303711be614680f681db3a14076414593120514463441d883a))))) (q (q (q (ReplayFast.packedGroup 6 0x42242a387dd1f560ffc39080b6826b04d418c414d86d2022c81b80a70156085c10a86c9008214fc2da814d21b606842a187e10a52133c1e74543822604d429483ce8a7f022c37f44c19286224426089348a5316d43fd8e6e86d3022c19f43198a8603da0c2c2fb1242255c2c8818484670014099408b81160a8c002811d042e085405580a7014a00ec16c840106f60c8439c8133063202dc4a18425061e0da411985950df214c2119c11904650da61518f1906d21d2a212c10d01ee0da6071853e863316c42d9851506d2109411881d1877e402a0d6c943112225744958959034f05f40e8418592ce250c490895d126a24ec35d81a70631022e36482a3000a047410b82150156029401d837b035a16d405b814d0b2616540c285290e7e0c4c185808b04c600dc2a1c0e30a8506b608e85b71f9e06b433445b78a2a1b2413987a30ae60d122a4c88b129a039c2a4455f80b200722a4c88b020224f22a1c9430a7f0404448400b86f23f42002c00b1d72001229ac16100ba395a292c5770ae216cc8a185cd0cd60d4a291c54f207114261908e57003a03dc06082a08a0b182c1d8874e89cf0acc4d8440f899e2c7420789e5118e028448180cd1985103e267855d081e02842928cc31232033452744df8982137a207d0511e7223aa00ac31306160444759900c8017002c3648015000a103c2bc857309ce445c8a1863c89cf002c2078015000a15cc1bd811d09c5005620780050af225b400a44df916a078c4de448b93ca03964dc848b01ca2372260c0e5020106b613983d6802b0014005840f0af215cc2bd801504e606b41eb40158d9200543d144b380b208ce119801c8917040446e444d816a036a084c1a10a910286226810901411136527844d148d119e50d8a11095a242a226c4b30212243a1b8c77d061d022616b85f0801700142d9821500163efc78c84ef02e6152c1df8088866f0e4419b82b90582232a044c21500163c6427780051f7e16cc0b9854b031e00b40d980a5014e02ac2d8821701120da2005c005081e0efc002840f0af215cc05280a7015616cc2d88217042a0224005811d0c1e1f62005c401023a0014207857912da19fc10b82d9000a103c10a85b10b6602ac05380a501123e1c2d3809d089a0dc41b590f500150dc600282170b6216cc20782150156029c052808905b2113433f848b08ce37541b88df6891719fc10b82d9000a08542d885b30156029c052840f01123e1c2d3809d089a119c005cddf1baa367c0058de6889b162485f8f7d0c1a1c82044c0050af215cc2bd8011002e00641188fd908960bb4044810b0c1e194431c86110e41103e56e80048017002c62f44039b62442464343698642074c00e8e57046603da1a8c1bd1b290cde4d082cb058e229211ec691183908ce0868115061d08c602e810d02320c3a0f1c0e70201074e19085b30b6215c43b441898b3236d20c3c31f01ed061631a82730a75053635086b10b690016053800481eb099c72d40b78d36409a018c1a70d1100167708031000a0ddc2af406d89ee0da2018c5b5000a00c41bb8800806300141bb8005042a11d4260836509ee40e2002c0a7000900261d58c72800b00c42da82151b6a001477080091c1236040df8d368013085401885b50b2600140048ee11b6a16547e882170b4e01b46238dbb016e0534354863d1dc202ac358809d01ea061407e82730c6a0dec81b80411cde068408987e0830b1aa431e80a501561a945b8818506161d5c7b1828b2079061635480a50156202c1bd85350c6902de0028ee100da36ec10a80310b6a36d40a68215006216d46da80051dc201b46dd83350d4a085c0c28cf51a16061c013804703120b6c12580fd04e609c413085051ac232ac68b85bb003e02bc36b80b70e5e074c11841899dc207043d341858a8636ea07ac0f5075a34fc0f48da881eb06140f48d6b06da36a2036c215006216d42c9800500123b846da85950d52085c2d3809d032211d486d80451b12062429080f50c2e202481b837b0e7e18d43a78519068a0c4c1d38121030a01b4620836d18e9061667a836d1a7d01b628580210a7e3cbc03640f5842a00c42da8005001203d410a80310b6a11d435880050012085c2d3818481eb08542c98db51dc23624867847503221654354821703c603d43d841e39b6a165435485a7013a1fcc456879721961fac11e833b1dc906263fb8c9480133b843f44005842a00c42da8db50b2a164c35485a7000a3b84284846f032211d486d81890c2e40dc1bd848b0a32140c2db80091a6a33b46968507030e148c19b8a648313029401885b50d6202ac0028ee108de08543eb85930a12165435482170b4e20140c480f518b1062623a809d0772078c07ad0ab21961e5a004c1ef18d606fc61a40058fce085401885b51b6a029405585930d621a9435482170b4e002430b8ee10c7a1424002880f0a0e148429f87b50ea603d40c4830b1ec6201c189870905ce305c13181a106a20a2c84341898a420cd413982610da207ac2078793185d03d6354863d0d621a940f781ed19d20d44220818906163d8c189870905ce098c0d0828b01e9062631e827320de18d2002cee10c2e08546da80a5015616542c986b10d52085c2d3809d032211d486d90cf008a005c02b903705ba03dc1bd848b0e7e1a3428c8281051603741a28503074e) (q (ReplayFast.packedGroup 6 0xefc29485350ed11e7e002821b03ea05bc36d85d1041e16bc59581850f4116ae34a85150b5508ce6598cd1037e328a0b6c23302d91e6e10c8eeb04451df63be8a108f33001410d479385160b9c07b477d942e1194468477b83b2395a3b9c6af03091da607b81f502de0a3c0c2475da03e0f9a3acd0e10202104a147c60305220a3c07b8633041d1d5603481f283c7237452081e313c91d3e2d4836c89ab135459445098c16142226ad0e708260fb426a8a388e6b1aa43cd472f856e2682396c2cb056624da1cfc01d017b02f41cf47219cfa0de47cf47198566271a385c08b1e3119ae33b81708a27331469382531b890ec628983b10cd616022eac5d5149508ce0d8869482cb05941194187924a0b1444140c1818202f40c382428a7b268429e853913211c2615388b885730afc15c88888df31b0c31b4485890a39bc13b46e7a1e2239a26ec54509b91b8e4cf9153109d1b5e33685d08da309dc38546bf88ca266a358d02d05a51a862ab85530c8d1a4615f88dc8bcf179c23a46898a7228e22e6c6c30b9919fe190875c8ccb0b2c15989ba8ca3182c273464188260b1487046119db61bc22f3cf951ce908d611a827e8bab239c2328a568ba7218450483f5143d174635186990c6916de35486a50ba22d1229fc94512d2224c29f895e855b0ab44d482b311b9012608e803d0092140a0e9c6c303a5166e27985808b270fd44e643e9968a0fa22c8c515077e0cf22c5c175019a12e433245439d5a022a29fc6bf0a7d103e307840e87ff05a41ff8522801b141c006437f87de0dfa20cc3ed083114fe164858a829712ac0a5446382fa118a294c0050ba90676287819c85631afc1584523823a1c821d1c491077a13c41d180170a0b13cc213408b834a022a27dc00504310aee15d90fe88c7118c5cd44e7a11e3e82270c3ef1f3a235c26ac46b145d12d625a891889930dcc48744bb9a7e34dc0258d0a896f34143f18d408937126c7d9441b883609fa215c42b118e0afc4c4442b85720b14454441d8f760b1416589ec881f423c79443c594363e144e542bb907e43a44064145828a0a9615d88a9054a22d215dc2af057625fa1dbc8eb055e270a1cfc0c101ed0ab616282ad11650e1627388cc86e712dc25d8a4e84df3de44e9426391d6231c45f86450d761d62119c0bf0709085e8578895218e251a10ac41d021507fe13f82fd0491074e8a187a30cd6042a0d6c059073d068e189842b06150606189830b1ee60a2c13141738302029401d84e081af035c00e40a18d7e1aec4b54049805a1a52018c0470161005624c84932109002e0ff8312800b001410b801506e2002c02482151cb61ccc01880a1034613243548db502e61faa0d1c0a5014e02ac0058005042e0c4c185826301e603ac119813501ba13520b9c37b02e502860028217002a0dc405040318016396c0538005042e00541b88049023a08540d186c50062074c2da83891b6a03cc11e90d7046615241dc89e080630dc47de8031047a435c1dc83b718fa1a144f041a38092002c05280a70156001410b801506e2047410a83130616044413181a301e608cc2a481ad081e0dec62f8df90772379a0d6c5150f3e395a0d1c3130616044472d873306e23ef4018823d21ae0edc1dc8c7d13c216c42d987990a2a0dcc35186e305e500560d680490016068c39986c90c7a02dc78a86c9023a085c10a85230a4a15e42b980150b99068e364851b0346075c75741ad8092002c3b981ac814342f4260400b878a0284005804909f6047410b821521121f74200826f016d13ee1e280a10016103e08e82171e2a02dc3ee43c581420c84005824b0092001408e8217042a027405580a7014a00ec1e2840f074e13ec0c280f701e6395c119804506e20dec6918df718be12fe010816684df16c42d985730af209bc3078530881f085402480a1078a029c190800b042e00141bd816b04660dc46f38c5f1b5a15241db83b91b6a3c642968df51bf21abc7fd43c59d72067c13380b70ef50dc61b88947058a22521b8c2c7059622220c2c10d0ff90286050800b042e1e5c0028461098105ce85e8dac8143002c02482151f7a001410b8797217a13ac0cf8dac8063247c49e8953126200c4445400b800a047402486c906d216d40b9855d042e169c005832104ee182c1d885050c8215a42e08ffb04f60dc417d8e8712ce250c47b80a10e31002e08e80490d920da42da8173001606141e28fc922950f16024811d0d920da42da8173001611ec0c2c6c9023a0da42da863b09c615cc1e24173a276181c15e400b800a085c005814d9db6250a005c049029a002c3b986c9000a04741b485b5042e08542d381730ae615e48a185cd0ba609ec0c2830f063e3a1c1a98641081d0da62c985950d1a075a0b9c049097e0536364811d0c7614ec59085670bca16d430387210689022e0ae8172809305341b4808b0d8a0a8c002811d042e41a42948b7103a624ac25f85e7009106b60028217035914a6045814d09f612fa024c94311ee25840248958829b085c04586c5023a053416d82d901fa074c2da414d823a05345b880fd0d8a44ac2cd85b50c0e3bca1b4c08b042e0c1c16d836901160c1c5b8811d03a618c436285b5167612fa1b4c08b060e04745b8814d8c162cac2cd866d0bd23b9439a408b8116047410b903706d2053416d82d904c2) (ReplayFast.packedGroup 6 0x19a018c067082200c4218843319c900c66d78c81006238ca033cc871a9e36c40188e3e80c3045c0d6401b814a029c002801b05b60b4c08e821b00c2182c25d406183460c2c3bd85348037029420080dd0156029c002809d0546092c130827100360b6407286eb05f60c1c0fa806102de05cc72b8045020a12440b980e30076029c05583d9014a0f941bd84a7000a0cac03384c5026a03e45338a571496239c23189ea81f303e44f689e513ce27a44e489ef0bfe052c30040f98d8203e2082c0a501560b6403090f481cb006c16c826101ba00ec05580a5014e001420080e5043602b407e8105021e0dec3de832b129d043e01d80a7079e0dec35785af1b09041623087d081cb006c16c8261014a00ec0558005043602b41bd80fd00360b6413080a508020f9406e803b014e0014151873901ca1b7487a8105094e0f3c76e90e108260a840718100820b029c06e8005014a10041f2801b05b21ce487a832b007603f4072865d043607d40b78271049602ac04e82a3020a03dc1488e570d5e01146438d4f016238fa082c73921ea0cac36e821b03ea05bc1b5844b00ae150400e8167017e08b40f140e5800a086c0fa816f05b202ac05280a7054614d410780f70b5e1dcc1e784d518920cac2a440ad83ea05bc3cf830f030a07642a380f680c300ec002861501e61c8424b86cf01ee44d40b2401b84e2029420083e501ba00ec05580a7000a0a8c00d86eb05f60c1c0fa816f021a0f64253806108ee182474d805d039a1b7431a86b501ca362475284c5015a0ca44f589ef0ac2250a072c4a701ca438475284db1396050c51140e5894e131407240f9865204043a388eb11ce22fc3e2860081cb02b4194894313d227ac4e489ef1e3a17ec30040ad8e8a1d1c39d87c5015a039407c89d51e3a297a07cc5610c0209ba072c9d91e3a298a056c9611e3a24ea030c01b04e200ec05380ab000a1bac0fa816f07b205cc18382fb059e0984052840101ba0a8c31c90cd017e01840e686dd040a25ec2ef9017099602ac0528173219a02fc01d80a701c600141b583a7015a36142ea86f104664122056c3d9094e001404e80ad02ce03944f289ab13d2279c03989c881cb0f64253842501ca04040d588eb117e07bc0a140ad806e175437886c120921d243a287470dfa1cec3e28129015a05f447588e30ac23de2056c0ad11d6158413140ad81f2119421d8a5b0c862952030c1f502de0f64030837b0ba24412033d0e108261df40804061830207d40b783e506d60e9c1bd833b0db61e8c10786b5034a018462380370981018603380370baa1bc4030846f06521d2438b8737039216a43e58da91f5241fa033cc490981018601b85d50de211bc19487490e2e07140f581e9190a305463a8443085e41e200dc0050802006c0c8821b00c211dc30490bf03b22cac18740618036001410d82050dba073458e82cf04e2029420083e501ba00ec05580a7013a0a8c03080ad01ee042431c80bf12f612942ef8067065617543788037064e1d1c38e810e80cf019c50884670efa10446c581bf1c79019e58e84d305fa019a056c1cd03222c74151810505d6112c08b81850c9644a42538067015a27ac4a189e90cde278a056c3270e9a1d1c38387430e3a02b4087812b1229043e2b184190eaa2432056c96112ae123449d406793ba0c9c1e2874480c3086c10286dd039a064458e824b06d60e9c1e7837b0676129c2e8869500c2042405f84a5099e197417e85170a8208dc58e806702ce066411689e480cf2c742ea86f1006e1b0419387490e9a1d143a387170e0e1cec38e81cb0252043c879806680c31b740e68191163a0414175844b00ae045c0c2854109fa0074210865d015a018411bcd850de20c9c119c2330e8a1cec094842f08763872094c9cf1e3a291a030c0610252059c116c1ab1e0e391c67184351c6506ae6a48ca7086a35520ccc3270e8a137c39d87a482532c742ea86f1006e1b0419387490e9a1d1c38b87070e3a072c033810f9222119443c4067821e04a40f7842f087638ea030cb1d121e122c2ea86f1006e1b04193810f00ce1d243a380610e2e1cdc38e81cb033229044dc8837139e3ea4142822d0355072e0e585a903e1006e05280a7046e058402e801b023a162200dc23702c20b3c05280dd007602ac0538109003602fc2d5863306f6174489487a08c670014269867d01fa19cc10d86d1041d16ae1e7837b06761b6c2e8855b094a1e8c36184ce846f02ac05280f7007608dc0c785af030a12ee1bd8b2a846f0dec00280a50db608da0e2c1c5039616a425d449188fa43d4195849082cf322c644816718e101ae058806a82cf31a43a78c3a80d7008403581670a22392a248ce231a8202c463c428f89220ef41ce418189ee3b042ce40dd807602ac053800508020a3c10d81f502de037436e854f040a06042d582da8303001410d81f502de18ca06ec28f000a086c0fa816f02e600ec002821b03ea05bc08680ab014a029c3b482d301d60a3410786a50302037488f476983ea05bc01d80ab014e0014319c271060e0f641e48584851f02ac05280050802086c0fa816f0ed21b742a782050b5618cc07b81f502de0b642a3828f03b20c3a3b4c37b0ed11e7e0fa816f061e061417980f70d4a0a341074769800a086c0fa816f007602ac05280a70f3e0b6416d8add0a2a))) (q (q (ReplayFast.packedGroup 6 0x154c1064231802208c21adc4f306b513063628554897710f435344b387ea1bca252c2a309c90f161e2890e827304e4432449992c614cc424449186ea0f8a1fcc16102d20fe2246c3a5097201aa245c1a302150a76147829c88431d7404c4207a0aa10842138497040e02fa106c20d216909c6138899887431a6c1d0446fa1f243ec235c61f0c4238aa137c26f1bbd119e6ff8df50c3637f2231cc11191a10d464040dd81ba35342178cac88b70d5c2cf83e288b3173c062845887fb0ff44c7445986be10965a28e72803f109400f8023184510966518021181d107e66f8e41086a38ba20cc137026206821fec99f07fa213a18fc31f0481104e08b851c882300741af878e8817219443884ab10d50226367808881f303e42e9440987ea278a1f6c84311ae0fd447340f981f2218c1f6886c87ff0ffc085435f81260d7a1ffc08b0b490fe602e858885e303dc1788166836f150c0db43b78d360eda089c113093d0f1648c84ab12250eee2648a10876f1a8c3548214874b245442283f512190e8635186a90d5a0852060c0c104890e767ca8e5301310b361668014870b266435f88a886d3243c03188648657005c836819e8653187c3108c96864f15fc51143199fda196482a43178aca178202ac05507f10c3633683c685a704ac29242b98d9204742f185e91dca16d2150c11d06d21dda14cc2f502950a4614d82990c1e05a42a68534851f05a429a428d8942102a145c1771085052e0a5872e850b346c67d8d1f19d6012c68e40e581ca277213cd13113f909ce7118c790776387a138c9a108e222a2137cde10c363792131c3b31bb909861db8384846f448c6304199833236fa119c33305da042a0f6cd03184a07b46a541dd83ba083a116c72d112a0ad444240998b46026410742218cca237210dc20102520bd458d40ad815a2ca20dac20103690866307829a811b04a4111808d041d082e7ca821c83cb10247f640a38256028a06dc33306620bb458690cf0416042c14b8626815302f412440a384f2036c05180a90169078e535846b14b5072e2b086b908b507263558c64838b16a46fc41ad806240320d1c20521b506666f782551a3d061e5a2875a82e739f4729845708b214b4845412b863a04aa0b8c391112a0b04441416d857e0a9c4424167817a091a0b2c2b9030d052e1c882c10e11050e5a283e2802b16f400a41359f2a088200ac01502570c8c094c799043101263058048803726341f340158036010c0558917206e445c1a1801d09e2068400a82d92112010c002821b014a445c3ee844b1e81005600d8043015640dc88b8917003a06841a1851909e24224002821b014a005436d844b041d005600d8043015640dc88b8917003a0684015834309e60cfc20080a70c5604a422f8015084d04a600d847a821f12642134049930605b2018c4fd0b35006e00d84010092001410c8031162d012600d8b170092086a04acd5319c6094c6e840498036100428c862f0c5207d40b780490d42081436e853109d9012600d86310a32088c0fa816f014a01242ce820f0d4a16844c1873f2192199c346830a8093006c314862f0802146411181f502de00ec0d29135089e0124169816d0bf10126139801a806318a428c803d006217942e286b0806300f40168ec9012a04744c18647041e155c024401b80360b6c018837b0cd104263bf803481f30fec87e40e5883e2172056c4e10d3d006e01880e5016e02b416c801b1162047401e8e57005a1d2a072c01b080202b401882190b623b2445880e50a2a00f404a802d041e153c0f282fd0b0d03962d985b105b222c408e85790ae613ec307867f12f63b5c107853107fd0376216843b194902ce0598e39085e339a059c42d0876336a056c0310d9202b400d8add0f3502b600d811d04461b241bd833b205215cc3d1406b94d221c41fa8a3a80c3296c23288ea8063088c00dc401000a0294055803b01ba006c01882db05a60474059806b04363e5403080f7051a0a2c107859d015a1a942a8830b0612131c89440ad8f2a019c1ce86a5097901ae1bd8005014a02ac01d801b00620b6c169811d0166182c0358b2b015902ce02d86dd0a1101ae3c9806a815b029c05280ab069e00ec18683bd07b101ae2e8806785e61b7c2af4031803600ec05580a501660b6401880f30e42047407b80bf0abd00c6059801b01ba00ec05580a5014e001420082a3043607d47ca816f21ea00c473a806101ee038c18c8759188d00c6059847d074e037400d80b3000a086c87a81f502de0b64138824b007602ac05280a7013a02b417e80fd131a083c62485af051a14fc35780f700ce045c03583170a7200c44ad40ad800a086c0fa816f05b209c413080ab014a029c15180ad05f60f644c68c49026901ae6d98d5119123384023812700d502ce138801b007602ac05280a7000a1004167821b03ea3e540b780e508ee182405990ad217e058402d8181020a03e414783d8820b182407e86c30c92042a07cc5d10f410396002821b03ea05bc7ca82cf04e200ec05580a5014e041407c82fb02e60f64262898d0c720392082c1f502de39d4030818101ee18e41d040f986f6001410d82cf007602ac05280f905fa03f4361898d041e1b5c0b840f983ea05bc7ca82cf09660c3c07b81090c7202fc1de8fad20c203960c083a480cf321c70f8e3f0772) (ReplayFast.packedGroup 6 0xa8c0d281bd184e350c684847503ce01b41ff88a680cf0c7400288ed113e268443e88c3032e041c0e78067034a07046a18d0908ea079c46d83ff02ce01b2033c1cf032e0a8c22287270e4a1c5c38e873d038e07c416f85a9044a136a001c069006a084401d8005000623b444f889511de017c46182990156029418e811d000a23b4108889f014e2254477805f1186111c07b80e30b1e0c6c35c856105ea396c4d08e57032e1d8c17b887d02be019c04381c10b5a0a1c6158ca90f9e07dc092812302ad021e04381cd03e20f840fd40879e0a01741c988db06fa2394043872b1e15019e44a88ef000a23b42b088d50b0a419a02fc6b90299000e03488eb0d6e0b0403480350422001400182f505ee05c444b88ab0c5a21d42c785390b5a1f243e2842311b9000e35b811d00d200d4108831d054602ac052803b000a05541808067045a23dc4438881112603ac322858f0a720074001808d111e17fc7dd87ed00be2372046c03504220c7415180ab02d60de40464067856a0474053803504220c7415180ab014a00ec0028067113a21ec46088b7039e3cfc29380eb0e82236438f820509c2234a033c6b7006a08442b0853900ce226443b858f0b5a1f243e284231179019e00180350422019c44d4155858200140b888971156228c29c800300cf158435e858f0c8a019c30c86e480d30b2c1c88035060629ac002803b014a02ac05382a3006a0c7410881db03da0c0c08e82b3040e259435c811d02ea0a8c2b0858b044201a416e831d01d608e2034c5610d7204847bb81551e4201a44b9423985ba0814516852712ed081e16e896912f229b44e28f3f039e03ac3a0871f0e5213847a18a25040a28f20f6c39103da00d2102c1e7040903ae00b815301d62c8c273869b036d081600e8411071e0a3c1c441db806a076c1c882f5060224020f6c2f513ad076e01a839103b60c0447b41db87220c0c108830103b505562c7856102a9076e002891b11f215b4246814d839e19142b086e5038607040f883e10889041611c87d5040d03f63ea905481230c1c19b408da1620baa01ac0350839019e32286bd1f761f1c3f685ad0c3a198201ac2a30156029401d8005023a04ac09480350d8601240fe8145057a03f43028543020a023405e828d049100d6094814d040a019c770803508021a5201ac03b014a02ac08e806702520534102803502560a8c048801d059e02d405e827f12f6076c18783c71d361844097409180760294055811d00ce04a40a68205006a0a8c048868d023100d6094811d028a142401a830a829b019c08e812902560a8c05380a5000a02342ce85a103ae146c34683d700fe0592033c11d025204ac01d82a3014e02ac05280050dba019c0a68eef028a06e4729839d04c213e42968f8f055a311c24481850892070c07b842b003a162405f81ed0a8e02d41774547814e09ec2a3837b1891151e00285d5085e1ffa215c639072611dc8514067800a1b7409481b100ce10ac08e803b015602941518159003a0c2c34685ed014e0d141ca823088570a8c08cc37b0c75019e08e803b015602941518159003a04a40d880050dba029c89a811903aa017403386530ad217b42154543823a0a8c36180490da2171c0a243b784d64172195c50313060242024c60b0df215642f185e906f20122082c12b0156029401d800501fa17ac082808d00aa007405a827f05fa0caa02ac63900a9076675a853b0da103961db8456801f003c16380e4806b005c0ec80348a830a3c39a829e8a7f14541df85828a6b374c7708d19002a070c6e4453389da09fa292c60b0df11036052840c8a4718242b4914b0df21b2c7b944d78c0602ea22acc270072115209fc461027e43d216dc2db09ad11b623690ea89af0cdc87a847d09d512c627b84f11eaa12c224ec983043d04ee7ea876b027511e6364847882f731f4679817a892f07a46d1448b89ae188430f8d5e81ab001402140af8b7602bc06a44798c6e16d430286070a451126002864087e325ec24542af800a11cc00286e7055e44741f889b2818f058c06343f793260fdc4cf407180e221ca196c32d14510ffe2248d34842b19ec33885750429059e24b80f302ce03da1d0c0ed09410e2e1828128862318ec2ac85f886133b4c13f42ef817a09fa03fc7a7091207040e1807e8037006c1ce42eb87163a2a173c67b0ce2180c10483fe827b13bc09e416780ae0bbc815816685570e8422f41e188f20aaa0d7c49d0ce20c42036c1df03c20044036411586120bac08a811905ce06bc7fe451d8d461a641d8417b82f631f227dc62121a113b6197812887e30fc44db44899b7612243d544e58a2a4082270c5650ea912263fa8dba880b253c202896282f7355c0de8d9082930524244817b10b9031e0b480c706bd0a2e0ba828a89130524463415182a2027a076c73901d90d561aa81428813217420489ea80e724fc497894100e624e218fc31f0911137e0958214802b0cbc00a40258c26009226dc4791946093c68844d580d6175c09c44cd87de26521fcc3f92159132e305829c8993164c4ea44c7852603da262c1c11a85123635e86b91239083e10784cd00690fa6246813886af0d5c1f444c19332268c255899c86430c8426044b38d7212ca235c46b21ed0ade16082b6859f0b3c328400d877200320eec0971eb1024604881dc841b)) (q (ReplayFast.packedGroup 6 0x1372006c047066a009c0068d27004202c4069822909b900362d48055001901b66eb8d6f00d306fc68d4045813a01140ae8d7b19d6358c6bb85a903221efc6b8805b003a02d405f8cb11aea094c217848e808b02740348b7d1b46349c6fb8191008a092c1a78512808b2df40588e9d008a1c3400e8753017e01e46f94069837e2b946918cfb00d2064402d801d016a02fc65082831a41019e77090d680b30e9c1dc8d731bd606fc5698d1e80af3b8411e40558f821dd4203403f8a8a3a4c55840358802000c05380ab014a00ec002803f00b201541d384e50069015601f800b000600ec1b5805500ae03d486b4057814a02ac053809d01ea015a02cc1931d22016c1cf405783261ccc11e80bd003a011402d89e100ae01a46934057804207bc03786e10dd21d4c3e180571af6375c13a8de080af06fc50e8d7080ab0dec01f8193007602940558003025602f400e805700b6153c75c800b000a145484190210eca415407280550c1e156409f8dac807f002c00180a700760dac01f8eb900b20dec11e85151d72435c05580a50e66019c801828480cf064c05e801d008a145404e802100ba35ec6b78d631aee14840f4806f097e1b84125875301da3b4c6ba844306960f4c8018d7080bb14540df8da31bae012c8018de080b30e9c56e803e80930e9c56e403f8016000c053803f0092278486b83b90479012601f83a715a500fe07a800b0006435c01d80a50156029c005803f0496064c09580bd003a012407b805906f60e8202cc003014e002c3d38c2700b20dec0028951000600dc0e28df680b3002c61380a7014a064c01d80ab000604ac05e801d007e092c024805d0f4e0dec1de834f07b200dc0388cc08093064c86e8059212613cc2a0403f813a029c001800b0f4e064c01d80a50156434c05e801d008a01242f7803e8093380463184bf1a5100fe01f8c610162349a01fc23d007e12fc0378cfb0dd21f0c00640358f6237b41318c5c801700d4053803b01563efc0c78003014a00140248e5b069e019c036800b04220ccc78c808b09de13e42968357010e0bb4039828f05e20a72039c2ed0f4e04cc03988f71daa11f46fa8c5f024e3302039c18f060a0bdc1ec8495036d002e05280ab1f7e0d3c053803b226a063c00281290dba06c4039816105260a5c00583d90d5e0c2c16d865280e703dc086811480db000c0da80491cb6029c0028fbf007606cc1ce81b9010e1e9c05580a509f203040338035027a04cc1bd90e31255019e05280ab1f7e012401d80671d1606d40dc84ef09f201b405f818f014e029401d801d084e0e4c1a2406d86f605ca033cfbf031e02ac052803b017a007403381b909f20302033c0ab01e603f43904049806a3efc0c780ab014a00ec024812900ce0bf4183844d00da01cc04480bd003a023407981050e4102360dc84f90151022613f8e8b0cda19aa039c2671d163bba036c0350436092c00180a7013a0dec77090f518be37dc6918d9f09d6011c0f48345074e12fa033c03b006a012489a8fbf000a019c28c808880cf3b8405580a51f7e00ec01a8049031e061407b81290436092c05391350006019c0dc81d51cae03cc13f8045089a048404e90f508fa317c6fb8d231b3e142c0d44067815602947df803b006a01240c7818501ee038c10d8003014e00147c787a7128642f40508f2b112101267df818f01560294108833306060bd41808fbd1e3206dc22684ef0fe2045c0cf84c70a6500d601a8fbd0c1604a4365863c806b3b8410080ab014e08440368067007644d47df818f00060294002804909de14b40d88357010e1e9c01a8185125603dc039863b08ee0d8c250827e80e702ac0528fbf014e084401d818f226a01242968035030a03dc07180670006080400284ef00da0d5c04387a7125614bc0d8826b04f60dec75a834505e610ac1878e9b07b210a44488959006e129c0808072806b0af42ac80350df1021e29684f705ce3e3a024c2010156029c108806d00ce00ec89a8fbf031e000c05280050372182c0ac8049003a08c404384d70f4e24ac1bd8566810f140c1ca834480db00ec05591351f7e063c05284f909fa13cc78c81b90a2e0844100818503aa194c18585e5023101a66948c1d1a3634742d487be80cf01a410080ab0496019c01d91351f7e029404386d100da1b0c27c87570371021e00280a50156029c001824b00ce01a41008e5b1f7e1a8c34c85690cda0ec40fe834f06161e9c17481e10caa144c4ae889112b216a40d3894480db063c36886c3030a3dcc0ea80c080d3092c0948067807644d47df81a504221b2c78c81bb03b2113c277830d0bf100d618681f8800700d403382a7057e000c1bd83971169019e1518003006a1b2c0fe803b014e0844055806d05ea01a41bd86cb063a0a8c31d81d9072e146c3d4806680d302940558035063a000c0368301060601a408e82a30d9607f401d8211000a3ae47c780311e321acc1bd863b0ace0e042099051099e05ea036c8a900d300d400182b300da01a44bf406d806a000c108800506060bd402f806986f60e5a02fc9c3126a27044b8805f1349019e097807f006d000e0538035063a02ac052806900060c0c1828e5b02e2052c0af82f904220c7400280670582225c45588a30b1e1af429c81cf00da111439387230e2e1f1c0e385ad03de312c06d8c3e80db) (ReplayFast.packedGroup 6 0x9dc081898d00023cec0018499012b05143d34001826204dc304809507ba00040824095897a04d2047c2ff0bd61b0c3368277020605540bc8683060a025405f808f18f209cc6f3817d02e6249478f8e5b1a81023e04a85eb02ce02dc182808f0006088a047c3fd090e023c29540bf812a17ac0b38609070902560aa81790cda040c36185eb02ce02dc17f82771fae18241828095006e17540a280bf1ea6078205fcf53046e16a432a409585fe3f5c1828f53017e373c04a85a909b2440a0aac30502aa029c111417d854a379a0bcc66d0bc617a407d8175871605be0fa816f130505ce152838282d73b9410f41678cee19b406d415f87d615ec1f9415d9bfe349412a8dc282b315dc1a24157823a16d4091807282ab3f3415c40fd8b8203f20a8c6810359053646e827d121d0506104821e80d305040348cd900b502be28880ae828f095c0a3805b04a614d20a3c2550bf90506034841f00b610c466b413d827a435a09fc37b1e2904be097823c827b04f40de81c31b0d04f62628cee827704ec0de81c31b2504be09781bd038630fa09dcd5d038233d2097cc2b0382305a095c12b0831039609580e4825b04ac1f8412582560852091c12b0ed9022e095808a823704ac17041178256147208ac12b0c05043609581d2821704ac27f410582560992081c12b0c8d040609583d6800304ac00040ff82560f52074c12b01d103f6095835281f704ac1e340f782560d8a079c12b067103c6095831481d704ac16b40e782560aa2071c12b0341037e095817881b704ac08540d3841236d2064c3c51f4a189452340c184b6016a05fc49b1fae0782005cf9508ea002a03ec3c100f902f60bb81030e061c1437e86ef02a203ea010c0210a1e04ea05ac48b0a3e348a058c61d00b502361de808c815300b401e9088814b0d7c1f2406980d21d8421e84331c6900f6001803c8113433c04440a18796403a02bc3a700ae2b4c615405780120e9c63d83b5191e015c641808d87460d1202bc3a700ae397464b405780ae304c0118c7b076a323c2878195001215741d3825f011a10d4241901f09121d4438987110dee1ecc74084d12265015e1d3833f00ae0dec6444057814a31ac1d38e5d18f60ed4647833f068a00241d1879118aa320c277836b192e02842168057028e105461f82811d8102961d3879c801b1014002800c80af11042218c8318063aea004c05700110286125825501be315202bc057074e2d5a02bc05707560ebc71340579c1a015c004408d84be14342dc843502361e0c3bc87150fa60c5c3a84057814e0eac1da8e15074e403a004c0570772002202bc05718f5021e27e808680330064195408b8a32195a044c31d0465021e280835a80f3064c22c406f80de249a02fc05f0646153c00190370156245c0c8844b045d017e2a78003207100fe24b8d26800f000c00286e7068600540039107059611b2003c0150006001c01f9089184d00fe0018f3b002a18ec23080070c1218f436586b500be0d0c277836508be3f7427984f1202202ac052840d007e02fc84b80c904920d7420d852280bf000c00380f10081001e003800300be001437382c508e5017e0038003000a1b9c02f82bf090d017e00180050dce001c02f82cb220d017e1818211000a1b9c17a80790566017a03cc47b072d001e00280030dce001c03c8473010e05f42348f130dfa1d24349800500061b9c003807908e6021c0be84691e261bf43a486fb0f0e039c51b868b0691021e001800500f211cc373817d000e022478986fd0e921a4c5014007800e27fa03cc0a7000a000c108903100f23b8481b808908f6021a044c6e704f211a400340879bee317c6918dd506de252434781e91f0e367a03cc21109d901ce28a81d080e30c9c1dd406f9096018c47d406d827201ac255840b14660fd452f40698ec2107a033c0a715b1017613f812d1fd9016e6738ee100b632b201acb2d0ebe00d202dc1c3002a332202cc24d0a69015e1d98e0c80ab058c0ad8140809731740938cbe808f16241554045808a1c64477404585960ad445d403f800a1b9c23982af01fd00ee4cf8005109d009e0768ed2801b253c42483ef12ad002e1f1820d07c9000e00a8003001a3ae4013800b080201a46eb4035804207a47e9400b804e002c00184011add009e0058003001a3ae40138d73014e05741a380350156029401d811d008e00fc8728d7107a600342a7811d0006002c6bd815d000a0dec28a8d77210601143449046808f35b46b98ceb1af630cc1a38005013a358c02381e90a2a012414890e51ae20eb41e984bf1266089c38d4027868e003475c800b000602ac052803b000a02741b580270322153c095803f21ca0dec28a90210b020e9c02290d7009606fc68e85db0d120db2025cde11bee0f4c19688d6808b14ec0e9403f8a9e064402d8475131a179c00e8f95078602fc3c04027868e003475c800b000600141b58027007e435c0258045037e3474024c54d0a7d01160068eb900060dac02e8d26807f012400640278006003475c876f19f500360058003001a3b844f0400d88020dec01a800b0006029c05580a500760dac0068ee1047a1e9c0e681ef1a3e346c68783b9008900360068dc51ada06fc7708d0e801b015c02c80671dc2062c04e806d066a0114023800d1af633ac2d485070a4212fc010803f0456)))) (q (q (q (ReplayFast.packedGroup 6 0x576366815c804f009c03440c7818e10920b1c50506850406340810082af09fc17a8fec812718ec23780931341041e22884e30359034601a847f0295033e008803c819b092c0b840cb81a2033406788fc810713f41c6835481033e5c37183a507da032c16180c080e31b640cd401b803625d403889588037006c48781571496058c5278081020e191404141638606055a040c2f5139d01c600d8369121e055c43288dd02e6292c1818a4f03961584523807109663c0c5144071810201c426985851921055e00d80e111ba243c4cc80cb065e05f200dc01b108e0c044268a4b0d22065c17b8305065e219c0ab81ad00623c3c1ef8857109a214c12182271a1d055e197817e80370c14180899912b2065c34881570036058a0bfc9fb2299006e525878b07f6284436582f7043a006c78183e70b46182c1c680db0ad203ac32d408390ca020c4ac401b803604e20bec691018105e6256806310d505d645482b312fd05ce145836082c7396c68f415d834616d20adc4ad133903fe0b1815b01fd055e1688b70828f3ffc18441439fde00f2095d0bd0069048e72581231ac202a46cb85bd03823812091ce4b002a070c70240e78a1e44da043c0871251024e0cc8157203902460a3812304b604aa00ec11d0a2a012422d83e707ca0f8c07b814301261aa434e90c5074e2ad408e81dd003a2d241f2815b02c6002c1b5823f01ce18dc87a847d006a087c04883031cb612dc00c872e80e30574038402d9d9222c4016801c82df25f4252803480b3016433c416b814e26ba043c60d010d059e0d7849e827704ec4f041258afa0492085c0a7021505667c78ec081e30c7c14a80f08257094412e8c9e811f075c23c4075825610fa033c08f00ce070c03a4137818204dc0e181c1193504de65481bd1969048e02d8535049e051a07ec5bf01f903ce19787a681c70cbc04ac63f00b20564617406786a2357a032c0e3007900ee6eb861b1bb500ce2d3803b132601942ae85b10b6600cc4c4817f00ce268c78886bb0e8e12bc38e899d03e6073404a812312de073c0b3898507c61e542ec80f31da5048e2d3803b13260194019898900ce268c35d809500e60f9a04ac995099a198a033c0331312264c2d3803b103e15dc09480670c9e193474a899d06fe265400d81b10841019e4c985b10b6600cc2bb857102523c3c2d3803b131205fc032881f012a1cc426f897f0e5e268416a899b20121a143a487371f5206940bd812f027e04f41d480670d0209ba019c21302d600cc17c8f3c806716c410984ed12de0c944c9881f0a2a04dc0b5803302461a1416981cf0e5e16320b5c21309da3c3c2d3803b132601940028ffb02de261417b878502d505be28a854b026e084c4b785a70076264c032855d039e0b8c4ce87b7212105ae78c812e82cf1974039416584ba096c655415d86e612d41dd415984a2306a048c091060603820abc0590331055627784f90c0e0c420a2c5c30ee1001e25e800682830ddc1b3409d813a057209bc54d0b0e05642c140b984260bdc22a40a587c6029405c85b6821b04342c04135874a03341f6404184d6171400b85f8807b00f40204131911a0384060409d85460164311403589d6027401a8ed71afd02760cf8d22806b04c402f8d9f014e317c275819f1a46000c04e8de7067a16441d38ddf006a0f44003413189d6067c0538003000a37dc6f38df90b521a3c4a5836f08023752082c0a701fd015e1dc805681ef012486183e281e3036c17480f080b3096c02c40f38bb2114c74340e9827211c47cb40c1818233140df8cb1005a01040018ed7196206fc060cee1194102fe70d8e25086a333a04cc091054600042928305060e0512048c305012102562cc86c521820094190408f9af2380a03ac1c119ed012e6dc8c9303d2356a01bd1270439008638884e91d1d006612c80c0802f005c00c85e90685005e0018681002d006613585c51e91005e03a826b0d0617140c985190032091c121856f002e17dc72e808f079d006628c85c504d6064c00c8ee50a321ddc2fb40198b8a09ac3418019047602e472d82f905ca146403a866d006e064c01081670bee397473d86290ab60e3404a88f7093205940258de88043171417c85190326127200cc5c504d6091428c80750d0619dc0c98019079e008477281568043171417c85190326127434185c504d6091428c86770cda064c05f4019803209ac17c82e50a32171484986830cee19b40c9802101d2087c012809902de140c13b855b21760f6a074c51904d61a0c33b866d0b8a064c77280bf84ee12c433f402185f2008200cc2f90a320064010c289052a0a4c010401985f2146433b866d0b8a064c00c80bf01d2184c0b58530817f064c2e285190a0619b433b801904d60be4341821f1dca09dc2584019804a006203ac07505f219dc3cd40758b8a09ac01b8075048d023e33b866d04ee454424240378b8a0c1c0008f48804317140c98167053e3b940a040018d02178c2f4817502ce1824361866d04ee17ac0aa81790d060bfc18285e90cba048405b808f206a04dc0988f4f1fde02fc13680f3131a000462383db006e0e9c63c8e231a8200846d540bf8bd619b4047813702623fbc361816704ee0bfc2f480bf01e718240c680f7228605a42ad820301e502fe18282ff0cda05540b3808f0bd240d436185eb016e) (ReplayFast.packedGroup 6 0x245c20080ab00ca00bc0b080a70dfe3cec1a1833f0c7613cc1e7810f0ce900be0b08f3b0c7619d42498162800f3b84001813d019e422420080070d520aec240870e8013015c03e8008803b004400e400f805e003c01f803b066e004401d80b7001e00bc770803f000a1b340c188b102e2052c096810b017217ca01dc02f1dc200fc0088005006a00ec109818305ee22c408581df01e642f201dc005005e00d40078ee1007e004485e827102521664764907d007643042fa905b012100fe00880d8807704243d340378d92009a017c37b01a9003e0078041060200fc2308307060200140a4800f008200ec23e8c27029e250c4b2895912ce40243a487df0bae0ac449a400f805e0c0401d800f184e01043cb402f805e03541bd8034805f001408e800f08c222c4008803d0b1200bc01b400f81aa010401d83010022001423e90f5006a04f405b8047074e1e5c14f8169001e0ddc73f40478022010423e90f5016e00d401d83010f2e0bec0a9829b03ca22b402389ed13ca03d413483b700d202d40b783cb03de118a023c04108fa43d401a8047058a23a2023c04108fa43d4163803480830044150403f86e204aa01dc0051dad00e601a87a7026500de05b845c8067004405b4027800a00443cd401f8d9218f2009c01518f6317405481c11871004628a80d5068a15ec03980051dc204f41bd801d0a2a007c1a28573023a005427180fd002a007428a83450ae6047427185b10b66004c0088a4c8027007400a8515068a15cc08e80a90b6616c41bb859700221c3c033861f145209bc1e9803a80231edc28a8345007a0044009802b010e046c03a8068803f00cc00ec01d003e0d340af83bf1dd1009609c8f9708e20fb200ec515003a2a04105401d9dc2007401b83c9003e0dec09c801501a61a04387817b086e019a00ecee1003e1a0400e801f006e15d408e8515002a17341bd85750a2a0054338867b024a19fc87a80350132446c01c83030f2d007600f8049004a39cc24c8139003a00dc2ba83c91f9a047428a801506ee0dec086803f0d020c1c013403f874a3e5c09c83ed026a020407480c1199a304466582c900c60f4c181885a804b007401b801f07923f34024851500aa15d401285c90229009600a811d0a06116c09c83ed026a030401282c508110096363869705f2026c3388303004a090a01bc0f9070e03da00fc6ff001b16147c785150b02431405d811d001a020c0a083e2801b3b8428a8ef9218a047424c801f1f3203ec02081070019007e05d85151df216141e4801f1e1a0f348418581218a047401b8e730736025c02a80d720ae00e201bc55d027201ac036804b0bba1b8c18082fb0292102479c8f370139007e2c283c90a2a3be486280bb003e03247b783e8803f145405d90830b0a0f241e6801f2236431400a804b0dfe00fc09c8037092218ec87a8402807f16141e48515218a02ec00a86ff007e124403c8068807f135408c8f96803f003400f8eca807300347e186ff003e047402c8515002a00e409f8375077e02943718573011e09b402340398a2a0d1437f801f00b203ac1df800d002a18ec7e187b700b215ec4d080e104e2044c01a84c12215007e00186fe801b016400a809504fe003400e808b003e04fc04983f7131d007e0068015012a09fc02c85150aea007c4d0811d0b99007e0068015003a022c04a827f00b2185c29e800d077e005400f801d01162b5c04a827f00b2145401f801518c2172c01c8486807f00341df8015003e017c00e808b012a09fc02c8515027a121c4958039007d007e006801d01162b5c32e8015012a09fc02c8515023a030c06383c90aea0ff42e6801f1342172c03780e50a6e350c7138e2b1b96334421e8127015d0396428878912c5031e00e8f148187003401980c2803b031c0018015012a09fc02c811706ea00740724117818e000c00a809504fe016404980eb8dc60ddc10540c7801a00ce2bd8adc801b005404a827f00b2031c37f807306ee0dec2cb809301d6045c019800c822f145408e837b000a005431d89a10ae60adc016821881d7005431d89a1006a00ec13783d31329031e05d8015012a09fc02c851509ea00c406380eb030e121c09e40eb818e005404a827f00b20ff409e40c78b0a0f2428a80311df213d405d8015012a09fc02c800301ca00dc3b880c681cb1b8c09e40958a2a005437f811d012a012408b86811f321614862908307920f3426580e5028a056410780030439039604a86ff0d0216141e681170a2a43147cc80fb2106012408e837707f1027632289d2812b3f0428a8345023a00542b9857b09c603f2045c57b1e29016600a80590122092c045815080b3022c125815104963f0c3db808b0a2a005404e8059027e0d0c1ba83bf079a000c09e801d012a059c24c813900da030c0bc83a480b31bfc1bb87b704963f0c04586ff009200540b38003023a04f431d809d0a2a029407c8f9700da02d42ba805901ca43d2045c11d049600542d885b3028603ac04582d32019050e00a80910496050a045c5b30b62092c0454039802a43941f3875b00721aa429481d702e5053631d8a4c81cf144407340dd81ba06aa065c0cb029905fe21c843700b505f60f188ea80c3018452740fd8a2a17c407e8f98808f011c23e410784f6005434081070be905ce14d814a827b3b8405480150279)) (q (ReplayFast.packedGroup 5 0x1402c4037800a105a01ac0050ba900ce00290e680630014023402f800a28da014c00511d9009e00288e6803f001445b4017800a2712008c005007d003e0208005801e1b140028026801f005c1978017000e1b34018803300220624770801f06f600bc014800e805f42f4387400f801e004403f4017806e10740178017004a0b34189402f85b20092015c01902ca3582014c0cf02b9003e00a800f02d50096010813d005e185c01a8007007a00ac014803b21ea3bf4012403b806600ea017c02f00662c8401a803b8802033c02590f4805f100401a802f019e011c0378059010e01c423290450ba900be2008074803b197c12f801c80430dec003401d887a0082000c0010c75006e00d830300ad006e2308057060a001400d892b0076007447e8063019602f4454401382d6004a00ec00d00021b0c25386870c9a056c47e40019f82000400a853a800300043368102800300bc2f485e30d0617ac18880550c16055475a8001003a39741e7807b1db2025a000c5eb003a17a402a80011fe2010c02940578d860222018c0110b6900862878e9d00423c1a006c00700620044006813c806300c40088303008100e626480388063452400eceb902020054018801d012500c602b805f048a0904008803105f2010202bc08b002a033c04c806509fa13cc02b40658662424c032409980be034c19980f0812f060401f409583920ca43c6408f88ce13ec724861f1c79022e00880408113009c02040878c12012a041c0b10181020671e843b1c9101360268ff080fb085c11a814e802f005400740098046005a001c00300110076001801c801b000c00640258006009203dc00301fd006e001801a80f3000c03e40758006082a039c003014101c600186f480df000c1f6406b800601aa036c0030749017e0018ec880b3000c09c4057823a103a028c00300a1015608e91428097047485f4049800601ea023c0031f2d010e001856a8083000c111403f8006087201dc003109d00e60018858805b000c421401783d601c40ce40078006010a002c02d0a36084c016832f000e1b14008800506060be400b866d007603bc22a88b103be11f401c81710e1601fa01dc011016e0cbc18286c5042600b433682f90606001c08e801101be036c04485950daa00fa016c30300220be40028331060a00ec3698331008201940b086c50022001410984ed00861fec17c830500760ddc08e802d0c76124c09e80b708ae130c14f80ad01a1010610984ed060a3b8400882f9000e1b1405b80890c6e11f422a803f82961e9c098403b9d9222c408f8064805f004486040078d8a0044775838b02d5000e00a80070006) (ReplayFast.packedGroup 4 0x2c2d480411da60372005cca904ba357a004c0091dc20dec00180b50c76002c65480191abd002e77089a1001a002c6558123003310ec526400b9dc209fc1bb802506f616a402080dd1da61ce40ab803680133b841bd8003016a003431d80251aa6329c2548d511a8226842d4800b0081000e012837b001a0064011816f007611ac01881c31c8a000c1d3833b001202541ac801d1c223b5471e4009874e0dec012800d01ce05bc23581c3005239141e5808f0cbe00246d98043001e0c145274003804a00641bd800d004605bc01d846b0062070c073802900062842014c0291c8a0d641d585d70976322400483cb00a236ca018c0250046187c77080a900cd008e1bd863b149a008c012801906f618ec4d0800b86ee3b841bd800d007a011c05f8031001631244b240479dc209fc012837b001a03142e781470e72055c124805d03fe0bec624807c807b09fc03c8073009201a4062814720aa1ce418c84a280473b8401180a9026d008e012803d06f6003421d812302fe008c0738019038602cc0408e2b00e6023464b83411c3100f61bd814c8053391470884bb086a02347184017802e0acc014403b8182016c041861f19c100e601c803a806b01842b08034807300f425c803e800b001401c4041800a292a01fc00500d500f6002806c8077))) (q (q (ReplayFast.packedGroup 3 0x6c00240038006004401f806302ee048400e85610d7200e4790401d800600440318177024200bc042809f0dda1c0401c8ee28023003c77080630152048400f80108037006c77080a90039007e2d1804d003b0cbc097401380c604840094003801e007c003806302420cbc001830300123b8400e876701c5007e28d80150152018c097812102d5005e00b82cb056a007a011cee10275007655983010145006e00d8111009e3fc200dc16b0306041200cc3030011002e00d80008013003c005802100120a8c0ba860b00ed002e00483911151002600a8024800704f41bb8ee106f6000c012800d0012092c048802b01da) (ReplayFast.packedGroup 2 0x241978005019a0092004c00f065e0014010839702da0092002c0150012003c003837b004a3b84054800d0e1e04ec00580110ac2006400240118066309c00b4005801e0114002817c8017003c00586cb03fa00d2004c021001e224401282b3059624d41cb8964800b0e6400440038026003c03180110006)) (q (ReplayFast.packedGroup 1 0x9415382bf000223bc182887c8003003c006800706f60e5c00088ba801b00340028027057e0092006c0090ac20034054802280170b040124009801e) (ReplayFast.packedGroup 0 0x15004a000400282bf00590006002800b001e0024001800d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25634 : (runProg 6 (evenMask 217) (s25634,get4 s25634 0) p25634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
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
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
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
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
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
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h48 h68 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s25634 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3959 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1156 88),(R (R Z5779 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2052 u48 48),(R Z6707 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u63 Z3025 63),(R Z7685 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),(R (R Z4937 u76 76) u86 86),(R (R Z299 u66 66) u86 86),(R (R Z299 u66 66) u86 86)⟩,⟨Z1341,Z6038,Z1341,Z1341⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z7022,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R u94 Z3221 94)⟩,⟨⟨(R Z590 u4 4),Z5136,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u94 Z1538 94),(R Z6222 u116 116),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2538 113),(R Z7195 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3452⟩,⟨⟨(R u79 Z786 79),Z5518,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1892,Z6488,Z1892,Z1892⟩,⟨(R Z2801 u86 86),Z7368,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4422,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5812 u48 48) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6909,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z3091,(R (R Z7824 u104 104) u116 116),Z3091,Z3091⟩⟩,⟨⟨(R Z377 u24 24),(R Z4966 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1393,(R Z6091 u116 116),Z1393,Z1393⟩,⟨Z2344,Z7041,Z2344,Z2344⟩,(R u127 Z3252 127)⟩,⟨⟨Z671,(R (R (R Z5323 u48 48) u86 86) u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6266 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z7232,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3534⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5582 u48 48) u112 112),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R Z1920 u97 97),Z6599,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u127 Z2850 127),Z7430,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3746⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u66 66) 68) u76 76) u84 84),(R (R Z4718 u48 48) u112 112),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u84 84)⟩,⟨Z1282,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1282,Z1282⟩,⟨Z2189,Z6930,Z2189,Z2189⟩,⟨Z3124,Z7845,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),(R Z4999 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1409 20),Z6139,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2372 u48 48),Z7113,(R Z2372 u48 48),(R Z2372 u48 48)⟩,(R u63 Z3273 63)⟩,⟨⟨Z719,(R Z5368 u86 86),Z719,Z719⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6292,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2700,(R Z7273 u104 104),Z2700,Z2700⟩,Z3594⟩,⟨⟨(R u20 Z979 20),(R (R Z5647 u48 48) u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u98 Z1957 98),(R Z6636 u104 104),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2943 113),Z7573,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3816⟩⟩,⟨⟨⟨Z255,(R (R Z4872 u48 48) u112 112),Z255,Z255⟩,⟨(R u94 Z1315 94),(R (R Z5864 u48 48) u112 112),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2242,(R Z6979 u116 116),Z2242,Z2242⟩,(R Z3199 u30 30)⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u106 106),(R (R (R Z5043 u48 48) u76 76) u112 112),(R (R (R Z511 u66 66) u76 76) u106 106),(R (R (R Z511 u66 66) u76 76) u106 106)⟩,⟨(R Z1470 u30 30),Z6176,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7164 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3372⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1812 u97 97),Z6428,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2768,Z7292,Z2768,Z2768⟩,Z3663⟩,⟨⟨(R Z1071 u86 86),Z5723,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2022,Z6675,Z2022,Z2022⟩,⟨Z2990,(R Z7664 u116 116),Z2990,Z2990⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4070 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1162 88),(R (R Z5792 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,Z6884,Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z7794 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4941 u76 76) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,Z6056,Z1369,Z1369⟩,⟨Z2304,(R Z7028 u116 116),Z2304,Z2304⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5153 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z6231,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2543 49),(R Z7199 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5538 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,Z6572,Z1897,Z1897⟩,⟨(R Z2805 u86 86),(R Z7381 u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4506,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1241,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1241,Z1241⟩,⟨(R Z2135 u97 97),Z6913,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3101,(R (R Z7830 u104 104) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4975 u48 48) u76 76) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1397,Z6099,Z1397,Z1397⟩,⟨Z2353,(R Z7050 u116 116),Z2353,Z2353⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z694 u30 30),(R (R Z5333 u86 86) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1628 u24 24) u30 30),Z6274,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2633 113),Z7236,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3540⟩,⟨⟨(R u20 Z924 20),(R Z5601 u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1926,Z6608,Z1926,Z1926⟩,⟨Z2871,Z7466,Z2871,Z2871⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,(R Z5845 u106 106),Z1287,Z1287⟩,⟨Z2212,Z6941,Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R Z7850 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R Z5009 u76 76),Z459,Z459⟩,⟨Z1413,Z6148,Z1413,Z1413⟩,⟨Z2394,Z7117,Z2394,Z2394⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1770,(R Z6324 u104 104),Z1770,Z1770⟩,⟨(R u113 Z2727 113),Z7278,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3616⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R Z5659 u48 48) u112 112),(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨(R u98 Z1967 98),(R Z6648 u104 104),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2953 113),Z7577,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3827⟩⟩,⟨⟨⟨Z267,(R (R Z4890 u48 48) u112 112),Z267,Z267⟩,⟨(R u94 Z1320 94),(R (R Z5870 u48 48) u112 112),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2251,Z7004,Z2251,Z2251⟩,(R Z3203 u30 30)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1480 94),Z6199,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2518 49),Z7173,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3380⟩,⟨⟨(R u79 Z751 79),(R Z5415 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1817 u97 97),(R Z6439 u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2776,(R Z7304 u116 116),Z2776,Z2776⟩,Z3670⟩,⟨⟨Z1082,(R (R Z5743 u48 48) u112 112),Z1082,Z1082⟩,⟨(R Z2028 u104 104),Z6683,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3002,(R Z7669 u104 104),Z3002,Z3002⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4138,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1216 88),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2104,Z6896,Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z7809 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1377,Z6072,Z1377,Z1377⟩,⟨Z2326,Z7032,Z2326,Z2326⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5179 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6242,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2550 49),(R Z7220 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5548,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1905,Z6583,Z1905,Z1905⟩,⟨(R u63 Z2826 63),(R Z7392 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4634 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1260,Z5825,Z1260,Z1260⟩,⟨Z2142,Z6917,Z2142,Z2142⟩,⟨Z3113,(R Z7834 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u1 Z415 1),(R Z4980 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,Z6106,Z1401,Z1401⟩,⟨Z2357,Z7056,Z2357,Z2357⟩,(R u127 Z3261 127)⟩,⟨⟨(R u94 Z703 94),(R Z5343 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z6282 u116 116),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R Z2645 u116 116),Z7260,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3560⟩,⟨⟨Z961,Z5607,Z961,Z961⟩,⟨Z1933,Z6616,Z1933,Z1933⟩,⟨(R u88 Z2889 88),Z7479,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,(R Z5850 u106 106),Z1292,Z1292⟩,⟨Z2218,Z6963,Z2218,Z2218⟩,(R u127 Z3162 127)⟩,⟨⟨Z478,(R (R (R Z5025 u48 48) u76 76) u112 112),Z478,Z478⟩,⟨Z1427,(R Z6159 u116 116),Z1427,Z1427⟩,⟨(R Z2399 u106 106),(R (R Z7155 u104 104) u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3317⟩,⟨⟨(R u15 Z735 15),(R Z5387 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1789,Z6336,Z1789,Z1789⟩,⟨(R u113 Z2738 113),(R Z7284 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3620⟩,⟨⟨Z1027,(R Z5691 u106 106),Z1027,Z1027⟩,⟨Z1977,Z6659,Z1977,Z1977⟩,⟨Z2961,Z7625,Z2961,Z2961⟩,Z3832⟩⟩,⟨⟨⟨Z271,(R (R Z4900 u48 48) u112 112),Z271,Z271⟩,⟨(R u94 Z1326 94),Z5903,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2258,Z7011,Z2258,Z2258⟩,(R u94 Z3212 94)⟩,⟨⟨(R u79 Z556 79),(R Z5074 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R Z6207 u104 104),Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z7183,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3397⟩,⟨⟨(R u79 Z755 79),(R (R Z5439 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1826,Z6460,Z1826,Z1826⟩,⟨Z2781,Z7335,Z2781,Z2781⟩,Z3691⟩,⟨⟨(R (R Z1098 u24 24) u30 30),Z5750,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2036,(R Z6691 u116 116),Z2036,Z2036⟩,⟨(R Z3012 u106 106),Z7673,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4306 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5804,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2109,Z6902,Z2109,Z2109⟩,⟨Z3080,(R Z7816 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z346 79),(R Z4954 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,Z6083,Z1388,Z1388⟩,⟨Z2339,Z7036,Z2339,Z2339⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5189 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6258,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z7226,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3517⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1912,(R Z6591 u116 116),Z1912,Z1912⟩,⟨(R u127 Z2841 127),Z7421,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4678 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1265,(R (R Z5833 u48 48) u112 112),Z1265,Z1265⟩,⟨Z2149,(R Z6925 u104 104),Z2149,Z2149⟩,⟨Z3120,(R Z7841 u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z440 65),(R Z4989 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1405 20),Z6123,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2367,Z7080,Z2367,Z2367⟩,(R u63 Z3266 63)⟩,⟨⟨(R u94 Z714 94),(R Z5352 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6287,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u20 Z2665 20),Z7267,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3579⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5634 u48 48) u106 106) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1940,Z6624,Z1940,Z1940⟩,⟨(R u49 Z2920 49),Z7485,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4845 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1302,(R (R Z5858 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2237,Z6973,Z2237,Z2237⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R Z5033 u76 76),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6167,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7159,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3324⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1798,Z6347,Z1798,Z1798⟩,⟨(R u113 Z2745 113),Z7288,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3647⟩,⟨⟨Z1063,(R (R Z5704 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2001,Z6667,Z2001,Z2001⟩,⟨Z2978,Z7658,Z2978,Z2978⟩,Z3849⟩⟩,⟨⟨⟨Z288,(R (R (R Z4917 u48 48) u76 76) u112 112),Z288,Z288⟩,⟨(R u94 Z1331 94),Z5951,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z7017 u104 104),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3217⟩,⟨⟨(R Z586 u4 4),Z5100,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u94 Z1530 94),Z6215,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2531 113),Z7189,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3420⟩,⟨⟨(R u15 Z761 15),Z5506,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u68 Z1853 68),Z6474,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2791,Z7339,Z2791,Z2791⟩,Z3697⟩,⟨⟨(R Z1150 u24 24),(R (R Z5764 u48 48) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2043,Z6699,Z2043,Z2043⟩,⟨(R Z3016 u106 106),Z7680,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4034 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1158 88),(R (R Z5783 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2053,(R Z6708 u116 116),Z2053,Z2053⟩,⟨(R u63 Z3037 63),(R Z7686 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4938 u76 76) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,Z6040,Z1343,Z1343⟩,⟨Z2295,(R Z7024 u116 116),Z2295,Z2295⟩,(R u94 Z3222 94)⟩,⟨⟨(R Z591 u4 4),(R (R Z5144 u48 48) u112 112),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u94 Z1539 94),(R Z6223 u116 116),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z7196,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3454⟩,⟨⟨(R u79 Z787 79),Z5519,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1893,Z6491,Z1893,Z1893⟩,⟨(R Z2802 u86 86),Z7375,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4454 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5813 u48 48) u112 112),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6910 u104 104),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3093,(R Z7825 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u88 Z382 88),(R Z4967 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1394,(R Z6092 u116 116),Z1394,Z1394⟩,⟨Z2345,(R Z7046 u104 104),Z2345,Z2345⟩,(R u127 Z3253 127)⟩,⟨⟨Z676,(R Z5327 u86 86),Z676,Z676⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6268 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z7233,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩,⟨⟨(R (R Z915 u66 66) u86 86),(R (R Z5583 u48 48) u112 112),(R (R Z915 u66 66) u86 86),(R (R Z915 u66 66) u86 86)⟩,⟨(R Z1922 u97 97),Z6600,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u127 Z2852 127),(R Z7431 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3747⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u76 76) u84 84),(R (R (R Z4747 u48 48) u76 76) u112 112),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u84 84),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u84 84)⟩,⟨Z1283,(R Z5840 u106 106),Z1283,Z1283⟩,⟨Z2191,Z6934,Z2191,Z2191⟩,⟨(R u63 Z3127 63),(R Z7846 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5000 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1410,Z6140,Z1410,Z1410⟩,⟨Z2382,Z7114,Z2382,Z2382⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),Z6304,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106)⟩,⟨(R u49 Z2706 49),(R (R Z7275 u104 104) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3613⟩,⟨⟨(R u20 Z985 20),(R (R Z5649 u48 48) u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1958,(R Z6640 u104 104),Z1958,Z1958⟩,⟨(R u113 Z2946 113),Z7574,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3817⟩⟩,⟨⟨⟨Z261,(R (R Z4879 u48 48) u112 112),Z261,Z261⟩,⟨Z1317,(R (R Z5865 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2245,Z6980,Z2245,Z2245⟩,(R Z3200 u30 30)⟩,⟨⟨Z512,(R (R (R Z5047 u48 48) u76 76) u112 112),Z512,Z512⟩,⟨(R Z1471 u30 30),Z6184,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2510 49),Z7165,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3373⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1813 u97 97),Z6431,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2769,Z7295,Z2769,Z2769⟩,Z3665⟩,⟨⟨(R Z1072 u86 86),(R (R Z5728 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2024 u104 104),Z6676,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2992,Z7665,Z2992,Z2992⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4074 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1167,Z5793,Z1167,Z1167⟩,⟨Z2084,Z6892,Z2084,Z2084⟩,⟨(R u127 Z3051 127),(R Z7798 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4943 u76 76) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1370,Z6067,Z1370,Z1370⟩,⟨Z2318,Z7029,Z2318,Z2318⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z634 15),(R (R Z5161 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z6232,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u49 Z2545 49),Z7200,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5539,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1899,(R Z6576 u104 104),Z1899,Z1899⟩,⟨Z2806,Z7388,Z2806,Z2806⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4538 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1242,(R Z5820 u106 106),Z1242,Z1242⟩,⟨Z2137,(R Z6914 u116 116),Z2137,Z2137⟩,⟨Z3107,(R (R Z7831 u104 104) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4976 u76 76),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1398,Z6100,Z1398,Z1398⟩,⟨Z2354,Z7051,Z2354,Z2354⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z695 u30 30),(R (R (R Z5336 u48 48) u86 86) u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1629 u30 30),Z6276,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2634 113),Z7237,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3543⟩,⟨⟨(R u20 Z925 20),(R (R Z5604 u48 48) u112 112),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1927,Z6611,Z1927,Z1927⟩,⟨Z2876,(R Z7469 u104 104),Z2876,Z2876⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4816,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1288,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1288,Z1288⟩,⟨Z2214,(R Z6943 u116 116),Z2214,Z2214⟩,⟨(R u127 Z3152 127),(R Z7852 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z471,(R Z5010 u76 76),Z471,Z471⟩,⟨(R u20 Z1414 20),Z6151,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R Z2395 u106 106) u112 112),Z7140,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z731 15),(R Z5379 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1786,Z6331,Z1786,Z1786⟩,⟨(R u113 Z2731 113),Z7281,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3617⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u24 24),(R (R Z5676 u48 48) u112 112),(R (R u20 (R Z996 u4 4) 20) u24 24),(R (R u20 (R Z996 u4 4) 20) u24 24)⟩,⟨(R u98 Z1968 98),(R Z6652 u104 104),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2955 113),(R (R Z7615 u104 104) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3829⟩⟩,⟨⟨⟨Z268,(R (R Z4894 u48 48) u112 112),Z268,Z268⟩,⟨(R u94 Z1321 94),(R (R Z5871 u48 48) u112 112),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2252,(R Z7006 u116 116),Z2252,Z2252⟩,Z3208⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1481 94),Z6200,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2521 49),Z7176,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3392⟩,⟨⟨(R u79 Z752 79),(R Z5417 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1818,Z6443,Z1818,Z1818⟩,⟨Z2777,Z7305,Z2777,Z2777⟩,Z3680⟩,⟨⟨Z1083,(R (R Z5747 u48 48) u112 112),Z1083,Z1083⟩,⟨Z2031,Z6684,Z2031,Z2031⟩,⟨Z3004,(R (R Z7670 u104 104) u116 116),Z3004,Z3004⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4174 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1217 88),(R Z5799 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2105,(R Z6898 u116 116),Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z7810,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4949 u76 76) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,(R Z6076 u104 104),Z1381,Z1381⟩,⟨Z2328,Z7033,Z2328,Z2328⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z648 79),(R (R Z5183 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z6244,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2572 113),Z7222,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5555 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1906,Z6584,Z1906,Z1906⟩,⟨(R u127 Z2834 127),(R Z7395 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4637,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1261,(R (R Z5828 u48 48) u112 112),Z1261,Z1261⟩,⟨Z2143,Z6920,Z2143,Z2143⟩,⟨Z3116,Z7835,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4984 u76 76) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1402 20),Z6108,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2358,(R Z7061 u104 104),Z2358,Z2358⟩,(R u127 Z3263 127)⟩,⟨⟨(R u94 Z705 94),(R Z5344 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z6283 u116 116),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u20 Z2654 20),Z7261,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3561⟩,⟨⟨(R Z964 u84 84),(R (R Z5613 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,(R Z6619 u116 116),Z1934,Z1934⟩,⟨(R u88 Z2900 88),(R Z7480 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4831 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1296,(R Z5852 u106 106),Z1296,Z1296⟩,⟨Z2229,(R Z6964 u104 104),Z2229,Z2229⟩,(R u127 Z3163 127)⟩,⟨⟨Z483,(R Z5026 u76 76),Z483,Z483⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z6160 u116 116),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7156 u104 104),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3318⟩,⟨⟨(R u15 Z737 15),(R Z5388 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1791,(R Z6339 u116 116),Z1791,Z1791⟩,⟨(R u113 Z2739 113),Z7285,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3642⟩,⟨⟨Z1032,(R (R Z5698 u48 48) u112 112),Z1032,Z1032⟩,⟨Z1978,Z6660,Z1978,Z1978⟩,⟨Z2965,(R Z7631 u116 116),Z2965,Z2965⟩,Z3842⟩⟩,⟨⟨⟨Z272,(R (R Z4905 u76 76) u86 86),Z272,Z272⟩,⟨(R u94 Z1327 94),Z5907,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2262,(R Z7013 u116 116),Z2262,Z2262⟩,(R u94 Z3213 94)⟩,⟨⟨(R u79 Z557 79),(R Z5077 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,(R Z6208 u104 104),Z1499,Z1499⟩,⟨(R u113 Z2527 113),Z7184,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3399⟩,⟨⟨(R u79 Z757 79),Z5479,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1835,Z6464,Z1835,Z1835⟩,⟨Z2782,(R Z7336 u104 104),Z2782,Z2782⟩,Z3692⟩,⟨⟨(R (R Z1100 u24 24) u30 30),(R (R Z5757 u48 48) u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2037,(R Z6692 u116 116),Z2037,Z2037⟩,⟨Z3013,(R Z7675 u116 116),Z3013,Z3013⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4354 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5807 u48 48) u112 112),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2121,Z6904,Z2121,Z2121⟩,⟨Z3085,(R Z7818 u104 104),Z3085,Z3085⟩⟩,⟨⟨Z349,(R (R (R Z4962 u48 48) u76 76) u112 112),Z349,Z349⟩,⟨Z1389,Z6084,Z1389,Z1389⟩,⟨Z2340,Z7037,Z2340,Z2340⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z659 79),Z5190,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6260,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2576 113),Z7229,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3524⟩,⟨⟨Z889,(R (R Z5573 u48 48) u112 112),Z889,Z889⟩,⟨Z1913,(R Z6592 u116 116),Z1913,Z1913⟩,⟨(R u127 Z2846 127),Z7426,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4694 u48 48) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1273,(R (R Z5834 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2152,Z6927,Z2152,Z2152⟩,⟨(R Z3121 u116 116),Z7842,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4990 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,Z6124,Z1406,Z1406⟩,⟨Z2368,Z7095,Z2368,Z2368⟩,(R u63 Z3268 63)⟩,⟨⟨Z715,(R (R (R Z5359 u48 48) u86 86) u112 112),Z715,Z715⟩,⟨(R u98 Z1750 98),Z6288,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u20 Z2666 20),Z7268,(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3589⟩,⟨⟨Z969,(R Z5636 u106 106),Z969,Z969⟩,⟨Z1944,Z6627,Z1944,Z1944⟩,⟨(R u49 Z2921 49),(R Z7486 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4851,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1303,(R (R Z5859 u48 48) u112 112),Z1303,Z1303⟩,⟨Z2238,Z6974,Z2238,Z2238⟩,Z3175⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u106 106),(R Z5034 u76 76),(R (R (R Z507 u66 66) u76 76) u106 106),(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6168,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7160 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3325⟩,⟨⟨(R u79 Z744 79),(R (R Z5401 u86 86) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1799,Z6416,Z1799,Z1799⟩,⟨Z2750,Z7289,Z2750,Z2750⟩,Z3649⟩,⟨⟨Z1064,(R (R Z5713 u48 48) u112 112),Z1064,Z1064⟩,⟨Z2015,Z6668,Z2015,Z2015⟩,⟨Z2981,Z7659,Z2981,Z2981⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),(R Z4918 u76 76),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R u94 Z1333 94),Z6032,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z7019 u104 104) u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R u94 Z3218 94)⟩,⟨⟨(R Z587 u4 4),Z5105,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u94 Z1532 94),Z6216,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2533 113),Z7190,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3432⟩,⟨⟨(R u15 Z763 15),Z5509,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u98 (R u68 Z1859 68) 98),Z6476,(R u98 (R u68 Z1859 68) 98),(R u98 (R u68 Z1859 68) 98)⟩,⟨Z2793,(R Z7340 u116 116),Z2793,Z2793⟩,Z3699⟩,⟨⟨(R Z1151 u24 24),Z5765,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2046,Z6700,Z2046,Z2046⟩,⟨(R Z3017 u106 106),Z7681,(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4058 u76 76) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1159 88),(R (R Z5784 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2054 u48 48),Z6711,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u127 Z3045 127),Z7687,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4939 u76 76) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,Z6044,Z1364,Z1364⟩,⟨Z2300,Z7025,Z2300,Z2300⟩,(R u94 Z3223 94)⟩,⟨⟨Z618,Z5149,Z618,Z618⟩,⟨(R u94 Z1542 94),Z6227,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2541,Z7197,Z2541,Z2541⟩,Z3455⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5528 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1894,Z6492,Z1894,Z1894⟩,⟨(R Z2803 u86 86),(R Z7378 u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3710⟩⟩,⟨⟨⟨Z88,Z4470,Z88,Z88⟩,⟨Z1235,Z5814,Z1235,Z1235⟩,⟨(R (R Z2133 u97 97) u106 106),Z6911,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3094,(R Z7826 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4968 u76 76),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1395,Z6095,Z1395,Z1395⟩,⟨Z2347,Z7047,Z2347,Z2347⟩,(R u127 Z3254 127)⟩,⟨⟨Z682,(R Z5329 u86 86),Z682,Z682⟩,⟨Z1606,Z6270,Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z7234,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3538⟩,⟨⟨Z917,(R (R Z5594 u48 48) u112 112),Z917,Z917⟩,⟨(R Z1923 u97 97),(R Z6604 u104 104),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2855,Z7432,Z2855,Z2855⟩,Z3749⟩⟩,⟨⟨⟨Z194,(R (R Z4764 u48 48) u112 112),Z194,Z194⟩,⟨Z1285,(R Z5841 u106 106),Z1285,Z1285⟩,⟨Z2203,Z6937,Z2203,Z2203⟩,⟨(R u63 Z3128 63),(R Z7847 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5003 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1411 20),(R Z6144 u104 104),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2383,(R Z7115 u116 116),Z2383,Z2383⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z727 15),(R Z5370 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),Z6316,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106)⟩,⟨(R u49 Z2707 49),(R Z7276 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3614⟩,⟨⟨(R (R u20 (R Z991 u4 4) 20) u24 24),Z5650,(R (R u20 (R Z991 u4 4) 20) u24 24),(R (R u20 (R Z991 u4 4) 20) u24 24)⟩,⟨Z1959,(R (R Z6643 u104 104) u116 116),Z1959,Z1959⟩,⟨(R u113 Z2947 113),(R Z7575 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3823⟩⟩,⟨⟨⟨Z263,(R (R (R Z4885 u48 48) u106 106) u112 112),Z263,Z263⟩,⟨Z1318,Z5866,Z1318,Z1318⟩,⟨Z2246,Z6981,Z2246,Z2246⟩,(R Z3201 u30 30)⟩,⟨⟨(R u15 Z518 15),(R Z5049 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1478 94),Z6186,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2514 49),Z7166,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3375⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1814 u97 97),Z6432,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2773,Z7302,Z2773,Z2773⟩,Z3666⟩,⟨⟨(R Z1074 u86 86),(R (R (R Z5734 u48 48) u106 106) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2025 u104 104),(R Z6679 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2995,Z7666,Z2995,Z2995⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1171,Z5794,Z1171,Z1171⟩,⟨Z2093,Z6893,Z2093,Z2093⟩,⟨(R u127 Z3056 127),(R (R Z7800 u104 104) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,Z6068,Z1375,Z1375⟩,⟨Z2319,Z7030,Z2319,Z2319⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5168 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1549 94),Z6234,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2546 49),Z7201,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5540,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1900,Z6579,Z1900,Z1900⟩,⟨(R u63 Z2814 63),(R Z7389 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4574 u48 48) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1248,(R Z5821 u106 106),Z1248,Z1248⟩,⟨Z2139,Z6915,Z2139,Z2139⟩,⟨Z3109,(R Z7832 u104 104),Z3109,Z3109⟩⟩,⟨⟨Z406,(R Z4977 u76 76),Z406,Z406⟩,⟨(R u20 Z1399 20),Z6103,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2355,Z7052,Z2355,Z2355⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z696 u30 30),(R Z5337 u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6278,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2635 113),Z7257,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩,⟨⟨(R u20 Z926 20),Z5605,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1928,Z6612,Z1928,Z1928⟩,⟨(R Z2881 u24 24),(R Z7472 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4819 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1290,Z1290⟩,⟨Z2215,Z6959,Z2215,Z2215⟩,(R u127 Z3153 127)⟩,⟨⟨Z472,(R Z5011 u76 76),Z472,Z472⟩,⟨Z1421,Z6152,Z1421,Z1421⟩,⟨(R (R Z2396 u106 106) u112 112),Z7147,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z732 15),(R Z5384 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1787,Z6332,Z1787,Z1787⟩,⟨(R u113 Z2732 113),Z7282,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3618⟩,⟨⟨Z1023,(R (R Z5683 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u98 Z1969 98),Z6655,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2956 113),(R Z7616 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3830⟩⟩,⟨⟨⟨Z269,(R (R Z4898 u48 48) u112 112),Z269,Z269⟩,⟨Z1324,Z5872,Z1324,Z1324⟩,⟨Z2256,Z7007,Z2256,Z2256⟩,(R u94 Z3210 94)⟩,⟨⟨(R u79 Z551 79),(R Z5054 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1482 94),Z6203,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2524 49),Z7179,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3393⟩,⟨⟨(R u79 Z753 79),Z5418,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1823,Z6444,Z1823,Z1823⟩,⟨Z2778,Z7320,Z2778,Z2778⟩,Z3689⟩,⟨⟨Z1086,(R (R Z5748 u48 48) u112 112),Z1086,Z1086⟩,⟨Z2033,Z6687,Z2033,Z2033⟩,⟨Z3006,(R Z7671 u104 104),Z3006,Z3006⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4270 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1218 88),(R Z5801 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2107,Z6899,Z2107,Z2107⟩,⟨(R u127 Z3063 127),(R Z7812 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4950 u76 76) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,Z6079,Z1382,Z1382⟩,⟨Z2329,(R Z7034 u116 116),Z2329,Z2329⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z656 79),(R (R Z5187 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6246,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u98 Z2573 98) 113),Z7223,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3496⟩,⟨⟨Z864,(R (R Z5562 u48 48) u112 112),Z864,Z864⟩,⟨Z1907,Z6587,Z1907,Z1907⟩,⟨(R u127 Z2837 127),(R Z7396 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1262,Z5829,Z1262,Z1262⟩,⟨Z2146,Z6923,Z2146,Z2146⟩,⟨(R Z3118 u116 116),Z7836,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1403 20),Z6112,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2365,(R Z7065 u116 116),Z2365,Z2365⟩,Z3264⟩,⟨⟨(R u94 Z707 94),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6284 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u20 Z2657 20),(R Z7262 u116 116),(R u20 Z2657 20),(R u20 Z2657 20)⟩,Z3572⟩,⟨⟨(R Z965 u84 84),(R (R Z5621 u48 48) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1938,(R Z6620 u116 116),Z1938,Z1938⟩,⟨(R (R Z2906 u104 104) u116 116),Z7481,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4834 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1297,(R (R Z5853 u48 48) u112 112),Z1297,Z1297⟩,⟨Z2230,(R Z6968 u116 116),Z2230,Z2230⟩,(R u127 Z3164 127)⟩,⟨⟨Z484,(R Z5027 u76 76),Z484,Z484⟩,⟨(R Z1442 u84 84),Z6163,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2401,(R Z7157 u104 104),Z2401,Z2401⟩,Z3320⟩,⟨⟨(R u15 Z738 15),(R Z5389 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1796,Z6343,Z1796,Z1796⟩,⟨(R u113 Z2743 113),Z7286,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3644⟩,⟨⟨Z1046,(R (R Z5702 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1980,(R Z6663 u116 116),Z1980,Z1980⟩,⟨Z2968,Z7655,Z2968,Z2968⟩,Z3847⟩⟩,⟨⟨⟨Z273,(R Z4907 u76 76),Z273,Z273⟩,⟨Z1328,Z5922,Z1328,Z1328⟩,⟨(R Z2263 u48 48),Z7014,(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3215⟩,⟨⟨(R Z562 u76 76),(R (R Z5081 u86 86) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 Z1527 94),Z6211,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2529 113),Z7186,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3412⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u98 Z1846 98),(R Z6468 u104 104),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2787,Z7337,Z2787,Z2787⟩,Z3694⟩,⟨⟨Z1129,(R Z5761 u106 106),Z1129,Z1129⟩,⟨Z2040,Z6695,Z2040,Z2040⟩,⟨(R Z3014 u106 106),Z7678,(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4370,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5808,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2122,Z6905,Z2122,Z2122⟩,⟨Z3086,(R Z7822 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z353,(R Z4963 u76 76),Z353,Z353⟩,⟨Z1390,Z6087,Z1390,Z1390⟩,⟨Z2342,Z7038,Z2342,Z2342⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z660 79),Z5192,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6262,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 (R u98 Z2577 98) 113),Z7230,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,Z3528⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u86 86),(R (R Z5577 u48 48) u112 112),(R (R (R Z911 u66 66) u84 84) u86 86),(R (R (R Z911 u66 66) u84 84) u86 86)⟩,⟨(R Z1918 u97 97),Z6595,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u127 Z2847 127),(R Z7427 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3743⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u76 76) u84 84),(R (R Z4710 u48 48) u112 112),(R (R (R u68 (R Z188 u66 66) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u66 66) 68) u76 76) u84 84)⟩,⟨Z1274,Z5835,Z1274,Z1274⟩,⟨Z2155,Z6928,Z2155,Z2155⟩,⟨(R Z3122 u116 116),(R Z7843 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4995 u76 76) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,Z6135,Z1407,Z1407⟩,⟨(R Z2369 u48 48),(R Z7100 u104 104),(R Z2369 u48 48),(R Z2369 u48 48)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u94 Z716 94),(R Z5364 u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z6290,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R u20 Z2667 20),(R Z7269 u116 116),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3591⟩,⟨⟨(R u20 Z972 20),(R (R Z5639 u48 48) u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u98 Z1955 98),Z6628,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u49 Z2932 49),Z7488,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3811⟩⟩,⟨⟨⟨Z244,(R (R Z4855 u48 48) u112 112),Z244,Z244⟩,⟨Z1304,Z5860,Z1304,Z1304⟩,⟨Z2240,(R Z6975 u104 104),Z2240,Z2240⟩,Z3177⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R (R (R Z509 u66 66) u76 76) u106 106),(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨Z1447,Z6170,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7162,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3326⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1800,Z6420,Z1800,Z1800⟩,⟨Z2753,(R Z7290 u116 116),Z2753,Z2753⟩,Z3651⟩,⟨⟨Z1065,(R (R Z5721 u48 48) u112 112),Z1065,Z1065⟩,⟨Z2016,Z6671,Z2016,Z2016⟩,⟨Z2984,(R Z7660 u104 104),Z2984,Z2984⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R Z4919 u76 76),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z1334,Z6035,Z1334,Z1334⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z7020 u104 104),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u94 Z3219 94)⟩,⟨⟨Z588,(R (R Z5111 u48 48) u112 112),Z588,Z588⟩,⟨(R u94 Z1533 94),Z6219,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2534 113),Z7193,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3434⟩,⟨⟨(R u15 Z764 15),Z5510,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,(R Z6482 u116 116),Z1871,Z1871⟩,⟨Z2796,Z7341,Z2796,Z2796⟩,Z3701⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z5770 u48 48) u106 106) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2049,(R Z6703 u116 116),Z2049,Z2049⟩,⟨Z3018,(R Z7682 u116 116),Z3018,Z3018⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4066 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1161 88),(R (R Z5785 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2056 u48 48),Z6712,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u127 Z3049 127),Z7789,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4940 u76 76) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,Z6052,Z1366,Z1366⟩,⟨Z2303,Z7027,Z2303,Z2303⟩,Z3224⟩,⟨⟨(R u15 Z621 15),Z5152,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1545 94),Z6228,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2542 49),Z7198,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5533,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,Z6571,Z1896,Z1896⟩,⟨(R Z2804 u86 86),(R (R Z7380 u104 104) u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4498 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,(R Z5817 u106 106),Z1236,Z1236⟩,⟨(R (R Z2134 u97 97) u106 106),Z6912,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3100,(R (R Z7827 u104 104) u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4971 u76 76),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨(R u20 Z1396 20),Z6096,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2348,Z7048,Z2348,Z2348⟩,(R u127 Z3255 127)⟩,⟨⟨Z689,(R Z5330 u86 86),Z689,Z689⟩,⟨(R (R Z1627 u24 24) u30 30),Z6272,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2632 113),(R Z7235 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3539⟩,⟨⟨(R u20 Z922 20),Z5599,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1924,Z6607,Z1924,Z1924⟩,⟨Z2859,Z7459,Z2859,Z2859⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4792 u86 86) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1286,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1286,Z1286⟩,⟨Z2210,(R Z6939 u104 104),Z2210,Z2210⟩,⟨(R u63 Z3140 63),Z7848,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R (R (R Z5008 u48 48) u76 76) u112 112),Z455,Z455⟩,⟨(R u20 Z1412 20),Z6147,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2384,Z7116,Z2384,Z2384⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z728 15),(R Z5371 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z6320,Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R Z7277 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3615⟩,⟨⟨(R (R u20 (R Z993 u4 4) 20) u24 24),Z5652,(R (R u20 (R Z993 u4 4) 20) u24 24),(R (R u20 (R Z993 u4 4) 20) u24 24)⟩,⟨Z1960,(R (R Z6644 u104 104) u116 116),Z1960,Z1960⟩,⟨(R u113 Z2952 113),Z7576,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3826⟩⟩,⟨⟨⟨Z264,(R Z4888 u106 106),Z264,Z264⟩,⟨(R u94 Z1319 94),(R (R Z5869 u48 48) u112 112),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2250,(R Z7002 u104 104),Z2250,Z2250⟩,(R Z3202 u30 30)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1479 94),Z6188,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2515 49),(R Z7171 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3378⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1815 u97 97),Z6436,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2774,Z7303,Z2774,Z2774⟩,Z3668⟩,⟨⟨Z1075,(R (R Z5739 u48 48) u112 112),Z1075,Z1075⟩,⟨(R Z2027 u104 104),(R Z6680 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2998,(R Z7668 u104 104),Z2998,Z2998⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4114 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,(R Z5797 u106 106),Z1181,Z1181⟩,⟨Z2095,(R Z6894 u104 104),Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R Z7801 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4946 u76 76) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1376,Z6071,Z1376,Z1376⟩,⟨Z2321,(R Z7031 u116 116),Z2321,Z2321⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6236,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2548 49),Z7215,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5547 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1901,Z6580,Z1901,Z1901⟩,⟨(R u63 Z2815 63),Z7390,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4606 u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1259,(R (R Z5824 u48 48) u112 112),Z1259,Z1259⟩,⟨Z2140,Z6916,Z2140,Z2140⟩,⟨Z3110,Z7833,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z414 1),(R Z4978 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,Z6104,Z1400,Z1400⟩,⟨Z2356,Z7053,Z2356,Z2356⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z697 u30 30),(R Z5341 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6280,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2636 113),(R Z7258 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3559⟩,⟨⟨Z960,Z5606,Z960,Z960⟩,⟨Z1932,Z6615,Z1932,Z1932⟩,⟨(R Z2883 u24 24),Z7474,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4822 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1291,Z1291⟩,⟨Z2217,Z6962,Z2217,Z2217⟩,(R u127 Z3154 127)⟩,⟨⟨Z475,(R (R (R Z5017 u48 48) u76 76) u112 112),Z475,Z475⟩,⟨Z1424,Z6156,Z1424,Z1424⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7153 u104 104),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1788,Z6335,Z1788,Z1788⟩,⟨(R u113 Z2733 113),Z7283,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3619⟩,⟨⟨Z1025,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1025,Z1025⟩,⟨(R Z1974 u104 104),Z6656,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7624 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3831⟩⟩,⟨⟨⟨Z270,(R (R Z4899 u48 48) u112 112),Z270,Z270⟩,⟨(R u94 Z1325 94),Z5883,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2257,Z7008,Z2257,Z2257⟩,Z3211⟩,⟨⟨(R u79 Z555 79),(R Z5056 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z6204,Z1490,Z1490⟩,⟨(R u113 Z2525 113),(R Z7181 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3395⟩,⟨⟨(R u79 Z754 79),(R (R Z5427 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1824,Z6448,Z1824,Z1824⟩,⟨Z2779,Z7334,Z2779,Z2779⟩,Z3690⟩,⟨⟨Z1095,(R (R Z5749 u48 48) u112 112),Z1095,Z1095⟩,⟨Z2034,Z6688,Z2034,Z2034⟩,⟨Z3009,(R Z7672 u104 104),Z3009,Z3009⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1228 88),(R (R Z5803 u48 48) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2108,Z6901,Z2108,Z2108⟩,⟨Z3071,(R Z7815 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),(R Z4952 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1387,Z6080,Z1387,Z1387⟩,⟨Z2338,(R Z7035 u116 116),Z2338,Z2338⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z5188 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6248,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2574 113),Z7225,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3510⟩,⟨⟨(R u20 Z875 20),(R Z5566 u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1911,Z6588,Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z7397,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1264,(R (R Z5832 u48 48) u112 112),Z1264,Z1264⟩,⟨Z2148,Z6924,Z2148,Z2148⟩,⟨(R Z3119 u116 116),Z7839,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4988 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,Z6120,Z1404,Z1404⟩,⟨Z2366,(R Z7079 u116 116),Z2366,Z2366⟩,(R u63 Z3265 63)⟩,⟨⟨(R u94 Z709 94),(R Z5350 u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6286,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,Z7263,Z2664,Z2664⟩,Z3575⟩,⟨⟨(R Z966 u84 84),(R (R Z5628 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1939,Z6623,Z1939,Z1939⟩,⟨Z2912,(R Z7483 u116 116),Z2912,Z2912⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4842 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1298,(R (R Z5857 u48 48) u112 112),Z1298,Z1298⟩,⟨Z2236,Z6969,Z2236,Z2236⟩,(R u127 Z3165 127)⟩,⟨⟨Z491,(R (R (R Z5032 u48 48) u76 76) u112 112),Z491,Z491⟩,⟨(R Z1443 u76 76),Z6164,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7158,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3323⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1797,Z6344,Z1797,Z1797⟩,⟨(R u113 Z2744 113),(R Z7287 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3645⟩,⟨⟨Z1048,(R (R Z5703 u48 48) u112 112),Z1048,Z1048⟩,⟨Z1981,(R Z6664 u116 116),Z1981,Z1981⟩,⟨Z2977,(R Z7657 u116 116),Z2977,Z2977⟩,Z3848⟩⟩,⟨⟨⟨Z282,(R Z4909 u76 76),Z282,Z282⟩,⟨Z1329,Z5939,Z1329,Z1329⟩,⟨Z2276,Z7015,Z2276,Z2276⟩,(R u94 Z3216 94)⟩,⟨⟨Z581,(R (R (R Z5084 u48 48) u86 86) u112 112),Z581,Z581⟩,⟨(R u94 Z1529 94),Z6212,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2530 113),Z7187,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3418⟩,⟨⟨(R u15 Z760 15),(R Z5492 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u98 (R u68 Z1848 68) 98),Z6472,(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨Z2790,Z7338,Z2790,Z2790⟩,Z3696⟩,⟨⟨Z1141,Z5763,Z1141,Z1141⟩,⟨Z2042,Z6696,Z2042,Z2042⟩,⟨(R Z3015 u106 106),(R Z7679 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4406 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5811 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2125,Z6908,Z2125,Z2125⟩,⟨Z3087,(R Z7823 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4964 u76 76),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1392,Z6088,Z1392,Z1392⟩,⟨Z2343,Z7040,Z2343,Z2343⟩,(R u127 Z3251 127)⟩,⟨⟨Z669,(R Z5318 u86 86),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6264,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,(R Z7231 u104 104),Z2594,Z2594⟩,Z3531⟩,⟨⟨(R (R (R Z913 u66 66) u84 84) u86 86),(R (R Z5581 u48 48) u112 112),(R (R (R Z913 u66 66) u84 84) u86 86),(R (R (R Z913 u66 66) u84 84) u86 86)⟩,⟨(R Z1919 u97 97),Z6596,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u127 Z2849 127),Z7429,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3745⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u84 84),(R (R Z4714 u48 48) u112 112),(R (R u68 (R Z190 u66 66) 68) u84 84),(R (R u68 (R Z190 u66 66) 68) u84 84)⟩,⟨Z1277,(R Z5838 u106 106),Z1277,Z1277⟩,⟨(R Z2160 u34 34),(R Z6929 u116 116),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R Z3123 u116 116),Z7844,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1408 20),Z6136,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2370 u48 48),(R Z7111 u104 104),(R Z2370 u48 48),(R Z2370 u48 48)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u94 Z717 94),(R Z5367 u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),Z6291,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106)⟩,⟨Z2668,Z7270,Z2668,Z2668⟩,Z3593⟩,⟨⟨(R u20 Z974 20),(R (R Z5643 u48 48) u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u98 Z1956 98),(R Z6632 u104 104),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2940 113),(R Z7571 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3813⟩⟩,⟨⟨⟨Z247,(R (R Z4864 u48 48) u112 112),Z247,Z247⟩,⟨Z1308,(R (R Z5863 u48 48) u112 112),Z1308,Z1308⟩,⟨Z2241,Z6977,Z2241,Z2241⟩,Z3194⟩,⟨⟨(R (R Z510 u66 66) u106 106),(R (R Z5040 u76 76) u106 106),(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,⟨(R Z1468 u30 30),Z6172,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7163,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3327⟩,⟨⟨(R u79 Z746 79),(R Z5405 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z6424 u104 104),Z1808,Z1808⟩,⟨Z2767,(R Z7291 u116 116),Z2767,Z2767⟩,Z3661⟩,⟨⟨(R Z1070 u86 86),Z5722,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2019,Z6672,Z2019,Z2019⟩,⟨Z2989,Z7662,Z2989,Z2989⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R Z4920 u76 76),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z1338,Z6036,Z1338,Z1338⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7021 u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3220⟩,⟨⟨(R Z589 u4 4),Z5112,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u94 Z1536 94),Z6220,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2536 113),Z7194,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3437⟩,⟨⟨(R u15 Z766 15),(R (R Z5517 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1873,Z6487,Z1873,Z1873⟩,⟨Z2800,Z7342,Z2800,Z2800⟩,Z3703⟩,⟨⟨(R Z1154 u24 24),(R (R Z5775 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2051 u48 48),(R Z6704 u116 116),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u63 Z3024 63),Z7684,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25634 ok25634)
