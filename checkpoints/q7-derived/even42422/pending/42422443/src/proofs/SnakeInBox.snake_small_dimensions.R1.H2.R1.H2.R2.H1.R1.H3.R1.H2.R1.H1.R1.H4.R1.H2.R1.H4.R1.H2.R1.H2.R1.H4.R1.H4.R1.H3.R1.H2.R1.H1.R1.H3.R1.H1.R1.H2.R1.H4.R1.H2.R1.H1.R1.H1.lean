import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s36151 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522845) (lf 828743699055116308) (lf 155653)) (node (lf 6509830173) (lf 981902379597906006) (lf 6509830173) (lf 6509830173)) (node (lf 138551150198940) (lf 9150539923744552026166) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852597349) (lf 14965932080) (lf 7852597349) (lf 7852597349))) (node (node (lf 92918464454789) (lf 3277139) (lf 882795691481890852) (lf 92918464454789)) (node (lf 57728185999369) (lf 8855391997673941401616) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241689613) (lf 111063492976714) (lf 6241689613) (lf 6241689613)) (node (lf 16040943823) (lf 945863680263340100) (lf 16040943823) (lf 16040943823))) (node (node (lf 720655664502898824) (lf 10939924496) (lf 9002956955159259398182) (lf 720655664502898824)) (node (lf 26941189333009) (lf 8264979100320919928860) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206611) (lf 990896930777956364) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872496543863466164280) (lf 7231790284410349322248) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627467) (lf 123158389325868) (lf 9002857882564526833714) (lf 12550627467)) (node (lf 9076653869361651826838) (lf 12214255660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 909817291058266148) (lf 6510321749) (lf 6510321749)) (node (lf 974943) (lf 6936741460621285212172) (lf 974943) (lf 974943)))) (node (node (node (lf 1597587) (lf 3162411) (lf 7305739396888977145876) (lf 1597587)) (node (lf 1368227) (lf 783705503086870544) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 138552290541646) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 909832140035276850) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3490145) (lf 9002839860469435924516) (lf 13624254603)) (node (lf 1044936279962452104) (lf 138546786959384) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7583965263) (lf 1004403881100640264) (lf 7583965263) (lf 7583965263)) (node (lf 7852679251) (lf 990900776048754758) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 116561319460888) (lf 7305757423382114566186) (lf 12013756563)) (node (lf 102816619585683) (lf 8855419025868775440412) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248672278) (lf 105013292957716) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956185273) (lf 765686706665242632) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914386186381) (lf 13087719478) (lf 7748515317645549535288) (lf 103914386186381)) (node (lf 3825541145) (lf 13825065004) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 1004400584578973734) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958079) (lf 6936804511016068513804) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 8117450179329202356244) (lf 13221568645)) (node (lf 100617059377319) (lf 8264898028930557345808) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736546106338197510) (lf 131956428636256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803241) (lf 1004411580903374904) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 702640716170477700) (lf 3277173) (lf 1044925280483409956) (lf 702640716170477700)) (node (lf 26941055131661) (lf 954876376337989656) (lf 26941055131661) (lf 26941055131661)) (node (lf 102157552558725185994768402) (lf 666609717040283660) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 115455096930384) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558232961156) (lf 927848736091652124) (lf 101160438923312) (lf 116558232961156)) (node (lf 7852154917) (lf 8264925063722461151272) (lf 7852154917) (lf 7852154917)) (node (lf 15034138836) (lf 909808494965243924) (lf 15034138836) (lf 15034138836)) (node (lf 16846250171) (lf 846751502105542664) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939724) (lf 1080966176089964602) (lf 9002893916859104002108) (lf 8117414157133615939724)) (node (lf 103916399648923) (lf 1135023662652096556) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 860285396771553322) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 7748515293456293724172) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 6936723459416915230756) (lf 11208302727)) (node (lf 57727112241189) (lf 7600842263873569800208) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 8265123246295321624660) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 909830485197799484) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892722831) (lf 3383707) (lf 6936804525309719674918) (lf 13892722831)) (node (lf 61026049810471) (lf 783712100156801052) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 860290892316508172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 1098999268176199772) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 107214061027372) (lf 1098986069003108400) (lf 31337759285257)) (node (lf 11437512781245968695334) (lf 8855392010868080934952) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 121510733373595) (lf 1004393987374891044) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719037) (lf 738667307924226060) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564833) (lf 16912769148) (lf 1044942872669454404) (lf 1564833)) (node (lf 8389107771) (lf 138550143057966) (lf 8389107771) (lf 8389107771)) (node (lf 876647) (lf 1098983323848310826) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 6567779561946705330196) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 945837291111579668) (lf 1138821)) (node (lf 270353) (lf 1117010368419266646) (lf 270353) (lf 270353)) (node (lf 1564859) (lf 131953878499386) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 127556167467056) (lf 7852564517) (lf 7852564517))) (node (node (lf 92368171745412) (lf 3424599) (lf 990882084149395492) (lf 92368171745412)) (node (lf 101716168335497) (lf 1116978477548142616) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 860264503768612872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 1044942878508122180) (lf 16040714415) (lf 16040714415))) (node (node (lf 87970662170760) (lf 1008895936393117712) (lf 882798990016774186) (lf 87970662170760)) (node (lf 3288703017) (lf 117658213859356) (lf 3288703017) (lf 3288703017)) (node (lf 16443482325) (lf 1044912086343999500) (lf 16443482325) (lf 16443482325)) (node (lf 16712130805) (lf 6272631650169745866760) (lf 16712130805) (lf 16712130805))) (node (node (lf 33537050976269) (lf 138549404860460) (lf 990889780731052082) (lf 33537050976269)) (node (lf 3825655849) (lf 981884780365135916) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057693) (lf 122606553006116) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 828739301008605196) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 8117396136133673811988) (lf 1409359877)) (node (lf 3020234789) (lf 1116971880478343184) (lf 3020234789) (lf 3020234789)) (node (lf 1663171) (lf 131955623329876) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 945860937054306354) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624369291) (lf 3195235) (lf 846766895268331556) (lf 13624369291)) (node (lf 58827026554891) (lf 954863182198259736) (lf 58827026554891) (lf 58827026554891)) (node (lf 62127843434513) (lf 1004410478170505224) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 111063492853834) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 123156241842200) (lf 8560136020396645777450) (lf 1220629)) (node (lf 1089973376620322978) (lf 819747494782402600) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14430134423) (lf 860288693830090772) (lf 14430134423) (lf 14430134423)) (node (lf 8389615731) (lf 846751500763267080) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914654638229) (lf 981891933365026870) (lf 891813886658396216) (lf 103914654638229)) (node (lf 12416630952) (lf 15033172012) (lf 12416630952) (lf 12416630952)) (node (lf 1008927827197329564) (lf 1004406082137194534) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067577) (lf 8117396131735627300876) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 7748542319452104507412) (lf 11074183301)) (node (lf 127005875314855) (lf 783705503087034384) (lf 127005875314855) (lf 127005875314855)) (node (lf 118211393151111) (lf 138555109113976) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355080093864) (lf 101161445752888) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 85771370446980) (lf 3408249) (lf 765703199339659302) (lf 85771370446980)) (node (lf 33538393350181) (lf 1080977167783411736) (lf 33538393350181) (lf 33538393350181)) (node (lf 120410953392339) (lf 1004392886252634124) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 127550328922192) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1677910023) (lf 1080971123422527516) (lf 882808885621522480) (lf 1677910023)) (node (lf 7852236857) (lf 7822239234749645635624) (lf 7852236857) (lf 7852236857)) (node (lf 16644833492) (lf 122605479264276) (lf 16644833492) (lf 16644833492)) (node (lf 14020102025499227619388) (lf 990866690986868744) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 270359) (lf 14228676692) (lf 9002920938456868274236) (lf 270359)) (node (lf 138001394393243) (lf 1008926169741606956) (lf 138001394393243) (lf 138001394393243)) (node (lf 12986944728738600452128) (lf 1004406082405629994) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162371) (lf 909804095912099852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 8560036937906308562980) (lf 11208417415)) (node (lf 31338833174537) (lf 8855220860888101011472) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053955576127045770) (lf 9298140915524447191126) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1966314) (lf 990895278490615868) (lf 1966314) (lf 1966314))) (node (node (lf 13892706439) (lf 1597475) (lf 9002839861568947552294) (lf 13892706439)) (node (lf 131403384971431) (lf 954848888547016732) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 882782499154460684) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 6051162634893771505672) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428900450345582600) (lf 107214866432044) (lf 1044946171204288560) (lf 10330428900450345582600)) (node (lf 101717107957911) (lf 8855446054063609479208) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 860285396368900132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549853) (lf 7231862344203410636812) (lf 16980549853) (lf 16980549853))) (node (node (lf 1564827) (lf 981897981551394894) (lf 9003002007648207601732) (lf 1564827)) (node (lf 68723570860061) (lf 8043735274921919152174) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 105015708942384) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 738671708118220820) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 6936777493816350752788) (lf 1138823)) (node (lf 15100813469) (lf 1117012567442522202) (lf 15100813469) (lf 15100813469)) (node (lf 1441184869865881632) (lf 8043744288718243676218) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 7047274567) (lf 1004403883919212594) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3391835) (lf 6936777502612443775012) (lf 1006739467)) (node (lf 128105521160357) (lf 95660598984728) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532717199) (lf 860277697908342792) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129454063665) (lf 1098986069003329604) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570207763) (lf 107214061027352) (lf 1098971775351783466) (lf 5570207763)) (node (lf 3288670225) (lf 136349911810076) (lf 3288670225) (lf 3288670225)) (node (lf 16443416725) (lf 1099000914021089292) (lf 16443416725) (lf 16443416725)) (node (lf 16712130745) (lf 6936714436824497684488) (lf 16712130745) (lf 16712130745))) (node (node (lf 85835946946058649289785356) (lf 13087653934) (lf 9003056040948131495986) (lf 85835946946058649289785356)) (node (lf 3825655833) (lf 1135007169977434156) (lf 3825655833) (lf 3825655833)) (node (lf 8389369885) (lf 990882084351082532) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 909804095509233676) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483134469) (lf 3440943) (lf 7305757411287486660628) (lf 2483134469)) (node (lf 92370051022980) (lf 85771570872336) (lf 92370051022980) (lf 92370051022980)) (node (lf 14228693186) (lf 123159664394326) (lf 14228693186) (lf 14228693186)) (node (lf 13282196226605860044900) (lf 1044940128856637490) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 24740152582155) (lf 3211625) (lf 7453367401470543560740) (lf 24740152582155)) (node (lf 129205167055019) (lf 13825064984) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192721) (lf 105012487913480) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 990902981514461258) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704458261) (lf 136352529055768) (lf 882803388063301680) (lf 5704458261)) (node (lf 4094107699) (lf 981877083783659560) (lf 4094107699) (lf 4094107699)) (node (lf 118211661586583) (lf 846758100181942292) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 990866690986606600) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719763613) (lf 13087752250) (lf 1044936275599687736) (lf 121508719763613)) (node (lf 136351858475176) (lf 954876376337989676) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232471708) (lf 91265841102886) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658034801) (lf 7305757406889440149516) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3440961) (lf 1098959680724140052) (lf 1105927)) (node (lf 8486322024707362447522) (lf 927820693310373904) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 8265105228598277226574) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958123) (lf 1004423675531460664) (lf 1958123) (lf 1958123))) (node (node (lf 3154255887) (lf 3539321) (lf 891803990382477350) (lf 3154255887)) (node (lf 11068316686594672508964) (lf 1117009263874179096) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 120410819158163) (lf 105012756086796) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028053) (lf 990907373118521426) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159251) (lf 107213658357800) (lf 990895278289027120) (lf 12282159251)) (node (lf 4093943829) (lf 116559507521576) (lf 4093943829) (lf 4093943829)) (node (lf 50033349713947) (lf 990873288258060308) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599029) (lf 666609713886167052) (lf 16980599029) (lf 16980599029))) (node (node (lf 221199) (lf 15033720928) (lf 9002956967253887303740) (lf 221199)) (node (lf 9224227824150620029098) (lf 1135039055815114796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821469) (lf 891817740988891178) (lf 17248821469) (lf 17248821469)) (node (lf 3285391) (lf 945832893065330700) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666164743) (lf 3359055) (lf 7231889378995314442276) (lf 22541666164743)) (node (lf 26940786647049) (lf 113259361976336) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241787979) (lf 9298167939321234718810) (lf 6241787979) (lf 6241787979)) (node (lf 7584211023) (lf 1099000917242314812) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175837705) (lf 756694357259911184) (lf 8560172046994641551398) (lf 26939175837705)) (node (lf 1071961176664260774) (lf 1116978477548273692) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045637) (lf 909804096918732812) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 6789032397843495747592) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107127819) (lf 113262784528428) (lf 134148203872304) (lf 6107127819)) (node (lf 135802102669463) (lf 927837185984806956) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321755) (lf 860290893927120932) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513900345000124) (lf 9002749775282748817420) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826967) (lf 963886881576763476) (lf 990902974870585418) (lf 1826967)) (node (lf 4094009373) (lf 113261912113206) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 107758515421232) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 747678905225494548) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 8560090972305744085012) (lf 1204363)) (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 1441222253261226016) (lf 119860592590926) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16577798375) (lf 882803389875388466) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033517067) (lf 3375457) (lf 9002812838871671652388) (lf 5033517067)) (node (lf 1044936279962468516) (lf 116553870049304) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1071978770998050958) (lf 122604673695752) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194345) (lf 108864469598278) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013707411) (lf 1335320) (lf 6936804527508742930474) (lf 12013707411)) (node (lf 91882494582086001678942224) (lf 8855392004271011168284) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134704470204565) (lf 747678908379611156) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114409) (lf 747672308155727880) (lf 16712114409) (lf 16712114409))) (node (node (lf 85837127663781805736230924) (lf 963877534318641198) (lf 8560136028093227171896) (lf 85837127663781805736230924)) (node (lf 466969) (lf 963872580610506796) (lf 466969) (lf 466969)) (node (lf 139103053766869) (lf 1098968476817285156) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023663) (lf 1098955282677366796) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 8560136008302017871892) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 6715371526736136437776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 123159932829786) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028456) (lf 1004406083345154104) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 3020136461) (lf 3375473) (lf 909817290051633188) (lf 3020136461)) (node (lf 1053944578863022218) (lf 15033171992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026216531) (lf 1044940126038065160) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 1044957722653294666) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 878297595318222876) (lf 846777889042399280) (lf 117108525670533)) (node (lf 4094058533) (lf 1134999473395957800) (lf 4094058533) (lf 4094058533)) (node (lf 16711868629) (lf 1004410478975811604) (lf 16711868629) (lf 16711868629)) (node (lf 16980598971) (lf 6936804508817045258248) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730829) (lf 963872585778118714) (lf 9003056044246666379320) (lf 121508719730829)) (node (lf 67623924949035) (lf 981901273039798316) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 1044957720237375526) (lf 778327) (lf 778327)) (node (lf 1056881) (lf 8560136003903971360780) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 9003056024455457079316) (lf 4764803079)) (node (lf 1384489) (lf 1080943082922672144) (lf 1384489) (lf 1384489)) (node (lf 5302214667) (lf 9150593980134220103758) (lf 5302214667) (lf 5302214667)) (node (lf 16040943819) (lf 882810542942093372) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 3416479) (lf 6789203551122010554406) (lf 5301985295)) (node (lf 1433647) (lf 1117015860944044056) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 801717705861644300) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 138554908754132) (lf 1099000918718709842) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 14429905047) (lf 954870334661230632) (lf 107757508788272) (lf 14429905047)) (node (lf 11363716799950966112276) (lf 136350717116456) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 104576584825607806998102042) (lf 1098983322371915796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980598973) (lf 666609716033650700) (lf 16980598973) (lf 16980598973))) (node (node (lf 10551960966120767406094) (lf 16107044931) (lf 7748542345840383574084) (lf 10551960966120767406094)) (node (lf 1548349) (lf 116559910174766) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 105014769614890) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 8117513225325939146764) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061023700435124228) (lf 3211601) (lf 8560054952304818077732) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 123154966773776) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241738765) (lf 105014769737770) (lf 6241738765) (lf 6241738765)) (node (lf 16175194347) (lf 909834883244310596) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907429036952849072140) (lf 783715955024183312) (lf 8560199068592405823526) (lf 82209907429036952849072140)) (node (lf 26941189365801) (lf 7822203199355556839452) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804051) (lf 122604942393356) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 6051198663690790535176) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 117660831105068) (lf 6936804531906789441586) (lf 12550643867)) (node (lf 135801968320663) (lf 1080959575597105196) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294557) (lf 1004410480049553444) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 747674509326467084) (lf 1056863) (lf 1056863))) (node (node (lf 1318945) (lf 1080980471888609364) (lf 8560280153176907939914) (lf 1318945)) (node (lf 8389107741) (lf 131953610063926) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 111057050353712) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 6936741465019331723284) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155655) (lf 3359007) (lf 846758097833033748) (lf 155655)) (node (lf 2214797329) (lf 1008923975214694486) (lf 2214797329) (lf 2214797329)) (node (lf 138551150198940) (lf 8265105215404137693238) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258181) (lf 115455096930352) (lf 7047258181) (lf 7047258181))) (node (node (lf 756683911430455428) (lf 3293523) (lf 909817289648767012) (lf 756683911430455428)) (node (lf 101716168335525) (lf 10469212184) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 115461539487826) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1004418178778546244) (lf 16040943791) (lf 16040943791))) (node (node (lf 720655664502898824) (lf 13087408144) (lf 9003056034351061729318) (lf 720655664502898824)) (node (lf 3288719377) (lf 9297996768450533867548) (lf 3288719377) (lf 3288719377)) (node (lf 121510330785941) (lf 990868890211549196) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259417144) (lf 7748299118475156291592) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698111115) (lf 131952334995500) (lf 9002893911361545863218) (lf 14698111115)) (node (lf 9076653868811560468630) (lf 927841584031383596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 1004413778584485924) (lf 68725987057749) (lf 68725987057749)) (node (lf 909407) (lf 7231889365801174908940) (lf 909407) (lf 909407)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7453313349478921994260) (lf 7158066364012550996100)) (node (lf 1400995) (lf 819734300642705424) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 117661971955796) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 909824987639660594) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3514795) (lf 7231970443788607258660) (lf 11476787339)) (node (lf 1400875) (lf 11677319192) (lf 1400875) (lf 1400875)) (node (lf 5436465169) (lf 1004406080123928584) (lf 5436465169) (lf 5436465169)) (node (lf 7852679219) (lf 1004423676470984774) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 117658683621400) (lf 7453331375972059414570) (lf 14161240211)) (node (lf 133603213631667) (lf 9298140883638609985564) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248573974) (lf 122605479002132) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018041) (lf 6936741458422261956616) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572230797) (lf 927848737836482614) (lf 8117450199120411656248) (lf 121506572230797)) (node (lf 8120639529) (lf 14227767340) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 860288695038050342) (lf 139103322218653) (lf 139103322218653)) (node (lf 1827007) (lf 7231952416195958210572) (lf 1827007) (lf 1827007)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 9002893894868871446548) (lf 10000375941)) (node (lf 96218610196615) (lf 8855193839290336739344) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736550504384708614) (lf 136354475212896) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136355549880550) (lf 909832140437930040) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 702640716170477700) (lf 3309941) (lf 1098968476817162276) (lf 702640716170477700)) (node (lf 33538124898341) (lf 963883575726948376) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438002440724053245970) (lf 1004384090159480844) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389599349) (lf 120959097602128) (lf 8389599349) (lf 8389599349))) (node (node (lf 954848892909928580) (lf 954870333855924252) (lf 990893079265738800) (lf 954848892909928580)) (node (lf 7852154901) (lf 8855220874082240544808) (lf 7852154901) (lf 7852154901)) (node (lf 136354475983060) (lf 1004413777510744084) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846119099) (lf 8560136001704948105224) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414155484147122316) (lf 1116994973108994106) (lf 909830484191166524) (lf 8117414155484147122316)) (node (lf 138001394393267) (lf 981902372551442476) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 860288695306485802) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 8117450174931155845132) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 7231871364596804927524) (lf 13355786375)) (node (lf 31339370061863) (lf 7822203192758487072784) (lf 31339370061863) (lf 31339370061863)) (node (lf 129206509461643) (lf 9150566961834990714964) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980517099) (lf 1004413780195098684) (lf 16980517099) (lf 16980517099))) (node (node (lf 11745222795) (lf 3408255) (lf 7231952430489609371686) (lf 11745222795)) (node (lf 11142328842871013457934) (lf 819740897712635932) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1744981) (lf 846753702135431180) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 1098999263142862940) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345598996) (lf 100066497314860) (lf 108857020432432) (lf 10330428900450345598996)) (node (lf 11437512781245968695318) (lf 9150539916047970631720) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138003407855819) (lf 860280998322323492) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050845) (lf 6567779557548658819084) (lf 17249050845) (lf 17249050845))) (node (node (lf 1826977) (lf 16913031292) (lf 1098986069003206724) (lf 1826977)) (node (lf 4094124077) (lf 7822347324439237607470) (lf 4094124077) (lf 4094124077)) (node (lf 942183) (lf 1099000916034355242) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 6789140490831622602772) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 990873288056373268) (lf 1204357)) (node (lf 6509830161) (lf 1135024766928781398) (lf 6509830161) (lf 6509830161)) (node (lf 1564855) (lf 138550948364346) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 134153237332016) (lf 6778560549) (lf 6778560549))) (node (node (lf 92368641532038) (lf 3490135) (lf 1044925280483147812) (lf 92368641532038)) (node (lf 128105521160359) (lf 92361929850904) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929432590) (lf 1004379691844468744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 1044942872669577284) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87970662154376) (lf 1080971122617221136) (lf 909820588183650346) (lf 87970662154376)) (node (lf 3288702993) (lf 119857237147676) (lf 3288702993) (lf 3288702993)) (node (lf 14832803989) (lf 1044957718492545036) (lf 14832803989) (lf 14832803989)) (node (lf 136905775554745) (lf 738665108900970504) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51129237020685) (lf 138551552344108) (lf 1098976173398556722) (lf 51129237020685)) (node (lf 3825655833) (lf 1008906378532012076) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 945860936114782244) (lf 8389369941) (lf 8389369941)) (node (lf 2105583) (lf 846753699786522636) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 8560117993903508357140) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 6198808649475800924176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 136353669906516) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1004418177570586674) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3309923) (lf 8117414159328276348964) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 1008906378532012056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7584096337) (lf 891817738707189768) (lf 7584096337) (lf 7584096337)) (node (lf 16443662547) (lf 111057050402890) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677893651) (lf 123158389325848) (lf 9002857878166480322602) (lf 1677893651)) (node (lf 1089971177395601554) (lf 837761893560320040) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16577650887) (lf 828743701672427540) (lf 16577650887) (lf 16577650887)) (node (lf 8389615723) (lf 882780298319101960) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506840682645) (lf 1116992774085738550) (lf 909828285167910968) (lf 121506840682645)) (node (lf 136351858475176) (lf 16107044908) (lf 136351858475176) (lf 136351858475176)) (node (lf 9298167940976811344028) (lf 1004410480183771174) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067569) (lf 8560117989505461846028) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 9002920916466635718676) (lf 13221666949)) (node (lf 100617059360903) (lf 819734300642869264) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575865442498) (lf 8043735292514105196622) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355549880488) (lf 945860937456959544) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 85771571798148) (lf 3424633) (lf 6936741474914936373286) (lf 85771571798148)) (node (lf 26941055082509) (lf 981901273039798296) (lf 26941055082509) (lf 26941055082509)) (node (lf 133605092925651) (lf 1004393985764278284) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028083) (lf 127558314950736) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3691192343) (lf 1116999920441557020) (lf 891816085010481200) (lf 3691192343)) (node (lf 3825508373) (lf 9150404808059149271080) (lf 3825508373) (lf 3825508373)) (node (lf 1794139) (lf 945860935041040404) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 1044909887320621064) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270351) (lf 14362632278) (lf 945859281344397372) (lf 270351)) (node (lf 138001260109995) (lf 1080987063388209196) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 882810541734133802) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 7748542315054057996300) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 765702099828031524) (lf 13355901063)) (node (lf 57728185999399) (lf 9150368766067990708240) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053962173196812426) (lf 9150593984532266614870) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2064618) (lf 1004423675799896124) (lf 2064618) (lf 2064618))) (node (node (lf 13892968591) (lf 107212047581200) (lf 7453331373773036159014) (lf 13892968591)) (node (lf 131403384971407) (lf 963856087935975452) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 1004410478438940684) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 6124949611188743929864) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1335340) (lf 115454224498736) (lf 1269787)) (node (lf 135802102669491) (lf 819750793317302316) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 1004400584444756004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549821) (lf 7453223273088327909388) (lf 16980549821) (lf 16980549821))) (node (node (lf 1826971) (lf 1008919577168183374) (lf 7748542346939895201862) (lf 1826971)) (node (lf 499757) (lf 8265096203806836424750) (lf 499757) (lf 499757)) (node (lf 106994141370981130044981282) (lf 122607894986800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 8117306064141126238228) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 7231925398996240449556) (lf 1204359)) (node (lf 15100813457) (lf 1135026965952036954) (lf 15100813457) (lf 15100813457)) (node (lf 1441222253529727024) (lf 9298167921729048674362) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 7047274535) (lf 860290894866645042) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885787659) (lf 3490139) (lf 7231925407792333471780) (lf 2885787659)) (node (lf 128104447385737) (lf 100059182366744) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532684431) (lf 1004392885984198664) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323209264) (lf 1099000917779185732) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 5570453523) (lf 100066497314840) (lf 6789203553321033809962) (lf 5570453523)) (node (lf 7583703081) (lf 138548935098396) (lf 7583703081) (lf 7583703081)) (node (lf 134705007206597) (lf 860277698713649172) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303956283625) (lf 738665111048454152) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280084) (lf 927837191689322542) (lf 7231970454783723536440) (lf 85837127663781805736280084)) (node (lf 8120639543) (lf 12482723884) (lf 8120639543) (lf 8120639543)) (node (lf 123709890978005) (lf 1004423674189283364) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056431) (lf 76971183046668) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 7453331363877431509012) (lf 4630618117)) (node (lf 11074289796) (lf 7822122127965194256400) (lf 11074289796) (lf 11074289796)) (node (lf 13222035588) (lf 131955757547606) (lf 13222035588) (lf 13222035588)) (node (lf 13282160193960349040680) (lf 1098983324385181746) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 24740957921293) (lf 3309929) (lf 882795692287361060) (lf 24740957921293)) (node (lf 837765199679471754) (lf 14227767320) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396716473473078771728) (lf 74773166686216) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315731) (lf 990902975072010314) (lf 16846315731) (lf 16846315731))) (node (node (lf 5704491029) (lf 138551552344088) (lf 97861903990832) (lf 5704491029)) (node (lf 3825623077) (lf 1008898681950535720) (lf 3825623077) (lf 3825623077)) (node (lf 135804116066455) (lf 1004406080929234964) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 1044909887320358920) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386137229) (lf 927843788759089210) (lf 1098979471933440056) (lf 103914386137229)) (node (lf 16644513960) (lf 1008919572671741996) (lf 16644513960) (lf 16644513960)) (node (lf 1826911) (lf 122606687223846) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 7453331359479384997900) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 8117513229723985657876) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 954842291477250064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 8265123242996786741326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056427) (lf 1044940129259290680) (lf 2056427) (lf 2056427))) (node (node (lf 5301739535) (lf 3187075) (lf 91264834207782) (lf 5301739535)) (node (lf 11068316686594672508940) (lf 981902372551442456) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 133604958691475) (lf 76972189679628) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135043461982863572) (lf 1044950569250971730) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429642899) (lf 783718705078321192) (lf 1044938474622779440) (lf 14429642899)) (node (lf 7852236837) (lf 119858042454056) (lf 7852236837) (lf 7852236837)) (node (lf 67626072629275) (lf 1004423673115541524) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245789) (lf 6789068428839538032652) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778267) (lf 15033983072) (lf 9003002003250161090620) (lf 778267)) (node (lf 9224227824150620029082) (lf 1135043453861691436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304993) (lf 1004411579963850794) (lf 15101304993) (lf 15101304993)) (node (lf 3293443) (lf 990868890010124300) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666164741) (lf 3408207) (lf 7305676355290286866468) (lf 22541666164741)) (node (lf 57727649128485) (lf 116557896908816) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436432397) (lf 105012488036360) (lf 5436432397) (lf 5436432397)) (node (lf 7584210991) (lf 891820491177246788) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361882121) (lf 878294295977984016) (lf 9002893904764476096550) (lf 44531361882121)) (node (lf 1071961176664260750) (lf 1134992876326191132) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 1004413776973873164) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 6936606350433440595976) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 116559171977260) (lf 990907372917112880) (lf 6107389979)) (node (lf 100617327796375) (lf 954858784151683116) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 1004406082002976804) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 6789149493632830849036) (lf 1056891) (lf 1056891))) (node (node (lf 1564815) (lf 981901280086278228) (lf 1044946171204337738) (lf 1564815)) (node (lf 8389107757) (lf 116560447045686) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 122608700391472) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 6936723450620822208532) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335435) (lf 3227943) (lf 9002812830075578630164) (lf 1335435)) (node (lf 352291) (lf 1135043458626453624) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 123159127523406) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 1004410480989077554) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3408225) (lf 6936804524210208047140) (lf 9597722763)) (node (lf 1044928033423917192) (lf 123151745122328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1071978770998018190) (lf 860285394489851912) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17248952553) (lf 108858027147334) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161191059) (lf 1597464) (lf 828755795293700138) (lf 14161191059)) (node (lf 1466419) (lf 8043744272225569259548) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1004393986301149204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641238713) (lf 6789149491433807593480) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86322065875085) (lf 1008901984982138926) (lf 9002857885863061717048) (lf 86322065875085)) (node (lf 991289) (lf 981886979388424236) (lf 991289) (lf 991289)) (node (lf 121510733455517) (lf 1099000915631702052) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023647) (lf 6789203536828359393292) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9002857866071852417044) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 92368640737296) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 47834057990151) (lf 131956025983066) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 882810542673657912) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 8117477209723059650596) (lf 80999653353768227677749252)) (node (lf 8633913991695749628042) (lf 16107044888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 1098983321566609416) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 1098989372571549770) (lf 2007157) (lf 2007157))) (node (node (lf 85771907383428) (lf 878301993364799516) (lf 882806686598234160) (lf 85771907383428)) (node (lf 4094058517) (lf 95668786282536) (lf 4094058517) (lf 4094058517)) (node (lf 16711950551) (lf 891817739512496148) (lf 16711950551) (lf 16711950551)) (node (lf 16846315739) (lf 7231952413996934955016) (lf 16846315739) (lf 16846315739))) (node (node (lf 6936696433977169445004) (lf 981886984287633466) (lf 7453367414664683094076) (lf 6936696433977169445004)) (node (lf 11585104750433446281242) (lf 1008922871206674476) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 778319) (lf 1098983323579875366) (lf 778319) (lf 778319)) (node (lf 1056865) (lf 9002857861673805905932) (lf 1056865) (lf 1056865)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 6272640672762163413028) (lf 4765048839)) (node (lf 26940786663461) (lf 1116971880478507024) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081278475) (lf 9298167932724164952142) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 882808887433527356) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 3506557) (lf 6936777503711955402790) (lf 9731956875)) (node (lf 26941189349415) (lf 1117024657037197336) (lf 26941189349415) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 1004400582834143244) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 138555110105300) (lf 1044956072647655516) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 963870385950048390) (lf 981877088682983464) (lf 945863679390810160) (lf 963870385950048390)) (node (lf 11363716799950965997588) (lf 138549740404776) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 121510733439179) (lf 1098959680724262932) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 9002677717688710758412) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319067) (lf 16107724912) (lf 8117477227315245695044) (lf 1319067)) (node (lf 499771) (lf 123156980039726) (lf 499771) (lf 499771)) (node (lf 876645) (lf 93464864358442) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 8560280119092047478796) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061028098481635332) (lf 3244369) (lf 801730896981262372) (lf 9740061028098481635332)) (node (lf 31339370061833) (lf 131951059927056) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241787973) (lf 105015306608690) (lf 6241787973) (lf 6241787973)) (node (lf 16175194343) (lf 1004413780731969604) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429036952849072136) (lf 878297594512916496) (lf 9002920926362240368678) (lf 82209907429036952849072136)) (node (lf 3288719405) (lf 8043564128240474112028) (lf 3288719405) (lf 3288719405)) (node (lf 14295916741) (lf 945860934504169484) (lf 14295916741) (lf 14295916741)) (node (lf 66528306077753) (lf 6567707497755597504520) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698127515) (lf 119857706909740) (lf 828760193340211250) (lf 14698127515)) (node (lf 7010591510958326464662) (lf 1116988373152940076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369947) (lf 891817740586237988) (lf 8389369947) (lf 8389369947)) (node (lf 1007735) (lf 8560036924712169029644) (lf 1007735) (lf 1007735))) (node (node (lf 2214830105) (lf 1117009266760155220) (lf 1098993765584617552) (lf 2214830105)) (node (lf 139100906021021) (lf 136351656640566) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 122609103093808) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 7453250299084138692628) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 882786895388868628) (lf 77978150488493595035746308)) (node (lf 270361) (lf 1008923977362178134) (lf 270361) (lf 270361)) (node (lf 138551150198940) (lf 116560715481146) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258149) (lf 122609640030256) (lf 7047258149) (lf 7047258149))) (node (node (lf 79174032212100) (lf 3342675) (lf 90165322580004) (lf 79174032212100)) (node (lf 92919941079177) (lf 1008892084880637976) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523139655) (lf 120959097626716) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 990899676537126980) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724123619464) (lf 954870333050617872) (lf 828755793683021866) (lf 79724123619464)) (node (lf 7583703087) (lf 113260167282716) (lf 7583703087) (lf 7583703087)) (node (lf 134704470319253) (lf 1004423672578670604) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710125199416) (lf 9002677715489687502856) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14698373275) (lf 136350381572140) (lf 9002902918560800620594) (lf 14698373275)) (node (lf 1515577) (lf 954863182198259756) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 105014366961700) (lf 8389402717) (lf 8389402717)) (node (lf 14093889000144529899614) (lf 765688907835981836) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 1089541) (lf 3326251) (lf 828743700665794580) (lf 1089541)) (node (lf 1466531) (lf 9663873040) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 119860995244116) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1004413779524010034) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3539297) (lf 7305757420083579682852) (lf 13624270987)) (node (lf 32438747504683) (lf 837769590141796376) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 882810539452432392) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 1098987173548294214) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 117660831105048) (lf 846770193803214890) (lf 14161436819)) (node (lf 133602945163411) (lf 9298167905236374257692) (lf 133602945163411) (lf 133602945163411)) (node (lf 14430134471) (lf 860285395295158292) (lf 14430134471) (lf 14430134471)) (node (lf 16712016057) (lf 801715503818473480) (lf 16712016057) (lf 16712016057))) (node (node (lf 121508719730843) (lf 954863187500105782) (lf 8560172056890246201400) (lf 121508719730843)) (node (lf 8120639513) (lf 14362001452) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 1004403883113906214) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445859000902036996286) (lf 7453313345080875483148) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 7748524305053594992660) (lf 11074117765)) (node (lf 127005338443943) (lf 9150341744470226436112) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768159698950) (lf 136355548954736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465768) (lf 1004413779926663224) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 79174300680324) (lf 3252619) (lf 9003001990056021557284) (lf 79174300680324)) (node (lf 24741897609229) (lf 981897974504865816) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020455122562727954) (lf 860277698176778252) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131093) (lf 120952655151184) (lf 8121131093) (lf 8121131093))) (node (node (lf 116558702747780) (lf 963877533110681628) (lf 1044936275599491120) (lf 116558702747780)) (node (lf 4094107685) (lf 9297942731852075089960) (lf 4094107685) (lf 4094107685)) (node (lf 16644751572) (lf 105013293219860) (lf 16644751572) (lf 16644751572)) (node (lf 2072701) (lf 7748515291257270468616) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615890572) (lf 13826023502) (lf 7748542341442337062972) (lf 8117414157133615890572)) (node (lf 103916399583387) (lf 1008923970718318636) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 860290894329774122) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 9002893890470824935436) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 7453232293481722200100) (lf 11208351879)) (node (lf 26940786663433) (lf 8043564121643404345360) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173398212802) (lf 8265123247394833252438) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16913400042) (lf 103360469008444) (lf 16913400042) (lf 16913400042))) (node (node (lf 13892706443) (lf 3506559) (lf 828753596270444582) (lf 13892706443)) (node (lf 11142328842871013425166) (lf 837755296490553372) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 51132995625029) (lf 1004406080392364044) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 1099005865245966440) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428896601853558792) (lf 107214597963820) (lf 111056043720752) (lf 10330428896601853558792)) (node (lf 11437512781245968597014) (lf 8265105207707556298792) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956933029675210) (lf 1004396186398179364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050813) (lf 6789140486433576091660) (lf 17249050813) (lf 17249050813))) (node (node (lf 1269911) (lf 954876383787122766) (lf 8117513256112264724548) (lf 1269911)) (node (lf 4094124061) (lf 8043708253324154880046) (lf 4094124061) (lf 4094124061)) (node (lf 843843) (lf 105015306240048) (lf 843843) (lf 843843)) (node (lf 3244301) (lf 6936714443421567451156) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1098959680723877908) (lf 1335429)) (node (lf 794657) (lf 1008926176385433690) (lf 794657) (lf 794657)) (node (lf 1564847) (lf 8043735281518988918842) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 134155384815664) (lf 1892455) (lf 1892455))) (node (node (lf 92368641532036) (lf 3539287) (lf 1098968476816900132) (lf 92368641532036)) (node (lf 128104447402121) (lf 11274616856) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532717255) (lf 860268901815189512) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 1044957722250641476) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 107212852920344) (lf 93463857463338) (lf 1204243)) (node (lf 7583703085) (lf 123155772080156) (lf 7583703085) (lf 7583703085)) (node (lf 16443416773) (lf 1098983321835044876) (lf 16443416773) (lf 16443416773)) (node (lf 16712130793) (lf 6567779555349635563528) (lf 16712130793) (lf 16712130793))) (node (node (lf 51131384569877) (lf 878301994572759086) (lf 9002956961756329164850) (lf 51131384569877)) (node (lf 8120639543) (lf 1080963973643681836) (lf 8120639543) (lf 8120639543)) (node (lf 6241820701) (lf 1004418176631062564) (lf 6241820701) (lf 6241820701)) (node (lf 2105567) (lf 882782497342357516) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 9002839851673342902292) (lf 4630585349)) (node (lf 11275640994) (lf 702640709660016656) (lf 11275640994) (lf 11275640994)) (node (lf 1613893) (lf 138552693194836) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 990896933328093234) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 8560136017098110894116) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 1080963973643681816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223377) (lf 1004411577682149384) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 122609103142986) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946361877) (lf 131954482479128) (lf 828760191729549360) (lf 1946361877)) (node (lf 1089973376418857106) (lf 11274649640) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14430036119) (lf 1004403881905946644) (lf 14430036119) (lf 14430036119)) (node (lf 8389615707) (lf 909801896485978120) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638221) (lf 1116999922186387510) (lf 8117477220718175928376) (lf 103914654638221)) (node (lf 16644513974) (lf 16643981356) (lf 16644513974) (lf 16644513974)) (node (lf 1135030266232520860) (lf 1004411579695415334) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 9002839847275296391180) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 945837291111841812) (lf 13221798021)) (node (lf 127005875364007) (lf 837748699420786704) (lf 127005875364007) (lf 127005875364007)) (node (lf 963883583311200390) (lf 8265096221399022469198) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 1004418177973239864) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3449251) (lf 828753594659766310) (lf 1171471)) (node (lf 33538393350157) (lf 1008922871206674456) (lf 33538393350157) (lf 33538393350157)) (node (lf 118211795902611) (lf 860280996711710732) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320661) (lf 134153237332048) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5838675991) (lf 1135014318951071772) (lf 909830483788398640) (lf 5838675991)) (node (lf 7852204069) (lf 102265856147496) (lf 7852204069) (lf 7852204069)) (node (lf 51133398278219) (lf 945837291984273428) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227422780) (lf 9002956938666584981512) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 778273) (lf 14362894422) (lf 990895278289190972) (lf 778273)) (node (lf 138001260109979) (lf 1117015860944044076) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095471648) (lf 882798991828877354) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195139) (lf 8117477196528920117260) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 6789167521225479897124) (lf 13356032135)) (node (lf 57727112241161) (lf 100065222246416) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 9298167937122211463254) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2064624) (lf 1044940129527726140) (lf 2064624) (lf 2064624))) (node (node (lf 7600842263877932630150) (lf 734172510832263184) (lf 7453367402570055188518) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 1008892084880769052) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 891817738975625228) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 6272523563778688778248) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 1597484) (lf 120952453726256) (lf 3959660571)) (node (lf 101717107859607) (lf 837765192095219756) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 860288694903832612) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 738667310071709708) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237135) (lf 1080977173353726030) (lf 8117477228414757322822) (lf 1237135)) (node (lf 499741) (lf 8855392014166615818286) (lf 499741) (lf 499741)) (node (lf 1925351) (lf 105015977410608) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 8560027921910960783380) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 801722102901522452) (lf 1335431)) (node (lf 123156108116112) (lf 1117015865977405536) (lf 123156108116112) (lf 123156108116112)) (node (lf 1441222253529727008) (lf 116562057658446) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 6912794663) (lf 1004406082942500914) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033271307) (lf 3539291) (lf 801730898994544676) (lf 5033271307)) (node (lf 128105521160329) (lf 360472) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071978770998051014) (lf 1004393985495842824) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323012656) (lf 909835982755938374) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10134659219) (lf 107214597963800) (lf 6936777505910978658346) (lf 10134659219)) (node (lf 62125695639569) (lf 7896134290838605381660) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330671253) (lf 1004392886789505044) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018101) (lf 8560027915313891016712) (lf 17249018101) (lf 17249018101))) (node (node (lf 85837127663781805736280076) (lf 927848737299611694) (lf 7453331383668640809016) (lf 85837127663781805736280076)) (node (lf 66524279136281) (lf 927843783054671916) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218715) (lf 1044940127917113380) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056415) (lf 990868890009862156) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 846758099175309332) (lf 2483200005)) (node (lf 1368103) (lf 756683905188560912) (lf 1368103) (lf 1368103)) (node (lf 116561454579844) (lf 136353804124246) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282196222757368004648) (lf 1099000916571226162) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1946296333) (lf 3342697) (lf 8560172045895129923620) (lf 1946296333)) (node (lf 1053944579064422562) (lf 14362001432) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1728595) (lf 1004418174752014344) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1004423676739420234) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980732527781374738436) (lf 89620667007004) (lf 990889780730806320) (lf 83418980732527781374738436)) (node (lf 3825623061) (lf 1080956277062205480) (lf 3825623061) (lf 3825623061)) (node (lf 9076798001593970114710) (lf 882810540257738772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 1098953083654111240) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 927848738104918074) (lf 9002956965054864048184) (lf 121506572181645)) (node (lf 1531963) (lf 1080977167783411756) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1004418176765280294) (lf 794719) (lf 794719)) (node (lf 1056889) (lf 846753701128798220) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 9002956945263654748180) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 981863889644126224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 9150566958536455831630) (lf 6107553867) (lf 6107553867)) (node (lf 1925323) (lf 1098983324787834936) (lf 1925323) (lf 1925323))) (node (node (lf 5301723147) (lf 3219847) (lf 1044926379994775590) (lf 5301723147)) (node (lf 11068316684945203691532) (lf 1008923970718318616) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 133605361377491) (lf 122604942131212) (lf 133605361377491) (lf 133605361377491)) (node (lf 138555110105330) (lf 1098993770618060882) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12282159239) (lf 837761900606865448) (lf 1098981670956531760) (lf 12282159239)) (node (lf 7852236821) (lf 123156577386536) (lf 7852236821) (lf 7852236821)) (node (lf 104576584825608357357961242) (lf 1044940126843371540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 6936642381429482881036) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778263) (lf 16107044899) (lf 7453376426261984362564) (lf 778263)) (node (lf 9224227824150619963546) (lf 8264961095818015064110) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821409) (lf 909820589593149482) (lf 17248821409) (lf 17248821409)) (node (lf 3350935) (lf 1044912086343876620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3490127) (lf 7453250307880231714852) (lf 22541666230281)) (node (lf 31338833158153) (lf 117657408552976) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241738821) (lf 105012756471820) (lf 6241738821) (lf 6241738821)) (node (lf 7449960527) (lf 891820484734795844) (lf 7449960527) (lf 7449960527))) (node (node (lf 44533509398541) (lf 89619861700624) (lf 8560181054193896308774) (lf 44533509398541)) (node (lf 1071961176664227982) (lf 95667980976156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045589) (lf 105012756348940) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 8117197971152999383048) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 116561319460908) (lf 1098993765584617520) (lf 10537361555)) (node (lf 135801968418983) (lf 981880382318559276) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 882810541331480612) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 6936723446222775697420) (lf 1056887) (lf 1056887))) (node (node (lf 1826959) (lf 1008922875703066708) (lf 1098989367538090058) (lf 1826959)) (node (lf 8389107741) (lf 117659958689846) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 108864469516336) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 9002758786880050085908) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597579) (lf 3309863) (lf 6936804515414115024916) (lf 1597579)) (node (lf 417827) (lf 756683904919994384) (lf 417827) (lf 417827)) (node (lf 565315) (lf 131955220676686) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 891817741525762098) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 3440993) (lf 828752496758816804) (lf 10403029131)) (node (lf 8560118005452542083208) (lf 131948911886360) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092016033906830) (lf 1004400582565707784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541480) (lf 122608834707526) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013723795) (lf 113262784528408) (lf 9002839863767970807850) (lf 12013723795)) (node (lf 3959873587) (lf 8265105201110486532124) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 860280997248581652) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 747672310303211528) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914386186389) (lf 1008913530592428078) (lf 7453367412465659838520) (lf 103914386186389)) (node (lf 3825541145) (lf 1008908577555300396) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766813) (lf 1004396186532397094) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 6936777489418304241676) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 7453367392674450538516) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 7600815242275805528080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504854511682) (lf 136354072559706) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789404841) (lf 1004410481391730744) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 86321394720907) (lf 3506545) (lf 8560199067492894195748) (lf 86321394720907)) (node (lf 26941055131685) (lf 16643981336) (lf 26941055131685) (lf 26941055131685)) (node (lf 63227757748243) (lf 1099000913752653832) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867123) (lf 1098989367538212938) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 954848892909928580) (lf 837759151358033948) (lf 891813885987192880) (lf 954848892909928580)) (node (lf 7852236851) (lf 7600842277067709333544) (lf 7852236851) (lf 7852236851)) (node (lf 16711950549) (lf 1004411578487455764) (lf 16711950549) (lf 16711950549)) (node (lf 16846315707) (lf 828737103596027912) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117288054694580748428) (lf 981891933633462330) (lf 882808886426894396) (lf 8117288054694580748428)) (node (lf 11585104750433446215706) (lf 1080980466318344236) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1843423) (lf 1099000915765919782) (lf 1843423) (lf 1843423)) (node (lf 17249050873) (lf 7453367388276404027404) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 747687701318516772) (lf 9597689991)) (node (lf 31338833174565) (lf 1134986279256424464) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 8265105231896812109908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 1004410481660166204) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956871) (lf 3539325) (lf 8560090982201348735014) (lf 9731956871)) (node (lf 61026184060971) (lf 92369446043676) (lf 61026184060971) (lf 61026184060971)) (node (lf 8929188018558074372242) (lf 860288693293219852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 1044956066809110620) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 1134999476013858856) (lf 990899676335603760) (lf 13745439023113)) (node (lf 1499191) (lf 8265069178910537269288) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 1099000914557960212) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050869) (lf 6125057699778824273932) (lf 17249050869) (lf 17249050869))) (node (node (lf 1319063) (lf 16644333688) (lf 9002920942854914785348) (lf 1319063)) (node (lf 4094124077) (lf 131953073193006) (lf 4094124077) (lf 4094124077)) (node (lf 942181) (lf 990885382885965866) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 9003001976861882023948) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740061028098951421956) (lf 3162451) (lf 828752495148138532) (lf 9740061028098951421956)) (node (lf 57728186064937) (lf 136349106503696) (lf 57728186064937) (lf 57728186064937)) (node (lf 5436383245) (lf 105015977697340) (lf 5436383245) (lf 5436383245)) (node (lf 16175194319) (lf 107758515519556) (lf 16175194319) (lf 16175194319))) (node (node (lf 79724190736521) (lf 878301992559493136) (lf 990883183661285414) (lf 79724190736521)) (node (lf 26941189365777) (lf 8264925057125391384604) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443416787) (lf 945832893937762316) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445950943288) (lf 6789068426640514777096) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627475) (lf 119859854393388) (lf 9002839868166017318962) (lf 12550627475)) (node (lf 9076653869361651925158) (lf 1135002771930857516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 1004411579561197604) (lf 6241869853) (lf 6241869853)) (node (lf 1007711) (lf 765688905688498188) (lf 1007711) (lf 1007711))) (node (node (lf 2214830097) (lf 1117009268907638868) (lf 1098999263142838352) (lf 2214830097)) (node (lf 12685099164) (lf 7896134305132256542774) (lf 12685099164) (lf 12685099164)) (node (lf 1990819) (lf 12818448432) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 9002776801278559600660) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 1106053) (lf 3440927) (lf 81369229557780) (lf 1106053)) (node (lf 6509830169) (lf 1080981571400237142) (lf 6509830169) (lf 6509830169)) (node (lf 16912982172) (lf 117660227125306) (lf 16912982172) (lf 16912982172)) (node (lf 7852564549) (lf 120952655151152) (lf 7852564549) (lf 7852564549))) (node (node (lf 756683911430455428) (lf 3359063) (lf 945846087204601892) (lf 756683911430455428)) (node (lf 128104447402149) (lf 1080949679992307736) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028331806791) (lf 127556167467103) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 1004423676336767044) (lf 16040911023) (lf 16040911023))) (node (node (lf 87970662170764) (lf 981891930814890000) (lf 846770192460939306) (lf 87970662170764)) (node (lf 62125695688721) (lf 116558702215196) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832804037) (lf 1044940126306500620) (lf 14832804037) (lf 14832804037)) (node (lf 136905775554793) (lf 6125057697579801018376) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 136352529055788) (lf 9002920932959310135346) (lf 1286173)) (node (lf 466999) (lf 963870381587218476) (lf 466999) (lf 466999)) (node (lf 6510321693) (lf 90166329475108) (lf 6510321693) (lf 6510321693)) (node (lf 2105595) (lf 801717702841729036) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3375405) (lf 7748461254658811691028) (lf 872488965)) (node (lf 1351717) (lf 1008885487810838544) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 123159530176596) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 97862910869554) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3162467) (lf 7453331372673524531236) (lf 11476885643)) (node (lf 58827831894059) (lf 12214255640) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412305) (lf 882780300131205128) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 1099000917913403462) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 119859854393368) (lf 8117414162626811232298) (lf 7748434236364146507923)) (node (lf 837769598262853778) (lf 783718697226567720) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577650899) (lf 1004400583371014164) (lf 16577650899) (lf 16577650899)) (node (lf 9445854497302812360888) (lf 828737101985349640) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521223348365) (lf 954870335600754742) (lf 9002893914660080746552) (lf 88521223348365)) (node (lf 136901614297257) (lf 14630469676) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232520916) (lf 860290894061338662) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105473) (lf 828739302619283468) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 9002902902068126203924) (lf 13221601413)) (node (lf 100616656707719) (lf 9297915697060171284496) (lf 100616656707719) (lf 100616656707719)) (node (lf 127008023109831) (lf 138554572243056) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033582760) (lf 105015709139000) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 85771571798154) (lf 3375481) (lf 9003056033251550101540) (lf 85771571798154)) (node (lf 33538124898317) (lf 1008919572671741976) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020456222074355730) (lf 738667311078342668) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566549) (lf 122610311200848) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 981891931620196380) (lf 1098979471933243440) (lf 1237015)) (node (lf 4094107669) (lf 100066832859176) (lf 4094107669) (lf 4094107669)) (node (lf 16644833494) (lf 81370236452884) (lf 16644833494) (lf 16644833494)) (node (lf 14020102025499227619420) (lf 9002893888271801679880) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270363) (lf 14228414548) (lf 8117477222917199183932) (lf 270363)) (node (lf 138001394393259) (lf 1080981565829988396) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695248) (lf 846770194809847850) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17248952545) (lf 9002902897670079692812) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 747687703466000420) (lf 13355835527)) (node (lf 57727649128487) (lf 8264925050528321617936) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982089117834) (lf 9150566962934502342742) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16913400042) (lf 1004418178241675324) (lf 16913400042) (lf 16913400042))) (node (node (lf 11745222791) (lf 3539327) (lf 8560118003799113007142) (lf 11745222791)) (node (lf 96218744414351) (lf 10469343260) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 882810539720867852) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345598984) (lf 102265520603180) (lf 990902974870536240) (lf 10330428900450345598984)) (node (lf 101717107957927) (lf 8855419032465845207080) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 105014366699556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 6936714439023520940044) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269903) (lf 963883583041880142) (lf 9002956971651933814852) (lf 1269903)) (node (lf 33539064438813) (lf 8265069182209072152622) (lf 33539064438813) (lf 33539064438813)) (node (lf 843811) (lf 122607492284464) (lf 843811) (lf 843811)) (node (lf 3293453) (lf 7231862348601457147924) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 6789203541226405904404) (lf 1597573)) (node (lf 10805813393) (lf 1080983770423492698) (lf 10805813393) (lf 10805813393)) (node (lf 4094107697) (lf 8265096210403906191418) (lf 4094107697) (lf 4094107697)) (node (lf 7986815079) (lf 860288695843356722) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 3359067) (lf 6789203550022498926628) (lf 1138699)) (node (lf 101716168319113) (lf 1116985074618007576) (lf 101716168319113) (lf 101716168319113)) (node (lf 113813078204559) (lf 1004384089891045384) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913489) (lf 1098986074036666436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 10939105304) (lf 1044928579018031146) (lf 3422724115)) (node (lf 62125695672337) (lf 131951865233436) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295802005) (lf 1098955282677751820) (lf 14295802005) (lf 14295802005)) (node (lf 136905775456441) (lf 6789140484234552836104) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51131384569869) (lf 11678277678) (lf 9003001997752602951730) (lf 51131384569869)) (node (lf 3825655849) (lf 1116992771199516716) (lf 3825655849) (lf 3825655849)) (node (lf 68725718556701) (lf 990896932388569124) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 891789696731316236) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3408175) (lf 7231970434992514236436) (lf 1409392645)) (node (lf 92370051022980) (lf 6420169578360718196752) (lf 92370051022980) (lf 92370051022980)) (node (lf 11953940565910645915652) (lf 119861129461846) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 1004423675128807474) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3178857) (lf 9002857874867945439268) (lf 1155085)) (node (lf 102816082649227) (lf 1116992771199516696) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965201) (lf 1004413776705437704) (lf 7583965201) (lf 7583965201)) (node (lf 16577880275) (lf 945866978798223434) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 136350381572120) (lf 846774590507466800) (lf 46731190542357)) (node (lf 8929061901273685835922) (lf 954855485616783400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650839) (lf 860290892853379092) (lf 16577650839) (lf 16577650839)) (node (lf 8389615675) (lf 74772159791112) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682637) (lf 1135014320695902262) (lf 990893079265935416) (lf 121506840682637)) (node (lf 136351858475176) (lf 16912449580) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135028616763703452) (lf 1004413778718703654) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056893) (lf 7231970430594467725324) (lf 1056893) (lf 1056893)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 990873288056635412) (lf 7231862348606289805445)) (node (lf 6715398561535624495238) (lf 9664036880) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035941177349128326) (lf 8043744299713359953998) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181262891) (lf 990896933730746424) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973579) (lf 3506553) (lf 846767993437683750) (lf 1140973579)) (node (lf 33538124849165) (lf 1080980466318344216) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605361361107) (lf 765688908842614796) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576213) (lf 134148203995216) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838921751) (lf 92369915838504) (lf 103359462211632) (lf 5838921751)) (node (lf 7852204053) (lf 113260972589096) (lf 7852204053) (lf 7852204053)) (node (lf 51133398278171) (lf 1004418175557320724) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025498824769596) (lf 6051198665889813790732) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 221207) (lf 14631329882) (lf 1098981670956695612) (lf 221207)) (node (lf 7010609527555859234970) (lf 1135030259721961516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450596896) (lf 1004410480452206634) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3219847) (lf 9002920912068589207564) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3342667) (lf 6936741473815424745508) (lf 1122313)) (node (lf 31339370061861) (lf 9150404794865009737744) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436432453) (lf 9150593986731289870426) (lf 5436432453) (lf 5436432453)) (node (lf 1957999) (lf 1098983325056270396) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 878287698908119056) (lf 882796791798988838) (lf 1187857)) (node (lf 855780147877691534) (lf 1080949679992438812) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 1004411577950584844) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 630578717843881992) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 113260637044780) (lf 127550328799280) (lf 6107144219)) (node (lf 135802102669479) (lf 11677319212) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1004403882979688484) (lf 1810525) (lf 1810525)) (node (lf 16980353213) (lf 8560027917512914272268) (lf 16980353213) (lf 16980353213))) (node (node (lf 1564823) (lf 1135020368882270286) (lf 945866977925791818) (lf 1564823)) (node (lf 1024061) (lf 8265123225404600696878) (lf 1024061) (lf 1024061)) (node (lf 1990887) (lf 107764957872176) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 9002749779680795328532) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 7748434233061047418900) (lf 1597575)) (node (lf 303139) (lf 1135030262339436640) (lf 303139) (lf 303139)) (node (lf 1441222253529661472) (lf 117661569302606) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16040927463) (lf 882810542271004722) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3318163) (lf 8560090981101837107236) (lf 2885804043)) (node (lf 828755251310133384) (lf 113254932512792) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 999912930287337614) (lf 105012487651336) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991730552880) (lf 1004413780866187334) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403094675) (lf 107214866432024) (lf 9002812842170206535722) (lf 10403094675)) (node (lf 7583703057) (lf 8043708243428550230044) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206549) (lf 860278798225293332) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956283577) (lf 9002749773083725561864) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663780156267462668) (lf 954870335063883822) (lf 846777890384609336) (lf 85837127663780156267462668)) (node (lf 466985) (lf 954865381221548076) (lf 466985) (lf 466985)) (node (lf 123709890977949) (lf 1098983323445657636) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056383) (lf 1044912086343614476) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 8117414150532183326740) (lf 4630683653)) (node (lf 30239724216359) (lf 6420223621556246741008) (lf 30239724216359) (lf 30239724216359)) (node (lf 116561454579844) (lf 138552827412566) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282196226605860044840) (lf 860290895269298232) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 3020038157) (lf 3285391) (lf 9002893903664964468772) (lf 3020038157)) (node (lf 1053937981793255562) (lf 14630469656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033618231379) (lf 1004423672310235144) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 1044946171204460618) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 107212853051420) (lf 1098976173398310960) (lf 117108525670547)) (node (lf 7852204083) (lf 1116985074618040360) (lf 7852204083) (lf 7852204083)) (node (lf 15101255893) (lf 882786897200971796) (lf 15101255893) (lf 15101255893)) (node (lf 16980599003) (lf 9002812823478508863496) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730837) (lf 954870335869190202) (lf 9003002001051137835064) (lf 121508719730837)) (node (lf 33539064487979) (lf 1135020364117164076) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1004423674323501094) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 8117414146134136815628) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 9003001981259928535060) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 1008885487811002384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7181295691) (lf 8855446074954330406990) (lf 7181295691) (lf 7181295691)) (node (lf 1925291) (lf 1099000916973879352) (lf 1925291) (lf 1925291))) (node (node (lf 5301723143) (lf 3391869) (lf 1098969576328527910) (lf 5301723143)) (node (lf 11068316686594672459788) (lf 1080987063388209176) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 133605092909203) (lf 860285394758287372) (lf 133605092909203) (lf 133605092909203)) (node (lf 136355885498580) (lf 1098993765584724050) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 14429642887) (lf 13087604776) (lf 909834881834975280) (lf 14429642887)) (node (lf 7852040213) (lf 131952670539816) (lf 7852040213) (lf 7852040213)) (node (lf 104576584825608357357895706) (lf 1044916484390510612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599005) (lf 7231790286609372577804) (lf 16980599005) (lf 16980599005))) (node (node (lf 778255) (lf 16107462768) (lf 909834882237677636) (lf 778255)) (node (lf 9224227823600260169882) (lf 8264979110216524578862) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 1004413778987139114) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178761) (lf 1098955282677628940) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79790579942186610048679940) (lf 3178833) (lf 765702101975515172) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 119856431841296) (lf 57728185999397) (lf 57728185999397)) (node (lf 5033730061) (lf 105013293342740) (lf 5033730061) (lf 5033730061)) (node (lf 7449731119) (lf 1004411581708681284) (lf 7449731119) (lf 7449731119))) (node (node (lf 44533509398537) (lf 107212047745040) (lf 909818389563260966) (lf 44533509398537)) (node (lf 8781505959233624260750) (lf 7600842270470639566876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 76972189941772) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 8559919828922833928200) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 117658683621420) (lf 1098999263142838320) (lf 10537361547)) (node (lf 135801968418967) (lf 1008901980485435436) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241869909) (lf 882795693293994020) (lf 6241869909) (lf 6241869909)) (node (lf 1056879) (lf 7231871351402665394188) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 1008922877850550356) (lf 8117513259410799607882) (lf 8191210140627507527822)) (node (lf 4094009373) (lf 123157516910646) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 122608834625584) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 765693303735009300) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335443) (lf 3326247) (lf 7231952420594004721684) (lf 1335443)) (node (lf 1351843) (lf 79167790186512) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 136353267253326) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1004411580500721714) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3473761) (lf 8560118002699601379364) (lf 11476770955)) (node (lf 1044936279962468488) (lf 136347495268376) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510223439) (lf 860288693024784392) (lf 6510223439) (lf 6510223439)) (node (lf 1990771) (lf 1004418178912763974) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 116559171977240) (lf 7231970447087142141994) (lf 14161207443)) (node (lf 3959840787) (lf 8265123215508996046876) (lf 3959840787) (lf 3959840787)) (node (lf 65426781003847) (lf 1004396185324437524) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018089) (lf 8560036922513145774088) (lf 17249018089) (lf 17249018089))) (node (node (lf 121506572230805) (lf 1080971124630487086) (lf 882806687403638840) (lf 121506572230805)) (node (lf 8120639513) (lf 1135009369000722476) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218709) (lf 860285396503117862) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958111) (lf 9002812825677532119052) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074084997) (lf 3506487) (lf 7748515297854340235284) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 7895963147455695224848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027664488512300269574) (lf 138553095848026) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835915945) (lf 891817741928415288) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 86321394720901) (lf 3539313) (lf 990882084149657636) (lf 86321394720901)) (node (lf 33538393350187) (lf 16912449560) (lf 33538393350187) (lf 33538393350187)) (node (lf 102158438020456222141603906) (lf 860268902083624972) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306159701) (lf 1099000918181838922) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 116558702747794) (lf 13087506460) (lf 909828284765110320) (lf 116558702747794)) (node (lf 3422855189) (lf 7822203205952626606120) (lf 3422855189) (lf 3422855189)) (node (lf 136354475983060) (lf 909832138022010900) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846250203) (lf 8560117987306438590472) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615939732) (lf 1008908582051905594) (lf 8117450201319434911804) (lf 8117414157133615939732)) (node (lf 103916399648939) (lf 1117009263874179116) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 105014769352746) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 882782498147827724) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 6789149506826970382372) (lf 10134560903)) (node (lf 22542605918217) (lf 95667175669776) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 9150548947436481200212) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 1004411581171810364) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745239183) (lf 3359103) (lf 9002812839971183280166) (lf 11745239183)) (node (lf 25841409253391) (lf 8264898035527627112476) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206032956583854226) (lf 1004403881369075724) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 1044957723861254236) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 95668450738220) (lf 1044942872669356080) (lf 18143619751945)) (node (lf 31339772796967) (lf 8855364989270316662824) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 860278799299035172) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 6272631652368769122316) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319055) (lf 16644595832) (lf 990899676335702084) (lf 1319055)) (node (lf 4094124061) (lf 136351119769646) (lf 4094124061) (lf 4094124061)) (node (lf 827459) (lf 1044940128319766570) (lf 827459) (lf 827459)) (node (lf 3293449) (lf 738671705970737172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454791) (lf 3195219) (lf 846766893926055972) (lf 92918464454791)) (node (lf 57727649128457) (lf 138548129792016) (lf 57727649128457) (lf 57727649128457)) (node (lf 6241787917) (lf 107764958093380) (lf 6241787917) (lf 6241787917)) (node (lf 16175194287) (lf 122608700489796) (lf 16175194287) (lf 16175194287))) (node (node (lf 88520417976457) (lf 837759150552727568) (lf 1044926379995037734) (lf 88520417976457)) (node (lf 3288719401) (lf 102265050841116) (lf 3288719401) (lf 3288719401)) (node (lf 14295916693) (lf 1004418175020449804) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710259515448) (lf 6936642379230459625480) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698111123) (lf 123156241842220) (lf 846774591849726002) (lf 14698111123)) (node (lf 9076653869361651925142) (lf 837769590141796396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 909832139095752740) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 6789167508031340363788) (lf 974959) (lf 974959))) (node (node (lf 270365) (lf 1135023667417153620) (lf 9003002015344788996178) (lf 270365)) (node (lf 16912982202) (lf 8265096208204882935862) (lf 16912982202) (lf 16912982202)) (node (lf 1089999768120737954) (lf 6375997488) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3490077) (lf 801722100888240148) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p36151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x114621384508a6b170429a437b88160dea1bfc40b06fd0cbe112832e86530894194432d844a0cb215dc2230575113e213844e8897109c225444d884e1132234c42908d111ae214846a89bf10ac26f456d8b7e15b22b4c5bf0ad1159e2df85668ad716fc2b55221885248822ebc5bd0bad114e2138452a5e310ac97852d584464b5293dc22524f5497e205925ea66f011c219524984424922440c04b11014cd633f869ca66704240328252a663058c997c89d0feb23343fa42f3849e095431082f2a65b046c0a14805900a0762995c037085d4ca6025813a9117228c445483d919a20f2118c24f000e08c2461c86111854c9e285808ca64b189430e8726a647198c2ff5321830604fa176c7a505da07da229c06d0c4e114a98fc0e701c6008a217c41d085d4c7600780caa63717c400b8252a63316d43dd85caa5cf402c8a881891f292d1e9738a8d07222d1a973c3a125cd4c5e39b859d0ee1137621584dca62b103406f9250a62700fc065531183fe0f7c0b68192a61f13bc8f2480190b2200297ec20d25f94c360b98731096e1552985c73907a1173e2da85ce886b010421a53098c3a1922983c67b0cf217fa982c89d119723344654083807a020a8ffd05723d213b48ff44dd8d6e1372981cd5d1db213b474951d1a076474427691c0a603458480684ed22e9137609284dca5ff1efc94092ef0bfd4bf62da87bb0b964a2420b52fb885219842ff43d388120f4a412c84b104910de0268436a5f3046c26f52f7a5de4bca97ac5c10b7a150a979c06104a94bc62df85c109b14bbe31286210f494bb6215811b09b94bae39c83d2a5031efc94052e988561372973c38f154d4b9630880590c6a01ec971c8b30fbf225c3ef52e1807a022296fc38102aa022296ec4270c36113a7e3cfc71f9e12147eb52db8442187412843d588120f5296cc4090e720f5296bc17903814b5633080ab05714b4e3d486c30e950bd620682f4a5a3180c31a52cf85e24b3634386830bfd0ab610d809305594b2e301842ea3b711fc23e847323b54b269648f2701e63e22964c0f501ee3bc2963c04902754b1620486a90d5a0f5a119c21f0465218644b88608467011411952c38ed61b52960c76d257f142436d47f190961fc295ec04d019548ae313922aa57704cc0c952b98c3a4a5224cc5bd01c2126295bc0df020d4ad63d78414a5674a543de87a4a563109c2e185c108a54a4e10992928e431c3c39087a48217026415541058216077c08252af843e012411852ad81c2040a955c5ff0d961992954c12509c14a9e3ec885ca54b0d9c9154325804648c4192837ea547011406552a18142119a94fc17b02ee119a94ec5c12466008c0ba81f6a5372134416c8e110594a660f081f302054a5e44d87fb91b21fea94ac7350e6617fa949c0df021108be84290d304be3cba065c21f045d031e06380090195094e1108252a5230284234522b844248aa922c5c301d64912947c0a108d54a3639d84cf0ad14a2e32a8668a5132154450c8a311414a1e1c79285841a10621ddc73102e60eea941c4090e824a0633c87a4a4ff16fc20487430f4949f63688770a4f71adc092832a838b1a9c2ff86e70dad070e0e181db038949e630a805b088549de12f9275845649ce03c880f0fb323543ec52718e721e92937c1b9019149b613c822aa4d71f2c42d526984e60af41155267836e16ba932c3c503ed498e0d6926181fe030292fc6f502b20dfa92ec69b0d321e9292dc20103b2172c40188e111311fbe45b87eea4b31c1c38987a4a4af059c38192558fee228c467525383be077417a87990701494633f82f4828b052c37083650e0620ec47088c6827f1cdc2b4408d828a002c09f408b811a001c045524f8c864936386924b8e3e1e9291fc429247d492630e828b06da01a412a5247822a04ea91fc661015611a208bc74107a1045608b811503ed205e91f8816a48b1a2424c5243881a0bca912c5c30d121272434c2252449207e2e184988fab1f5440f4865912e21a23e5c7cb10c94906432923f91a622ba440c425247d208646988208fa31f4444048b18c2211023e7c7cf1161219e3e788669033235440c523f8a3210d2177c40d05dd208e40c88d5104548f6287923b884a10d291cc8d3102d10ce2128432a46f087c1195235913e1fa645d87e8a467054c0ab8022a46305540a88022a45f1cdc0bd8568a45b034418180faa45701b412a522982320caa913c07f0102008a5a5c39b070e0e5c5a54aaf87360e1c1cc8aaea44b0464356832aa44707740f281c0a35b488c8d184772359488e23c8481233948860bb817b08d545ee910922322f60cf48d9522386920cc48c55221a2fe465c19b91cea43f077c0f381c0a4330d9c1d6422b842e08aa90ac2210bde0c8c12b5211a42a4864908521d9f3a3d9c1a08fbaa433486485783332301485690a834906620d1484c5213a4260d241a2908ca4371e3c3c3817907a5486619b834d2121481e903899f0606242a90bd07f068244ba908d211242b485419e8353211d4856850833922f9484e83e8353228d484684d91790682466a907d209241b31042568a7aa4170e641cd8930a41312ac2508c1aa40f0c1418b88faa40b019403481f6a407011c21b4ee78086050a013d2031dce009c0158f4e9dcf480c77c80311dcd480e014802f006a3ba2900c20d0829) (ReplayFast.packedGroup 6 0x1ad42b4541f807a0212a0ec175026e06f2a0dc31d0775506608c8326a46b172c91a874aa82f4c7c17a5415885610a42b3541381d60bd2a08c6ad2585503e3718362a81b491496a9342a817004c09d54098f0e1e2ca03c56b2713079c40f419582da1cbc9c48194a80b1fd44015387a70e1d2a2aac16f0aa9500e0f3856aa7ff090417882ef0f324ffaa00c24105ea4ffe0f68380a68703ac9a153fd80de4fee11a862b053d4fe610893b0a7ef02ac15b53f5822a05029e2c40927894fce01e928700454fc60f38108a7df1fd44288418a7db084c9b15355841a4d529f5c11902814fa62fa86d6a7cf00fc91b45579096155a9f2c417032a4f8e3ff8854a7c3034c3f6424b84960c8401153df82ea05dc91353dd817e4a729edc17502ee008a9ecc17d03ed4eae1ee93aa90e7224443953d782f24b629eac175026e06fa997c5cf265e05a29e9c7af07e64eaa9e8c51102814f3e08d84ff02813e567ca8f8d08ea3e429e6c2a5220d4f2e37687a4a79311549e3c67709114f1639e83d327871ac43d253c18cee0b8a9dfc049246d4ef631a93bb8f9e203a9dcd3b9090211e48ab53b9a2ba11dc8b353b782da0f7c0ca53b587ea1ebc20b53b38f260f529d8c7c70bad4ebe32b82b49f0b0b2c7c252f7a5ee105a9d6c8c1109d4eae104830b016e1faa97bd2f7109d4ea6120838103da49429d3c59b0a7d4d7e3e0935ea74b173c9978166a7470e0455753a18f82084c3b785d6a73f0bbc17a868305714e7640a8862a7371cc422a8556a73310549cbc7f702cd4e5606c848aa7271d0c2b653919eda3e1415e8f92a71f010c06147eb882e1fac07c538d81ba04229c5c8bf0d294e263a69387900223729c2c21327070384084538186420dea9bfc06104a54df60e383bca6f718741295379829a059a9bbc67d01c21a7499f849aa6eb05ec2b553738c4e11429b8c1e702054d269a48694a6df06143a1856aa6db04bc0c9536b83fe4d929b4d35b26cf215445085cea6cb1ee420b536381c2041a3f5c7eb10a90b4610687bb082e213c41482d0a6c3037c921535f8b464d1a16bc41705ae4d764158852a6b71eec20b5297a52e06529acc16f03294d5e06f9344a6ab1eec20b85cda51217329a9d15d08fa3e529a8c03b269f028406448bf90ae22fa9a6c7c910b54d2e10985d6a69322f42e747f78fee21529a3c2110bad22f645088bca68b19fc92153438d12490a9a0c67705c94cfe30d8648a67b1f4442f50b388ee42ca986c8c1115948d6460889a81f748d407d52ff84da422a97bc8c10e994b7e42a88a126314b3e396874ca597218440452b9904a202a943c05d00be07da3f6c0f90d2a1fb445f52818cfa126a93ec67d0d3949de3d685890b9549a62759004a4c719fc178525b824a1adc1965253800e004c0a1474f91821d3a916c0af0209239e11092fe85db1034176432588160c92472c5b524b50bce11082f291c7102c96f48e1881a4b3a46fc22125ed23660159276828b0e540a248d78b6e4c3246ac02d2595234e39a9280919b088495c410b8c9e042a462c1e124a522c620f88b091771eec94348a38076498a44bc7bd24f9224e30292688557086c155445d8842117242cc209245917362da85cc887b107c21e4443883e110a11fc219047d08ee10c823a847b086411e4239843208e2261c423098510fe20f843e8883107c2204445883e111225fc423097d131e21184c68983108c26045578b6e155a244c5bb0911201e42c880690af216442b484990b22122420c85910811fb642c87ec83b3228c0ec47ff91461ffa43ac8a310e9212e45188928fd7228c3f547f791461fda40ac84b10291f8642587e0800b225c00247e7912e1f9a441c897110520ae45d882a9073233441c4889919a2222460c8d911ad224646c8890908b2364422482991b220a2454c8e111511f4e47087d2911f2384447488791c2221a438c8e110e1210e47088429077238441d48b7916e230243dc8c510f520d646288348fcb23143f2487991aa21e2453c8d3114d1f2646987c890fb234c43e478591ce1e12456c8e30f0922ae47287849153237c3c245eb915217aa453c8a70bd5202e45685ea901322ac2f541d990120762403c80b03b1200e40381d88fa7200c0ec40058fa600123e6c7cd00091f263e480048ab316dc2ac45558b6e1552290c5b90a41148e2dc8522891716ec24544c5884613122e5c5b50b95171e2da85c68b9316d42e453218b7e4c8298cc20d26314cee1429312a61710249854435884a10d209fc5bf027d4bce11092f2a40710949014437884a10da97dc22325f54bae20492eaa5f310ac97c52a58c4e4a92942c7bb25094a7e214929ea54310a495052a98d6e4aa2947c429251d4a462149290a4f3107c93c528d8b7e4a32928c40d24a1045e2048116a45f1674917523d809648f2178c40d05e10bde20682f6845b087c116449d8b861272159c22305650ade11182b6856b088c15a53398852480a2b2c5bf0ac910c6212843088db10a423644678852119a232c42908c948a61129228892f170c24b44958b86125224dc5c309350df6205837c8703102c1c0438388160e0a26cc42b09b10f5e20483d687a310241e843cf88120f3a12ac22104a90946110825084af088412b42b984460ae2193c225064d0cae112832a89c310ac27044db8856136a127c221049d)) (q (ReplayFast.packedGroup 6 0x102c206828304613a26a818e890c0e3b942048e5329ca38c419894911cd9540e110840b081a180c30082312a030a0c71d923729c2012419a8d34a9ff0a14a454ce78466339a65dc32f197653fc30286031ae953fe744860b1b2932ee1978cbb1a2d53f61818b26a9f717b433254f98da653de2fa8664a9eb0534a2a9255a4aa058aa79c68d0c6553c61c78c00a9df195494854eb8ed21b4a770c40b075138a602c807a9c3b03c403c4e178bea1b5265dc40929ca32ec6ba8e1729d60ce474794911cb132eea72840b197635a47708d6d1c52324401694ef1b2e1a8c1a1833d1a2635c470e87450ede363c278842f10be22dca5586c89c3b102470e54ef997653946b48ee1297235b23f1c0f10f921f8c05d54db8d56046c28292e89dc3102419b83350662365c6898d710ed638762008dc1836e06cc6c78481198932ee2048e1d1b820ce419f83331976536c1ff8ee0a9db32fc68e8d2101e2024c05d54df800e004c0a054db8ed63b86a5c8e369c530a24a454cbb9c5200e4a6c8ea51dca39bc6ac8e550c22523c1448cbb00b2536c21784e3011a06dc0d98ee109023432714c259291609642058e290752394a714c27304f2325a6e0d4e529b238cca6f8e311b82096413c948b193537066e080391c5208aa6e0c4091abe370416194911c2538a6409880f10c21f3c21794a509c61be436b86db0d561da471484e51c59387601c94e529b21aec1a0834d1c1e3874718948f04b23794a768813101e21843e7842f0d8a5292a76c8931abe3702a47c40b291d53ae6ba94e98682385aa73c05902c201eaa72c40908161034a71c329064e17bc0098256a9bf102420594dea9c310242058e8f298a385aa6fce1d298a3a92a6ec66101560aeaa6dc40b10c621743f087cf00f618d41cf86f9075a3952710c00b24750cbe68b8e2108620cbc2194d4581e20b2c93a4d3f9b2a0a0c7294a238726288a197d4d90812102c20680070012002c012804b00820134023824f04ae09642f685ef0c1a187419794df1a7e34ec6bd833f1c3934fe6a2840908160cbc69f8c91067e326a69fc40908160cbca6d846b1a7e11e404a94e1042e016420f840908160cbca6e87cb0f92110c088810f0a3a138471454e18a0e363a441c883102553763eb880d00f202dc115833f0c0a38c2710d4dd086134fe69f8d7f067e3882a6fccbf19ae0cfc66254dd83e61e84a6c849b0f1e07842198041008e4a64a1885070bad50c6a188c1b094629e2a6dc79703d213ec2838568a9b3102c20694d78c4e01b412b54d58bda004412b54d38caa4a3aa68c085299f004406145158096145491d54cda7c6064a21ec6110879532e2ad928ea9931494a63c06308a1530e283923aa95b1aac3694dbb8a26480a6d3c4090816049435b832e9b4719543324d9f88121034a564b8f87222e3a6afc409081a4eba68bd4c30812357c1ff8d171b4e10242058d9e9abf345c6d18d5f0812102ca588da71b3f0d5419d8dbb1b3e53163568328a96308cc20481e103d21dbca5854c39b464efc6af54c18a2e52fe0da808ca93700640a04da3a936367c1998da3068252e46dd54bd881652ee39283aca973102ca5bc71d075952d60da8ee6a9671da436d54b1837a0ff2a57c76f080152b604f82b2a9571be41d654a98c22529e02c8442a94b184496854a38a4a4bb2a50c5250c361142a4fc11b028152762868434a9371024205832928321ab468b83571b755266204840b064e525e00580caa91f523c1d554958bde1922a49c041086552463b583fea91f1e3c205879d291b0ea4393548b88161034030824ea84719cca11548987de4ad2a43c72f1151521641d884c8fd71ee410483170fd54e769ce822aa90717bc227947ea903088c11082f0a8ff135c29a547d896e11542bb91f6a7871ad49e14361871a0d82a3dd02523660d5c84e54798f8e4d2aa3bc6cf25994f1e06c93c6a8eb1b7c0a68522a8e706143a18568a46b1eb491a547181b60374011546f8de60e0aa36c6e3029e0d92a35c14d0dbe14820cac591032951a613a908a87d3182c217419587d20652a33d46728d2427c1389144a8d309fc13c907ca8cf3c9c79f82731e1d21062e7946310822292a32c09f01911bf637083950df94a5e94b85ca82470e540915463872a052c3708364a8c3056429a545f840e059aa2ec20726f1515636f86fe970f052c0a68b868247052ca2a411f8246047c0fb545b8992151a591c5850b0e15c4591545983824b5c0bb82b8a8af00240088088a8ab1ecc9d2c2072749514e00380110191514610283ef0f5e0e6420a52f78f5e1cb42bd92f6a89f10240bc81f6a89b165c2eb544b82f20f52a24c73d0e8217faa23c68901d6126a461c8c30d9151161628d66a88741fc7c582c5220d503e0a7940ea88306a408a535b854a0f74398817326b60ef4a1fc845109d50f604f88278cae0ada0e5c67307ba0a941698827105620b442982e303964d92a1dc49f183d50e694d82e2a86f0adc051809f020d4f5e1fd93d6a86b08349ad5433854a0f741698827105620b442982e30eee105aa18c49f095a29c2a17c17925d5146628c86d6a85b1ab436b542b905a213420c542982de15e495d483f829e1b8c0ec883f06c55086a10817f064d509e02b823ea8271a24a095421a4f6508419454258cbe0ae2a11c3070d293cd61a08f34a843) (q (ReplayFast.packedGroup 6 0x3bee02d823c9df33bec1a083431df13bee77d83571e19544632b83bf0571543e3b7950aaa1b1cdc2b2550b8cae19aaa84c6570cd1541e37885feaa0b195423455038cc211aaa80d3bb045553fe2a494ed0f861e92a76c5490dd21502a72c3fb0659538630880590881326e3088c9aa9b30d9c12a54d58c26509a405c7d51015534640c87cca98b14742a054bd86ce0caaa5dc6f90a89518637a9460903708f418c8835103552c602181432933006406453e599ae0ccc9f2549184b608aa6cbc409036e365a9f2d4b919b94f462ad92f8a6b7105476accbf0dfd3aee3b586da9a5f06e472a4d259a5e0cbc15d8d249d4b1f4c4264e898e3a4b02739c6ab0e321b5a72ac40907f9369e0ff93e49a4b369c6708d2506ae38ca6d3cce106820cfc6ac4d69822635a26cbc76d080135a635284c49a5f0cbc15d8d691c260cfc6974d69865e0aec6b44d8b8caa19aa6bfc307047935a61a883391a49358e3b486d89a271c7436b4cfb8e3a1b6a666c7b50dfe106465fc85711a10cbe15d832f199a35c46b68d69067a32fa673c7b50831333615d8d69198a10246668c891a2533862049490999b10241a194911b2d32fea5c8d96865f35a4662832f1a2610241988d71191306cc1fe4c0d8faa218a197c3351ad10aee1978c89198a369c204840b081a0c9ca0c8329003217d435682bb1ac632fc1ff8d8b1aea344c27684090f4610341fe81b9245e363c28d94d31afe15346068be9054a2ee265fcd971a260d546b84c899bc20cbc65f8ce7083a352c6d380511abe08cc67d8ccd09d6338466e949904b20a3c1488c891a0e334402b88d50c260b6c42d8e3fa47208f2670c40919c252c41ff4ce199c2103c6684cbf9b2e08cc686432f86360cbc305860929c10cbe1978e551c7e352c1978e5506ae32fa72ac40908160c9c727c00b00320312725c0110189390e01d94d09ba3002c68ec01901850cbe6a58d1d070a37446f0832f1ab137461a58d1c9b831dbc3354d2983e607840834d1d9b82352c68e8dd11a5138fe6f08d0c9a5303bc6d38d291c7e390c1ab8de1081652ec7724e4380a2392c64f84ed00ae32aa71fcd290812102c71f8357298a395271fcde11c7e0d5c7724d299aaa52f46944e3f852a38762058df58e4a0ec26f0c409081653126e8c05104b6096420583a91bd1352e204840b28313476204840b283237046d38409081637446a58d1d09d653146ac4d1d80721024205840d064e0ca400c85f5057634742178863102a224c6904dd19b8200e402886131b4e1024205840d06ae0c9c194810d00321a7c2fa86ad057634346f08ed509da37444498e0a9ba310740288219101a21f445384c50c9e152ca698eba9b830c6c204840b2832538469ac3571a69351630880590c6601e425484409937016464d4d3b8c2233b268bc07925c618ca676c6910c65326e242844099230bec9ad4c8d8c2218ca3f3c6ab25d10cbe1a683571a5108c61c88b6a80a3345c205840d065e08c496d8287051a1f9c6468ced1a76014401c802d19210146205840d0c3a095c009800725b60a1c0288d671b2e326c2078d70993737046e840518816103430e82570026014400392db04b20a343058345066653947098c9b1bca38cc6e881b31a8a335a6e8c51102852fee1c883a517f535ee0d980c89a7733b4646840b081a187412b8013000e4f447474ced991a1f9c2058ced069632e46ac4ced8816103496d82871b2e32e638c8aae991b1f9c205840d25b60964146828729b2323465c8607069a35ec6488d13005a058427b8e2919774a9c2174c8d8fce102c20692db050e323465cc34d1ae93236205840d0c3a095c009801100a2001c96d8259051a0a1c6468607197232ac07780c5069a359c0788cc499730d346484cab805a10bc9538078991b138c0a047e78816103496d828b1c76102c20692db051637a41468c9f050e35b401c82590c3a095c028860b0fce08ac40987df00f203dc72347e7857a3a246e14231865e345c1188cba854f0a04016886310ba1f843e7807b072a4b42127c6d70df24b42118ccb9046253fca6c824f04b20a0c1538e3b1ce6329402c87e711661f7c91b8025009201ec0b08d348fcf53647398611050638ec12c82310c6a1beca8042a7854e093c1418c8d246e00b4a6c824f05060964744840b081a001c024804504ae18346558dd10df24b4445987e71a7633b405a80b701e253b4a738df499db32fca738cec9a7701e403e805902c234ea655ce3f1bd2337402c8e1c991b53fc64f923729fe012464694e5066a326a153c2a7004a48da153c7e1116a3a24a7f94d9049e096414182a7195638fc30886330d1a19b433487690caa393c23a8e4299571f8445a8caa9ba3102c5574cab881632ac37c8aae9957093c12c840b081a4b4430686bf84ae001c91b42a78fc2218c217878f0f3a1c9c11988b5083a10240f981e1081a04046558e55193e38fc6e18de919ba1844a52821b058203c435f8a4d14920a9c4054cab83e6078408094d508ee540c7528cab1ba237d437d82c101e2296aa81c611294a18cc37d868d25163aeaa6acced1a1a1beca524cb99abe377ca7f8cb89a7f17b43354cb9849e089c69f92371c1232e40f981e1009201146aa8d070202058416080f1143d093e205840d049e001c0654e898812102c20682b529aa0aca118ce890442) (ReplayFast.packedGroup 6 0x19aaac2cd1f0232546c0f181eb0cae50f415a82b72b4e0efc0049594aaa3027c0218119044a0d9c91485fb0046090c1d44ecb8b82170cac24e6b836604ea11dcd1f2b56546c2df823b1992534c44095511b0635e4726c4751b2538be04f82b69a471e7c0fa82f48477347c11d8d232aa254ac7288333068a38bc7358dd7823206cc2888ee69a47347ca8d95a71a0908ee68586051a3e546c2df8d231a92534c72695b12afa39ec01c84e5085e216c431885d247220543e795b92b763b2c7318261067208ac71282c310d2375c1ae8657013e08ec15b55bb8b7e534c3b58dfb1126542c6eb55b9aafa181413b8333068a18d47128e630df2504211dc2d9047539366a985112a56393419983451c56399cadbc11903663b9aa95c71d2a5556d61398279193156c62a68d1f0b7a16fc2888c250b0230e2ab1d56306660d1470a55639c720ce470855358fc221aaa95c5bd0b82144429f4d538a0a54aa6a4d2c719d5348e4408d1fab56546c6858cc31a2a352430293371a7200e46a9885d0f9e218c40a95631a3e224c6914d538b7e534c6a1842f08ea138ca9a8d529a933574ad885bf2a36330ca698d430842342cad58d150c0a085cac08d492b6a17ac3e78d2319db18141398cecaac71814ac086572ac653cc33455b58f3e1e34326869d0cd156ce2df85c3014211b2ad5c2332b5556c62e085bf0d421a8c6a795291a4d56be0da85bd0b7e56b628585a8ab3b5674ad581b50b7a16fc2d4850b2b3956aeace951b2b4e330aad4c1b70119569e963851519d5569619583d6ab470e64ad0c1632b3f1fdc20a559daa3656741198cc2ab3b56741198d04ab3b567423a8233247a33aaaced51f046633caacdc4fd25e1566628092f09ba706dc2d64d9d9ba6114c6ce55978032050a46cc05711b156560e0813aaa37547ca8d55938b7a16fca905591823204eaab2c0310c0a0b2c139822aaa375594a8d850b2ab9563e3b785ac88831214220552daa5a2172ac6c61300ae09b411e526d8c0a49b2ac5c6050455551e0db85bd0b7e145caa355898cae0ae2ac3c5032a55561630986112b0735842298d7c9ac71ab428b8d62aadb108c27588d4a5bf08343dd92df083136ee2de85bf0a263a346dd551baaca350c05781e303d655b40dd95830a0e546aab6d56d2b0711dc69c556d8b7a16fc28385a8aacb55b4ab255818b82170c30986111a36114c69e557f8b82170ca91556daada55ee287955caadb55b4240957aaafb17042e186130c2236bc2298e96897709fc702443b897610ec3e4557b88f239eaabcc5c10b86184c30895779b56114c73b557584e637caab9c03d051255c60308088aadf17042e18dbd08a63a9aab6ceb52aba143c23b8e86aad7012c91d55698b82170c30986111b6e114c75155678cae199aab2cd5308f2350aab1c2731a4535a62a68d68aa5b1f3c31854398d5a3b7e08c832c9d97398c19c8daf1c8a389475cc36710d136ee6dd85bd03c607ac2df88812a593a363b685a68883016c30a84409a17342c746951f1d7211bc7654d0b9d963b7c685847328713b7e2df85c325423ae42388edf008e530aab0c5070a81557e271955d8b7a17042a048039112200aaadc0632561556638e92f4aaaf17042e19518aaab1a7433255358b7a16fca9a55538ed2552e284954aaaa31da42de85bf0a2e169aaa7c507086155362f7832aaa9716f42df85a6aa9316fc2e180ab0cc211b2aa3c76d0b555516356832caa871db42d65541809a10ca564c5bf0b86119c004923a81af12ac56440d581aa035c3e4553f91961c0aa9ed3bf046606f2a9dc5c10b7e54a2a9cc383075954de025850f028154c62de85c10a8d50e6a8f8eb8a78303649e048bd81b219dca1c4697917a1a5aa97d3ad0e95548e2269517800e10ca9f0c8630fc24f84714551585b608f2963cd0b0c0654546729523258e330c01b952f085e216c42e92390f9e545c37c835106760d1c6648cdb19be0ecc1d69219051e0d7466594d519154b1e68592c72a6254542de81e303d616fc04681c12a6b1da42d35531a58e54ac67f8d0b2a46180c2de85c11a2254c4275842f10ba1f3ca8b95338df2150aa95c5c10b7e54aa963cd0b2a2a33940f181eb0a1614440e08d1106a60cf46648cdb02324b1aa98c1f10f1a1e6c01c802d1992322c989828f050a337c39393a2aa5f138c27b84ed1a2233fc978c6ab25e154b60dd85a8aa57046c26d552988564aa2a8ad5152a4709641168cc904e63352a90c76f036e16aaa8ad5230c065484a8f885b10c62174a8a923910fa1f843e78d052a2e549437c8cc32a52337c661952b1a2254b41ab8cc8aa5b08b4147828319aa322c665861300ae35fe3198d7f00f154ae2df85c30ed64b0c96086db0bea1aac3568d0509c633fc66d8d690a9a119467955298df21bec68892c30d5a0cd466d55278b7a170437c8546a7c321743e788630fc2216c3e586111a8a538402c863300f219c4187820327c133be677845319955496285951aaa4700e401b8cc9277e330aa90d51f2a2a3414a8d84e30a1610bc01b8cc2aa3f16fc2e1951d8caa1192a8dc5bd0b7e1dbc2d3551980c61132a8bc6030b82170ca528cef08a6332c3098634aa2b11d42408cf2a7731d0c0c283d49f2b4ee47ca55138b0a1bfc98285caa6e7088410f8298a6e301b49b952718f7e49c2786c1db26e1)))) (q (q (ReplayFast.packedGroup 6 0x36d426285a71b7a15f43b48db68b4f179caaf85511b5618ac1d78603085e217c45b854d1b6a16f42e086a10b4e1d14a9986c88b4f15446d585e70b7a16fc2d385e51b6d179eaaf85511b5618ac1d78603085e21743e780530bce36dc2848dbd06ae0d546b08da9045a1dbc12c94f30cd9179e2a88dab0bcb11d42f245518aa2141c6db8db308e21796a8f8dae8aa3557c02a85c31b662b246d78485182915362e085bf08564aa46d0855109fa15322a8c5c10b7e10ac9548da125e215361a18dbc821f17042df8111021e36d4a948da0875f00dc01c95ab1ac104ae144812a85e7394465b807d8052539a02ac07d0a9e015430182f3009a48ec02a86012ade180c2a6405580aa01f4aa0854e843b1434aae405580fa153c02a85c30b82114c17982332a3e33bc23b8dae81ab1dbc20340558c5601f42a795ab1b5a0154ab7834f1c820246141822c80ab36b4179841d2aba138c02a8c9511aa21743e788630fe2216c315807d0a9e56ac014805309fa3a7c28485511d4603540b08e410506032c004821d075e0d9c048421d90fa16fc2e1821d0d4a35a44538e970c9a11b206ac0d5026a062c1198cee8aa3015464a80530df21c7496882811c81153e2e085c32b0501f603e956f0c560d041ab834d0122348c720407d8c56153ca8d8d1f19de1444a95807d1c81153e1a595c31c81153628682f28a470fec3b842f38b82170cabb407d80860d14199807d012206cc08c814282bb1134003923a81ab044408780d51d3e1adc048412b86ce0eaa03ec5c10b8656ea02ad5571d3a555c02a8e5f0c5636b403e933b1afa04ac1a88d1e82570ce41a280911d72390202ad5571bee1a443c6862b0f3e1a746d6807d00aa17b42df933b1afa09cc095951b1a3e33bc6a995472b663a7c7518e970a9a2d9c124828910d2390419980908257555c6d6933b1afa018402a85ef0f4607d419f834b012239041b3828906520efc17940d58b8216fc086811109c23a7a067c1b3271d01f6aab807d1afa55bc1ab8dad00aa17bc3158d1f06820d340488e41012f0d9c914407da67636b202ad55b1b5a015499d8d7c80ab015404880cf1c82556c6d6862b00fa0d341a2951b1a3e55bc72f8dd719dd0156aad8dad00c207c43cd831b00aa39041bf8255050a0ccc6be4055aab60154ae08d7c80ab0cfc6d6862b2ae6347a029c62b0c1a184c3088053192a556c04b95ab1a3e3b2c06a809100aa0d04720952b2add0356315860d0c2618440298c952ab6025c68f80cf1c82571470f85112add033eaad95bc812f184c3088053192a18346d6807d26763b2a03ec33f06960244a6c8e4080ab18ac19983352b7d014e31580d5258e1844309807d2ade5544abc802d0c1e17642f185bd0b6616fc27b8343085e216c431885f10fa1fc43f088b7012254ec74f80530222130c09a84c5030e05bc02a862d0d921d142bf85ad2ad1014e309861100fa55bc1a180912a763a7caa89579005a176427b842f10b621f42f1812b098a057c30886132aa255e403e956f09ee0d5c765812b00a605742d9860f0bc600b42ec842f10b621f41a180912a763a7c2618523111a201c2a8951f2af902462e085c32b4d014e01685d9085e216c30886130bca179c02987c9019e02446558cef04b24a8a03ec0d50c22184caa89579005a183c2ec85e30bca179c2e085b30b8654acac0807d09c6142427e842f2ad23a7c42d811110fa130c262854d0a9e55f4aa4880302be0574291888d100e014c3e480971b39200e309861100fa13f474f85092ad2178c27180d52a56560408895512af200b42ec842f10b621f4262854f0986218c3f087f10e3a183c2de85b3026a15d402a862d15b101f6aac80d480ab01f403d81fd00aa014c401852281ab184430981f10b821e6c2e1862b1c825714ab780d52b56347c76585110666387c229838111cb21a46d040d58c22184c72095c52ade5544abc802d0bb2178c0b080d509c6142427e842f2ad23a7c42d8863022221f43f884c50afa04d206ac1610c22184cae2956f05025544abc802d0bb217942f385bd0b7e170c97892f51d3e1be42768111085e2b345608acb10b6218c42e80d50fe21f843e7813500f618e40b7857500aa1edc47255518c22184c30695512af63904ae2956f0a1a387c1a584371d95387e30886130c56546cad58d1f19de3b2c19983451c3e56dc72f55c58c560d341a795beaaf718acabd860d2aa2184430995c72ade143438e86d70d5a387c19f95c4ab8f184430983572b8b5714765557baaf6347aae2cdad05064af2ae1c71d2a6157066d6828f007e55c2adfd5ab1d9556f66d694d985120184a6c55bb9cbe114c6d455b9836a16a2ad3ce1f08a6368274fc5c10b8636d42298e9eaaa317042e1844a992b17042e18cad08a63252994c5110a8139062e085c31c82114c6d252c79a4608ecad58d0b0c261844765956f258e0d046d052c79a1617042e184530c220d0470f4cef8b82170c6774d239a3e0464a8d879f03ea348c1b39229283217bc96383bf2486095c003813b028206cc2878d48a58f347c1b394190232546c3ca81e303d60f54aa895a7258e33ac0e09328ab630a249795551aaa250f2ac2d2390fad348e6918d1f023256e411d95852b6156e668f951b258e54dc67555b182321e543c681eb008604ec0da81b307aa1dc419695958bea) (ReplayFast.packedGroup 6 0xc1418b8a48a7c306e406353c9862e29729dbc13115d14ed631680df0d154e6e38e8548a65f1b84381532b80c64b72994c317062628d297bc0df05dd2b6e1cd839915b54bc6174868a973f0fbc1ed8b9ea58f037c954c20f021149c604f80c4a4db0044042522f87aa512c0c080c8a40300b480cc0572b1a561403c4ecb8076031275cc20f03753a8e1f78b389d3f018c2274e9d841e04026bfc05710b6218c42e92390fc21f3c6bf4307860e18ca74bc0a7056d0e763d7839c907f16e441f4e5f840e4cba728c2fb2865092e112824a864b17ec1924e4d85764f920e5c3050395237ea4588de929f253c17c4ac18c2e2b02720c6032655387e20492709bef03649e44deb82e64e6a65dc28d1975236e0aa88da9baf00ac9364db984da53526dbc6ed28fd36d627f94a29b670844a264daf83fe4ed246ac41d11a9042e10d810a9b5b1eec9004dab825256726d4c0e1250136962df922e821f043c6dc4da183b6079c0834d9d85920af4892494f86020bf44a74d9385f60bfc4a742f991e20be447a4d69844a088c6b0c3ff1aa7101c0bc83d69a8b519c137827d1e29348e2ad846a99df04540a14ccb807a050265dc719261132de30b86190f4931ae2cd8c6a99431b841b14c998b2e4fe264ac09f0136490a635c4c918c705ec2b44c5f8f321e4c35c930696cf01ac2264ad983ca07740de4acb8026054ca414ac18ca217fa492c2950115248e30f844e91cb019c0fb48db848e0e02467c27b050251a2446c20f01ba07da403c28f0115200e309823c8fe31fc419f835723151fc6828834120291fbe3f7919106ae40623f7c341067e41623eec29326251e8e9e1832c8c5b170c07081f68c1f08140b145e78442109c31392948bcb248c49285fe8b5716d42dc8c6a8b4f1984055859d08d5155e82790bf06ae47f22a8c6810bfd15362eb81db03be15ac3c9881e897702a42b0846a8973027c15c43af8426041a1cec57b0e5a4b3c97b88db038e155a1c4c1ff276d0bce3d99454847716940de415f9d7e55246f1412b86ae0d0c6b540b18b7a1704315839d043a02c40958d7906a239743b5834b067e38f470d871d026b1ab436a412b843a18acad5955f025602c4acd810f00aa3a0c088933b195200a40488e3d02c2539c3ee87ef026a08cc675818b2aa63a1a095c0b1021e04ac0af933b195209fc6f9415f84b24af2095c0b1043a55d46bc40b1875e02c4095815f04ee08ec6b98cc9068e546a11dc281021e18ac11d95aa82bf04ac058810f0c56057cad5838904774cec1a38ca282bf04ac058815f0696085e1a38d7282bf18ac11d412b8c5608ec179815f016212e41d7860300a6557c01b8111085e218c42e87f10f9e0d2c31a812b042d0e769948d1e871300b402a86032abe32eca7342f382be02c41c284b9075e0154301810f00a618acad5933b2abe00dc088842f10c621743f887e10f9e539c31a8c8b0df24b04179818b042f0e7c09a415f8162043c13e8281071202c413b84b9075e180c664951b005e557c088842f10c61fc4095839d026904ae2de85bf030e550c664818b1b2502c6095871d016209641d9412b8162043c0958d6f2676328413f8dea825702c41398dea81630ebc301815f007202c466f955f085e218c40a95651bd502c60af8039075e180c087862b0e3a54ac68f955f085e218c40a8351067e02c409595650a9a328ca088c9c8257336c0958c8a8163057c01c860300aa18aca958d1f2abe10bc431881500a621743e786330456216c25c8111042e0ebc20f805919561f2418780b119a9057e1d780550c06043c31584bb1992337cad5933b0506557c01b8c8b085e216c431885d0f961f843e7815e8977014c301951b005e557c217885d0f9e549c31a415f80a618d431987b10df204a435d85bd03c607ac02c8e291a8a110c0af945525ea233c28488a1037a173c0968ade89730ebc02a86032b361aec087805319fe546c017955f085e216c431885d0f961f8440a87cf097212ec31a86330f6215446c6933b196a0164714844328d6515444388c68aa3559470244bbab3612ec6c682731c0912ee99d84bb196912e6a8d802f00aa180caaf842f10c61f8408784b904ee0a046c6933b196912e601794e7196a0d2c99d8d8c875f18ac11d8233075e12e4aa98d92897316fca6984751b050ebe11983af097256d22a6c12b1bcd12e613b82731bd6043c38e812b09710ebe01b80550c06557c217885d0f9e218c40a80af021e014c2df86350c661be434687b129a615341d786ad0daa1da42a8822b06960d449f08e390256328a2a8ce4d1b051536961876b29ed12e6139833f1bcd0ebe1d78d6b06a238521d7c33f067635ca1c4d33b1931043e315810f1a3e546c66595ab1ac2010c1c48dbd06820d4c6d08da9023239aa1c4c1f10f3654ac6d2838106662392087c5e70b4e36f4087869f07121be436b43898aa236ac301955f00aa043c2d38dbd0bce18ac1d7842f10ba1f3c2a68db50b8216fca52838918be12e4631438983e21e6c38e8da507020e245f9410faabe15446d5862b075e180c217885b10fa043c2a68db5098a179c43187f10b7a16fc3078135030e15f42f285ab1b6d183e2d38dbd0bce557c02a85511b5618ac1d78603085e21743e792f50df21c74a52839d1b491796aaf85511b5618ac1d78603085e216c43e810f0a9a)) (q (ReplayFast.packedGroup 6 0xdf2b38c65b1c5d575e3468552915b0fe4456489b83f6172c44e889b0fea1fec91ad5d702c522b62c486c32469224644888acacdf113ca30566d8c2e190a939c02b24e6375ab35c30516e5154e32886688aa31a142a844898aa61222997c159265e5182b34c00f003a0322b1ccbaf1702052cb1c56678cfe1a0c3335639873258e2b32c4cf18c514861028520acc7232c0a786bb28a9568609886c52c354cbe35b838290770e64571948a8a4304b41f695a086c71b8c0a587930f321fcc3fa883b110e21441b1852128a20c6c25a8bcf0d961ae25c7c3a5171d406680c932eacc30f6c5c9565f844a10ac35b85fe918b090446253fdabe6048c9fe932e930f26144c385feacbb25bc4b885feacb725fc4c085feacb325cc4ba85fe9fdb068c06441979fda065a382c03b0111053e371814f0f261e64444883d0e09503e19183d28eeb088c11092f68e0b1484a0784b506361ae2380c7050eea1c02b2bc76d0db523de47b88f50bfd595636f8702aca719fc34186689a8b351413d946694bf0bec52f565194b60c0c5bd564f96de0c0c527561dac3a295ab26c0b90711592e360874aac931714b244a5f8616297a5dfc6c5177d59262568a50ac8f513cb22c0a3056d2df61f59576968b2df417d830916892df65be82ff1671312662486c5185921ce6f588731bed4c362b681e50a694b3e98692ce900b21144025643893e2ac2b20c0070022083c0644b4185f60c245a0563f846a0a62b06c851109e232c460960ca9ab0e94a6a55ef817257bab1ec4f90ad9544e3619512ac770c2417d8b3aac57151cb158548ac732e8c09895f528a158de139825b1e3d58d62bd858517911d3e3d4945107de1b0c3a7563389f614d2b18c3f515d958be5d4849f174158b6596962985fe2dba87fd62921fd544e3d48585040e48d691a877b2a2558ae2649460a1ff430412d90fea6674dfc999562984e6099c833562784fe09941389068ac1b1b0cb06562586062dba533c2fb14cd288617d8a2082d304bc0b448a5914a215ca2856238b3a4dd2b10c30316e1587e1818b7c95230c0c548561d86062dda528ca51093e295ab0dd2550dfd58661df82b4a9fb1ecc2e75331816a2b9a524d3310b9128dea7e8a3706120bfc5244a37a9fa28d417d8a36a9fb0c4418594fcac2f05641c15615829e14829cfd4a5273d2c66096813116314ede09693b6ac2701d40915019a032528ab08c06f0535431e10385cf11361fec09694a31cbe073c0788190a12f090414c4fed84fe09c47f69097218d1fc63f890c31fd20d0c84a560f80b252a478bd53500f1065e0cb8f16ac1b1d243bd86feac17582c7b282bd1efd582e16582c120d958261608f68a12f0d0c1ab9096ac0f1b0c5e7560590ca3be2b01c5d703b615a2af2c14b2bc95806107862cabff16241fa9468a7cb29a49f255fd875a0a62afdd35f0cd957e62558ba89e973d2c13f82731e251f6603c87d90f9957de2b5856502fe4ba27a5d0c104e23d2a2e6c7bb0b9a36b2afac7f70c1d57ce1038840abe31edc2e74fed8fde3fb2aefc5950ad52de61ed8b7e95c70fb45714b2794d24f94aef41c7838e2d0c59382ff16f150ceadf9433175557be0968168abdb2a441828a9caa6754cc0fb55eb80b24b8c64655e9822a056aaf3c6e1072a1c0aa02d40502c557963dd93a4ab3f081409683ed2b3e0592af1c12103ed578607095e08e9f1d3c42755e1813a028431695a7092d516ea2d8548888b185422255df94b257761818b78abb705641c055a98a1656a2aecc0f7149d38fe71f880cab3b004c0424efb8d821c1277cc6151df50726090959c838f2d0c5938b34832f089c77c8f05067e3cda0b4c197038e06620b2c16903920592aebc1cf03252cc61dd8b30a65356149948b3506222962aeac51d0a8d51fe95b947eaba715242a384f90a6957460be9226ab8b00ecae2803b24e20bba131c27d04c641a2537c7b52731288e537839f144529be537838b1451290e5218a3d2b9f12945204a69861a29a2ae6d5cd1e7e099c78d55cd84fe0994873547fa8fe041a9ccc2052731566e186959aaae70274ab955cb81420312ae4c05f0a6956161869584ab8f00ecaae55c581c60312ae0c28f262556fe18695be96870c345a155bf85f62f72adec18507ad2d0e18482fb168556ee0368252ab6f3c1c1338f14aad301a4ab454a581c6529240bc6132b1a205c3194f179df23c5aa42c7b5040a5212adac20529cd56ce3619454aa67079ca9982eeab4f01ac2968450ab3b0f04196559b861629eaac1c2072b0529a618582fb14d1560e370814b0f66560aac2c30b0612290aac1c5cf113a56063fa883d1196560280cc02920315606650816306861bfa1adc1310d8a0d6aabec7a90d861bfaabdc7b3040e173aabcc3d707f955de24f94d4aaeb303472055738342030268ec0431a3955be39688a89047208c11e4865903a219493c556986da0952aaec09d03420322aadc83d28d9554e10a81f6a4db00249365551874a2eb2a42d463290a1052aa1c393152554fe07b8caaaa670f14053939ea9e70f1415c54e7882a5366a9f8850a9ab0814a2654a5813e0bbaa51d3310b9d2c9e1828313164d522e106944ca9071694063547f81c21a2aa34d319251236b2a26c7bb26ce36b2971d2e300f150ce1828b6e977f2f043618bbe9a3b06cc68e813aa7cb) (q (ReplayFast.packedGroup 6 0x1dec46092d282cb05240b2839b0b0619e447394790b3e19aa47bc12d07da172a473d6532c9d160eaeb8aef0f6a14840a68582912316ec6f587311121172e0fd85cb0829229633d86792ca623dc452830312bd229633d86792ca623dc983830312c1059657393b7011a0e6c4b2814911ce19f433c8165075a2294a3c856f0b2a11948118a5d176211545dc48a582ca0eb40fd93b7011a0e6cb2989810f6a262436283ed114a59fc245901d0ade15e435583fd28e62e224c4c6d70d8a59fa0b2c39b12ca05244739653131207ec9db94790ade16540b28a5d8f6a22920b2cbb90f6a05940b794cd082926260fd93b711ce594c4c087b502ca105442888550fea1ffc0b181cf0b1a064a4b2c8e70cf619e4b29879312c926065b9830314a525e6b0f8a5c92cb0e6c203808d276e1b6c5df903b205a2e7c1d6968507de2622473d5d715de0e945de87b50b1a229610283ed0a4210540e788550ffe4aea43ac12f040a0fd42c792b50b97214442a87f50ffe48d22c1c537178d122e0a586e12c35052654a814917590d662c188a50b95052624595d72ca61e4c3c5835902922f2c5bb897f130219f43da83a5040a4c1c5d9887515da15242d286cf0ee20f641fd8415173a2154426884b108615645e484cf1b49156622a81730e620eec473855890eb25fc4c09307074a1ed443a48e7896a0c6c62f48758cfa2ecc10283ed025a105442a87ff10ea239c4b2816b02de2f244b4c599251925960c9819108fe11e49e348e7840a0fb420a88550ffe04b45dd85212b3e50a40e7814d00de2f2495d8191178a13542b780af1e1a04fa0a4c14906b2122cb29839b0aa6239c4b493fd2ca225e4367958312c925a633e87b3040e594c4b49651291653f444e8899119621c44bc86bb0d561bfc6d286e115d525e61ec867d0cf2083c3c5931715c650dc9eb49698cf619e43d982072cb259d44b248e786b205241cd85530cf619f433c965311ce25e43678ae907b20f6cb3e896712d24c8a4bcc5a50cfa1e4c3c5877107b25a0a473c35902920e6c2a9867d2ca6239c4bc86ab1b4a5a0c1ec967d2c5e2b8e1038ae329f925e61ac81490aa619f43d982072ca61e4c3c5897907b259f498b87710ade172c571c89910e25a041ed8b9b15c62e524bcd3fd0aa5239e33d86790f66081c3d087930f3e1e64b2c86c5026253d44bc930711ce0894b0b897692f310ac213946112f12bae5b58b8317122b8e24f8df68aeb4a8c065803f020905263d9820706b2122caeb87930f160e6c2ba8bc302924ff41ec8ae302962bac36787710ade172c44e87f5107a058c19d8ca095d72bac93953fdaca25352939c965260e052c290893482931ecc10396530f261e2c9db814907b22b8c0a586e102c6586c3fa86bb113a1dc42b785ca97872bbcb478b8c8aeb0e6c1ac95d72ca64ff42a4857502cb05941ec86790f265a145728aeb87da24da2bac67b0cfa19e43c9878b28d215bc2ba83fd0ee21b3c57445759b5a214444494690cf619f433c857515d355dcb2e4ae58f421e4c3cf8799260e239c11182252bb915d63c987990d9e0c8c35c84b5099e132ca358bc30aea2baa0b2c3ed07b62b920a4d3b7040e03bc6d6885110aa1fd441c88cb0ffe058c0b281cf029201bc08280af03222b8457482ff0d8a0d6c9398700a7fb2bbc1f68b918b0e51a21acd5d72ca62e445e5867906b22f3ca28884f1182214446583ef2c0e0e943da87930a924c14a2a877b178a4b4c635963486b31e4c3da83a5040a2f3c57683f5082a21543ff88511072101cb03812d06b20c6c9fe8e9717394ff62c8931097230e6c24596872d161524aeb9653075a544c33e93fd168a2e44b1790c6a7fb575ca8987932d220ffc5cf94690ade15cc9fe968d043e08942fe86d524215a46aeb95130cf2083cb29879302f25a44a34856f0ae650dca258d6927fa5a363c9968d260d5a461ec943707a95a36a34968d0ade5992b47c14b0a415a36b1a9468ad172ebcaeb848b2d0e544c33e96532d162e7cb41568b8cf2083c3c981792cfa0f646b494690ade15cca1b93fd07ae0c8c983568986fe0df40aa8252aa272f441f79512ad0f2ebcaff8ae6ad0b0c8c74bc3d11d2e0f4ab41d62f29a959fe04693b7205959ee0c082b691371eb4096889aacc707b408456518cfa58ba4b2c96512c64c1ab10c1ed020d58163c9879906465776b3d8382a7fb10ac214856512f926264c4898b0bfd122eaeb9653146e5874b288a912cc6122c52c867d074a59fc5258a51218d4c161d294510d863b52863c20729fa4c149fe448baca65944548961d040e28dc12c95d70cde577433e962101a6129ca7e889910e2122c8638b8f06065812863c39b2ca6431c548ca91143d598eb29961d2bae598c52c83ad2cff19f4b428a2d2cfe5a0ab42c67d07da5a0eb2494d4acff0f641ed967d1499598eb3f83acac0b081ca7e889d0f6625844af8b6b260e57ccb319604acff0e14863d6532c3a575caee867d2c42129c863967f2d060f64a6a5683aca6575caee867d2c42129cb3e830329165a061ed8b6cacfb19e43c9817928960f4c11182b7064659f2863d6532bae577433e87b307da431ab3fc30315c14ff63d993fcacfb007498350c7ac92431a456c7a9040222b2b3dc1e507ad226e2c4889aacf3010c09d56778ca2199ab3ac14b0dc25682b39c221044a) (ReplayFast.packedGroup 6 0x3400d80c8a69312ac9a455d7841a081455c55d1a4123102494c20512515546aa88a94a0cf08140ff8a82935b419c4d65053a0a613ac82055b58f7210629b3c5350a8d419e1d290668d2b1ee434a4bf997f212945f85269a4d240224d5d367250924be4d5892eab070e941c98912ab0308349b4c7bb26d11a4e3dc8692aaef1ee434988bf26c9471e985967b25d546fe8df847b08e246ea8dfd1c708de46fa542c20d040a07fc54255398a9213342a35533870a522a40dc615103526b64d68930899f133c2d8548988ee46aa76ad533291132fe76a8ae28e031b0ca288cbf0e0154ce65f957caa273e9c0788f3ca9fb016c11f536d8b1e4db2a73c59f0ee106660968198a99f0a841b6829aa99b1b0c3d482090736522465f9454a8d70d448284a81862e0c0c5f64a6395020c14531544d841653f2a1bc4d309ae150aa14c6ad27fb142436b4ffb9ff6008a9fbc1192cf14fc609284de94530e641cd8a28a7cb0fd49f1c6e107262f92222c05b08894f1e01d8084a6b316849fc53478d3259b2986c1db0bad4b4e006801b01854aee00394cea4eb070428581baa4e7073c2a2526593a6127c4e252558f261e649865235a36640941aa9196a18f590c55c50678726245280cc1ff17c926b61c889ac93570e444d5481b80b6206a7fdc7a10f3e0474af14fed8302574278ec37f05120e0a6cec2892a7132861128121244d304e2a3815907592fd63da841497df462c19c90c297d742a48bf8341239d2fa6356832a97cf038424b4be58f6a539a5f1c2db1df12f5e015927497ab1ed4ada4b218b0e15c45904bc78c3e112a5e2c33b22f92f0e8cd901d068645e25dfc14d02962fd2581c3db07da0fbc5814bb183ba598a580c3db18260fe45804521829a14825becb7d18812e6e3da87b9188906661f68ae327c606625c8c7930f3217ec35c84d3004526763d087930f3e1e2c4ce4b898cb211a25bec30517b52bf604e809b03ed2bee3d0879f05d20baca994af98f421e7c5c4964524c92bde09083c1064d29ae033844e94d302747f64a658cb60ada517c0a703ed267697782569337066c06441638292594c0b1899385f62a8a47cc1db27e120e6a29825682c7052417d81628b93367485482bf20ed058e0b185528ab30e945c8435b893e17220e7c5a128f1058eb298bdf11f619f447c965302921e4c3c58a2f0f6a08141d2899307d610540b18855109a299c425884313362f9c4ce8afd260e169441d86cf17de1dc42ac83fb17ad058e1d282050f6a1054428884d1072210c5328a6117d6232c41c87f5029204c41ac86c506b6058c5ea86ff057a073c3bd83bd17ae0fecb3e4a658cf219f40a48af715fa2be41099479286e16542328afb08aa04c41ad808d057a3fea4c9ca2f029229941f583a50cfa1e4ca3495770ae2264c57b899517ca20ec9834a65829219f41f583a528d255dc2c08be294c3168ca3c4a2f829207ec3da83a507e2105442a87ff145e2984533899b133a29949834a678b3e51e2532c3f10cf219f43c995ef0ade15f45f784cf26422e6a530c7b5074a07ec1f8841510aa1ffc53094790ade16542e5812f17d202e49ac4a61874a1ed45488bea945f0e940a483f1172128860ee962091f3594c0a488f90616288247cd65311f2052453488fb8cf219aa47cc14906162ec40a4965314d629a433e8a6111f2299c1d28b7c91f30e9410287b511f223ec98383eb082a21543ff8a6526be28ba532c12d017257bc0c8856f0afa16340b58a65251a298a5d8c2fb029129ae17d830b14d52e760a38382973711a42b24b898cb60ad25c3c68d27c92de632d93f695230fc4097858d0b95222e445885491cf01bc4734a49a4aa1c0a4bcc49f1839239e0a68a6e914b1b3c2a44841840e53f444e88cb0f66052c4209019024520ee2cd96648b070e5410387b306b20fac4288dac86c70e54863435982961b84ac0414f8ade146a0a4c14906b214f45d481490aa62e241ac86410cf619e43c58799029e1c9c3668b94829f2a542a98b8902920d641c283a70b0614e4366879317022e940a78851113a36b4a28931907b22ebc2b7889686b305242a98b890c8219e43c5879906b2239c1b1872710761b2c335483b8cf619e4b2d87fd94ba51e21b1ca95070a0e9c2c1883b17460d8ca3c871d040a58e45c08ba526be16540a78ae7174e1ff41f6942886c72e1c5c58bc5040a04c41b18162907714ec5d445838cf619e45ca4359aca605242a98b8906b22a5433c867d0cf620ec2e28541114a2e8c1cc8582914b1e6446d925f02b2248cb2f853490772a541c283a71746160e2e2867d2c5e1eec1038679289a173c44e87f50b0604c4307458387b21e4c3cf814702962de441d820f2c8e512a1acd6530292154c5c486410f161e645488981040e22942c187270d9625e43d683588b072e240a49653074e29240a58582949304c41c282070aa619f4b248581149122964528552972b25b44b585fe9713594cb164b839e3a09c48334aef8ca21a2a575c6170c8d2ba600a844e95c707fc1f6841494bb1da433549898442087c14b496589aa1ae22c1cb6b0606292a0b2c20b094e173a0a4ca95175a05240b285830f1616849a34583873605240b285530b0619e4a3c85a30cd5160eb29814902ca4d7c4c0858312f1257e2f785f50d15160e10287b52912162c1f79305109e))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc9fb486b80723a84a23843d287a21ac6ee88151126381a281c50325f1498628193d09dc713ac217933d1daf16dc2dc86a1097d3af601d928f091e02842b0926103ed3a460da93269b3302840114d5b95fa03fc9e34d0fadfe356c2db85b92e1a3a4401b847d08f611bc6878ee31d7a1954a658ed7022213b426087d110be10bc30582331b315c3621893370a0e343c23f8ee28137026c050881e887b16ec2dc843cae174cf4b81570989c610c2b81c5b70b72044426056ffadfe3a44b81956aae0f046c0115705874a586ab81d6ff0a1e3a42b80c1b3269d5bfe23e847b08de343c7718ebd2dfb010cb7e487b896621ec40856fd836a4d3aa48c60b29210a9e309805710b60a9c91c9426a573086c95c45cd841a1732b7dc6cb0aa15be620586eb0f490d9636e879906ca08d417a56f78cfe5a62540d35715024a4c64a95f12a15540e0559502addf01b4b7756f58c7617fab79c6e90e4d5bc63e3867d0bae077c24d5205801a006c0625013a40a095a7f3cfe706ae0d048095331816e4cc2b77c627089d50965d786c31759424e1e394249fcf3f9c1a19092addb19fc92896dfadbe0bc2b75c5ed0c915ba69e183289893312436386c318555b9e00880e304aa4942357c6b30d5e1e92b72c6ed0f4a1acc29a56e3aa0a48fcb70c0e324855b7e07182b8adbb4b7430d8a6b00da4942b6dc29104595b6630e8254adaf1aa435387a4adab0a2c98456d38e36595ab68c73907ad4c7e09b8139263d5b3e104830b07ba105a9a0c0d926815b36428885511122284a3a8165191a490445856cb8dce1b942ff47f787421fdab64c7c326461b943658726ad8f07b424d56c5862e56d2b61c67d2d7f1f1c34e47f780ea0c44a2f87f725091ede3db96bead8302bc0dd56bf841612c42e754c9841e0384a6481069d73083c75c96958ede06f2a64d69501c236a433e881f0f7e1a74a69861b29923692b4ac0e1255138ee3df88d30f4a1cdc9474cdd9c8e337423e8e3aab3f06f40578d248a6314c40358450a1ab0e64acf4a8181be0eba531ca8114c509aeb4a90d504ee09ac82e538b8ce24e2a5e3c44b178e5af631187a4ad7732dc32156afad5e192ab59c3ef2d655ae69b882f50d122f1aa40d48100464c7c03082f4a1cf096c13790e6ad6f003400a8086ad6b082420b56b387b6302ab58d15922da13cc80356af852e187432156adab36293c18b8baaad570fac1ed8b9695d317cc57456a987d65a9e1f78baead4b25ac4b68022ad4717bc5355005a00a45748bb84f720151fae25487eaad2b4514b4a907ca9b3536420c552f87de1ebca979450ad431974232569f8ca6199a4d5c20d13555a7631d9294ad3718f494a48bd917a50d2058c0b11a154e2e3dc938b08255a6632096938f861a72b48c18b031e400a8b4c4272d21443e7cb82c5221d457e8af8f9708ee45a2648c20d19214bc632d92f0ac9306d4b2456078f82581aaefc7372bbd4cbe37a932ea72b19dc9ca4acb8dda2b2a41dc73b1075588e39b9622abb71bd4aed55bb8c4e56ea6dbc1531b6d50be1fd942e8877107c21d55c980c65722af8c03b2d254ed63d08da1276a041a34bc6972be1435686a825d21155a5e34c8aea96432c84620569584c24332b49d35f01914e5e0a59396ad23187c2ff568f890211ec7d3568d8df645c2b45c00b00260222b43c47b08e2455a5b9cb85046e2dcab42ca07141e12dc4fc56838cb21192b3fcb5709562d52b2fd0ff2cbd59f60068015011159ee0318922aceb2e0411b8b6ea9870104a61566582ce1fdc20856538c3e123474f530180c23d327e4c4751f913dae7b6846f1ed549a6b299269260157deafb9152acc711fc2409158a00b598c80684f12009598e27a84f322c12fb617f831317d9597e842916f04c2434aafbd07f04c2433a5a4c39316914c86afb950500324ba4990565b960a128458752ff8c420942349c6932b694ae632792b902152d865b092fea5e3188497856379e4e451413690cc9dd73bdc1358eeaac4f04bc2e555b795160e9459b520196522ccc5458123166d22fe5a78b55094a2d5a349c8bf0d25040e06f8102a36b2cb41f88adc8d2b4d9445f8694a343428c23b90a6a0d34c84a8250279ede097c7bd4f479dd6098477b4f459ede09b47ae4f3f85b63d125b0d6272c6e56da59fcb3f060a2d8278fc5070ee13c6680f902d09d6409a78ac2751e313c1e8348f1f1e2a3c1c1358f0e9e3f3cfc13b825d1e3d3cfe7a38f3ea0d34684140826904ea41a28d0d1a120be09b484f51a184f2097c8734f4d8c42094a7a3c2611e353d1613692009e073c0c27b84ed23693c0e8d384ef23413c067a28f011e0613ac7824f459e8a13dc2768f4c9e8b3d1c2778f44ac93010c281932ca5ff4bfc79996491e154bfeb2d92ff20b9596e13c825f21a9596679982771e15594e98084ef09ee456aa4cc00b2931592613c82611e312cf617d8b3cac8f30a460a84a5184d590e8668f2704be41f2b1ccb4f093e2d52b1ad10f22a60b0c8455633a8c2151ab16cbb111f204243168a6aac43274425589d69e7b46c4872826d1e79587e340928f17cd581e2cf85d6aa870ba45324ffb844a3fea9f8c11129a12e4e35b93f08d2f1edc34b4aff95fe0fc41ef8b9295ff2b9c1ee8afe971f2e3caa18a9eabdf1524b198546a6931edc9a455e3840a0e9436f8be4abbb) (ReplayFast.packedGroup 6 0x336664184b30f0207343bc85b919b2308c29e8c35156a0e943818c4b11a201bc42b841901ee4e1453a4cd9990600dc68784e3086231ec669c4e30b6e16e42a287c50bae4d2c1088c2f14ea2c2423080b50b1a340c9c78d50999f16347424c8789c652ea641c5b90b76305a48fc4290ac6135448f4c7b89ee13d47424a498f0207340ea8779149131ce2db8c2493f7038424d41459dba13c427a8e8b2ad6355a01bc0370b6e16e44428145185d22162dc85b51861051601b85bb0b72305c01b81450ab6164c21888851a1e157c2e8859508be27ec33e866493f716cc2dc849b03e61e943868c23186e1b0461a48858966343c2dc8ed31d1613ac6114145806e16e42da8145186215842af855b006e12cc68785b30b26174c2e8843113f6123c2468c7b2b4e531c0fb8c7f110a00b46394c7b8b66186c3118c870f4927ee2d9844b178e186c643414590ee00de25985b70b6616d432a8145006e31ec232846b001202942198e8b18fe320c24d89fb0ba630e2641c5b70b6616d43c587930cfa5aec29d8c3898f7051463cc65518f131d6b3686430c36126a01bc1450caa31d401b8c79815211aa63ac5b5028a174c629c5b71871312e3c081cd03aa1de492b4c0f8f32123429a4037828a195423280370a4a303c0f987a10935303e01b85290caa16cc0fb80a51a4500de0a286551a1e16dc01b850b251e31d42758c2493f714b424781f6806f343c0a28655006d24262dd85b70b6a314c29b8c4a806f4a3c63a847d0c0e00dc66041458caa38640a248858c0e3b8c6414145999e19540a2855f0852303c285859b0b321994484888518ee16cc23e8cc124ba14ac4d28da925a522160a28d0f110a181c01b49099a1e303c442850b096605143038d57006f00dc7714885981e166c29c8ccf0ac2157c2ad8655085212cc7698c79110a190cb36861b121122162148c79190616cc44280ef13f531e62da89d1134927ee33e89fb121122166418884981f343c0a2855b181e13dc2758d4d2dfa31d623e8cfc981f333c32a8145085a10a42d985b513ea11f475085b5081231d46cf82bb18f231ec6078d2f076e31f2667cd0f096619540a2855f0ab610a42dd85b30b6a11a4948801b08fa342463a8cfd134a13ac92e86650b321654626491f996e17fa0a2c55f0ab6195421484b31a1e16cc0a284e32a9e3a2c63f8e8109de34dc48f85d10a76165cb5d8be308d219f43d289a518af003400f813c97c70024acb491f923e2f8c48f8d0f0966156c0a2954f1d0213bc69b8c7f1d16157c32a85b30b6a11844e88c570852269491985350c361234925864298af343c0248d770cca1dbc1a98e5a97c716ec2da920918ad247e0a284e30abe195425984311d16247c63f85b30cfa53fa48fcc7f085216ec2d985b513d6269492e41458b7616d40a28c1b028a1f542cc86550cca10a432a84b30ac205143ea85071d1616d44e889a518fe166c29c85b30cfa247c48480ef13f714b42479552934b186437685fe923f157c0a287d50a0e31fc2598e8b0caa10a4442c69b11092426b6395d2910b19f42d985b5196e1e94376852b0bfe36a448447d58b6a309a0a2c55f0ab619542598d0f0b6614dc2e8853b08623a2c63f8e812d7632dc76b8649110a09643ea8c7f1d1610a42d9877924ba37c437686f50a5617fc97d89a51cea27ec48f8dcd17c60512640c52509f2156c69185f509b1317603193c690ef16dc2dc8c2e896721dc2594b798ca619542b2487b8caa17fa43bcd0f10ee10cc025804d0862141c6a8887986ae364243bc433009a012c0238d0f10ee11fc660487786ae11fc66344b3896621ea435c4f727a112ce687847d08f611bc5bc886b1d66317432b88770966320473044b38b7616d43b793e10cda03bc34684b290ef180443b88790f9621f442e843d199e3b5c21780371cd5333e27b84eb1cd532063008ccf1d5e320427b933c990318046678eaf19a63204217885b09f21f2c26e843d0a4a3a52669c3d91baa388c08b83b709f23012667cee3190300e401b8d81277e350262ecc810b6619a433587bf0ede398462e8ccf27860cf47114ccf8cfe50f46fc97011ba9317633485bb18ba19fc33e867b287a59746fc82bf1ba9317633586690f7e18ac34e486b8c0216cc214865529a64a44334866b0cfa1efc9fb800d004a01140218ee31a4a38ec7508c5d29961abc6c885ff0c4621aa62ec5b90b6a3b446a685950b3213dc62e4b798b6633c463a8d030caa19a433587bf0ede1d5c67196ff2a0e33643d2867f16f2334c6679701857e052266cc6b1067a3362b7fc7bf18ea16cc2dc85b50cf61e9431186f12dfe126c052846b1a4616542cc8cfd09d63172b7fc5bb0b7216d4232859518a1541e21485ff043e0894663833919b14fde9a780a12522532406253d199e23acc757933dac923502735c5f50caa3abc74a8db51a8111762dd85b70132193c22e487b90f639ac1198ce89d4319a4335867d0f7e1cdc3d286ed2a0d39ae2db85b51cd63a8461c8473017211fc73c8b0d1d0a19542ce866a9d433a8432a84731cf13a86735866b26be16dc05c847f161616547424e6b8b6e16d45d38ba908e611fc73c8e850caa38662ca866a90f7343c6bb834106a60d5c70c8e5b1a6e046443d80431cd5381e2f6866890f733a46f885bb0b6a1a44ab280f510f5377602197009127)) (q (ReplayFast.packedGroup 6 0x14dc53985d703be0654628853703c2076c0e985b70b663094a0a89c7095e30a433e8c30832b21dc9a581950b7229d20cac5d703b6074c1088c850b72308c05a8037039a1de42dc84fd027e51cc61b8195180d1d1e2db85b9074a2b4a0e9c1d30e8e321a2d5c1850e860f4a0e9c86b0e8e16e42da8ad50e8e21ac2d585b70b6a16e4632803703a62c74098891f18da3694a6d8c770ef9247e1f787450b7221ac2da8747006e16ac09881d3163a16dc63284e30db2247c2d986a90d565b5c6318c77036e31f23bec5b90b6a280c50285b718ca16cc39b96fb2df21e94601870b071634aa0e9c12f030e16e42da8a03140a16dc63284e30efa16cc0e981cd0ef22adc63687372df602341cc8c771a561c2c3d241998732066255bc6bb187921ae3a38ab71b6621aa55ac7370b2a1e940f085d690d700dc35d877d03a607343bc85b916122ad40978c3d10d630dc2ca8cd2987b0fd46374b158c36531a55bc8770e8f16dc3a38ab7162a14ec61e4ab78e8e1e042db81cd03aa1de455b839f2b411d1e3a381df09c600dc626853b0bae316e2ca86da989b1d1c62689d10a4e31343a389d10dd21e440f985b3006e5b5c0f384e329d615a24e8c1f303da16cc3d28c5b084e111c2da89d11491316e29a8563092931363a381ed006e1e64249853508561aac62d853b1899316e3cc874703da124c29a80370d5610ac24881e709c63134aef86d2989b16d4626474798b61d1c6288c7f18f6125c660849a98f700dc3a38c7b0a4a14ac663848d0ed230ba663c737006e16cc3d2876903d215a263dcc5b0e8e314401b8c7b08be31fc38c95551983117c21480370b6a19f44e892aa98ff138c62d854898f7247c40f4c5b8a76138c01b8c5b0db531be2c7938726d9316e62d80370e8e36cc35d8781039a07543bc85950bae4d2c0ed813f0a4a5bc463784af161e318455d4c6f94622894630c12f2e09316e3a3853b18b616542eb934b03b604fc29296f1188a12bc53e4c5b8a76138c464c6db006d1d1e2db8b150a762adc61e839f0b6e30f401b86bb0f021df40e681d50ef2586c37f812f11922c2c460821126be175c61f856f0e8d31463428447093521ee214887a986329243d2881f0dda117c2ff417f82fe008a561c1e7091e15b255fc20f25590516a498104806f05142db85b5006e30e250bc495092e1e642eac1ed0a6912ce0f3856c806f2b0c01b81450966285c21585b5110a27442ea4a178b7216d424a8525186112ce2598ac3028a00dc2da8885157e109c628881f18f6079c50b8c598e6e15b2628cac3006e05144428abf084e16cc2da87a10d02274475044b389661b1c6874c4d93a2154261ac495092e1e4ca014c2f8aca159c3c993889837186c29a4bfd830a4e4a561c1450a9b16ec2da8c1a8967051401b85bb0b7216d45618bfd096631446268c5b09921664a8644b38a9a05142da8c270a7200dc0a28bfd158616d42a4945b0966207c24a81e7084e159c63d8599142d12ce5fe814528b6152401b84b30b661e2c3c987a10cfa1594b5d850718692ff60a28b158b6e16d461c4ac3828a343c2db85b50a9a2b0c63085390d8631ba561c1450a9a343c2dd85b51586313429c86c318b12b0e01b81450a9a16d45618495084e274463d4ac38e8a247a2eac4d50aa115362dc85b51862051601b85b90baa153429e8c7f10d60514611486b989630ba0a2c54d0f8a31fc6d9853d0baa00dc2598d0f0b7616e443581db03ba077c2e9856b0ace05143c8879309ba1c9440f837f15862c545fe839110e921ae2ea85b9156a15343e285d70baa31fc6d9886b190b16e4584486b8a9a14f463f84311a1e1f146d98037025e4c9c4358d3698ff175443b4c4b8f82321261aceb708de3a2a2a6c5d50b72153443b85950b26308c61a8d0f0d8230ba61ac5b9186930be2dc8c368a9b17542db85b9185e00dc62594090a99312e64185d58baa14ec29b843118964d7c3e08c7e990b165498695de98ff00dc2598d0f10d63a2c9a38c7e90d711ec275847d08de21aa63fc037096616cc7458c7f1cf211cc2388ce91d0a1d5c65b87a52d765774b3486ed264531ee24a881f0a4a111c0f38a490ad9312e687853b0a6e312255fd2550929175629d853709661752524c73b0e7e17fa48fc67d2ced21e633e881e806f12cc66c88790a6e14ec01b85d598561e042dd81cd0ef2305455983a50e06312c468806f10ae106407b938514e500de01b8cd910f214dc29d8d09086210a42598d0f0b7616dc2d98c7b0baa1b0448f8ab715622afc48c845f0f821cdc4d285d7268e07843d2491f874a29222eac537086214ec2dd85b7187a307c22f85d50bae1f1c3e086648bab16ec29d8c1f0b6e30f422f89dd0b6607842ea8211123e2c446428cce90f300dc25988791dba33f443c84b319e200dc259887908fe3b72642c4eb09e23b4243cccd9006e343c2d9887908f611fc642933718fe1954a698d4d01425414a69865518fe10a42d985b51d02139c6a0851b046635dc1a98ddd1cb53216674923d086633040268357198d21e601b8d0f190a48f42198d51009a21e2642c0371a1e3a14303847d1a0632141198d9100723b8a642d4d30caa00dc6428cd90b663b446a6c5270ac649743344d4193ea3a82684c4b31dba11ec23f8e8b2672342267ec47b1d1533662da85b919b230c2678d3371a11) (q (ReplayFast.packedGroup 6 0x35de3de87270da21502131cd7704c63642133c2671b9a11dc73a825b1b9539d67bd82731eb939ae24084771d6139a633e967a962f3f9c58b4e618ca2194c3d2495391e20c0c4a94df98c1637e272dc67f1af5396617393d92b11393696685ff0cae490a522ca450612296a543cb1902662a1a71fd3db041e07dc08380bd246138ee328865726c11fbe13987ee96d3504c5c48e3a96bf2d7c2538b689c7748fc1784aad870e2ab2711c6ab09bd118e07284629c331b2c2ff4df980724e742174df1a82648fa556c399155937be67693bb2ac9377637583829bab1f0c0ca4d418cae3502133cdd520c6099c85a4dd584e6096c8784dcd9b9a09cc12d90f89b9b42f413390649b97099c7b74d9981c2036c2344d919aee417c133909e9b03058c3358d7b8f7e1a726bbc27321cd35d664a80c89aaf1e246a8c7990d3935361db8b6c9a83562415a80a305e9118e231881e9a6f037c17a4d35810a00fc14c4d3181c221e2695c6570971343e25794229a132cb452780751529341637a96169a0744dc19f900c962f2c5c85b4cfd8e820f5a25ec05908461f2c3e484bd295133669988a4e8a03140466c4cf18cba157c2354ce9aa064d0c2334ce18bde190a66cc6ab19a7156c26f4ccf86820d4c1ab9010998f331c19f83512301331e81d83392035330612082f4889319f4224849a994b17d436c4c8991022812643c409191132160db94ae99070c748bc4c7f8b824f2a63ec31709521a5263dc0b91b4d31de0ac86f524be0e0c12083b298e7002421944998426028424c87a10d0a578256bc28d268e0bd2563c20f037d15fe01e970681af035c56b84a1158d035e24f80d685fb1ebc0b7857f1b4d03e617e80d101f11c0e134826d0e0531be1a1908c98db08cc0824c698c0632aa633d2ff25b61a72517c2b3014628ba12ec25d04be3c9a632cf15219931867818f1898b734fc3244c55a2c23e6423e917098a72e4ca304c5187660e02627c20527dd313637a85449897312c85990b8989711cc23e90b0987b1e649808380986f195423549f585fe27d261ac63f0bfd30c67268cc4985f57a40fb4c2388fa11dc7544c11a2923e2c23e914e981f17e43354c07875a300e5578b8d963a3e8c7d3846f1f492c7658e919f08e6467258ec47d29112c6e2f98642962f089c7f39183067e410a584c5f90cc92c062fb866495ab17b43214ad38dd60dfa562d3db037508f6a68823c953b102c206831d16d529d65c68391153928166f78409081a29d46af8dcb140a0afcb404ab9ad820aea55ac019001204ea53acdef1cb2357c6e58a75057a2adc6ba4a759bde014455a8ca504ca015c72c8d5f140a372c6708e8f156e35d40158a750f02349255bc40903c207a49df83ff07fa08ccb4a4ab5a7ce39646ba8ce11d1e34d453ac40908165064a744a278f4207cc40f4a0580a20b6c6e54a038e3219223bec2050412289a179c851119622243fa83a5041a1df43d99475029a595417987f728be180402c96cc93eb0e3c11b90cc93a35a447a8818d1f15247e10d80930f9124262558bb2919317042e18592910b221446493371d0d23262e188850b7e23249508eb4919311bc76348859a0a547c75a84731d8d21de0218d7a90d71da43b58fb690471ebc1cd960d25691f5608884ef0d4213123dbc7b7203613ac80b47b789ee13b48c64781812617862f085db0bb2208c15545e184561e0440685e110420aaa3c0ce3f04551df63db92892d891b360bd82110b2e06fa2bcd42f02f24b5c0df855580864faa2a6c5790aa9124636685fe83ab103434387a4832b4c1c34e418384024a5a01bc5b90ef207540e685b70b761e0401b86bb032a12440c18c4f121214ec5628c550a9a318458b454d8b76060c0ca85b7092216e4627853b0a6e153401b45938c36112a0c1c491030614dc3ea41838efa124401b81830a9b4d7c36d41838b2612440ca80370b6621ac3e087371896175c21481db0ad21aac04684310ed64c84a8286550a4e006c05085ff03062ad42a6867b2cb616346a881891a0521ae2c9877d092200dca7c86d30f8e1aa435596028fab0654641477d8922065429d8c828b2712440ca85bb0b72164c29d8c168b2712442ca85931191060e0ca85bb182905fe0c1817e8e8f00ec6cc454d9cd2396c2798d30892315340cac037032a1c54248875d0da912460ca877d0f821f1401b86bb0d5a12443a385370db51d1e3c085b7039a1de42dc8c6918ce1f543a3935a8fab16dc2dc83d907ea0f8458d921b18211d2e3a593ad17e91df62da8c5309231f540ca87870f1600dc35585d1092251cc631877d0e2a15223eac1950f0e1e2c01b86ab0ba21244a398c630efa1f143e086da8efb00dc367877d0f8e368a3bec0370d9e16d428684011602396c23d8e68892300dc28484908bab2c340968ab88ba31254561881e899302d46d34491832a00dc38a85d10a91074e2ea849a832b00dc2488509032a074c3ea44918b6a12440ca8c5289231df42488c2f0a4a30d2248c77d032a13240f3849113a21e4429385688993117c26487370cd513262d980370efa21ac628819503a616d443d84c913e921ae355856903ca07a460796d689931df42d984c90ad207940f48c0f0f4a14ac24d477d910a065601b81950a1216e40e98c23032a00dc28481d318e614ec0ca8c5b006d06560e9934b032a) (ReplayFast.packedGroup 6 0x241c18b83df09910f9e09189f30dfe277c4be8ed313d2109c214935f128e0f9cb34858d017221ac3628fc681f312b4105944d016e227c3f480f8908312dcb0a45798dbe1b842bc47b3893e3b8a3a5c30d26911c0e7548edc8dff048c2a444a5884e10a42159049209a12148224489818612bc05a8fd11f7e53ac1cac4eb1fad09ae214842b28f9048e09189de829f1f042cf934a824724342138911085210ac50b814f09124994346946113a61ecc135874b094a23ac44e88991236240c4e789a1138a232c43883950dc2584caf995e7024637dc37f8601102d1296077891b0e0655ea244c42708562444a30890d13a609ac0a7874b0852285c24484a501de1ecc3a587032af6171c2b889268e072264438889d11961ecc48d89a1138a052c1ca86e12be6579c09189170e0600a4420960f272912263d985b5241e23ac48188990416246c4ed89cf13422714438814b0dc219c406987d3091222a2475d57b289a23aa48bc207294524563018e410c224b2a488c547121b09ac29b89cc91a312b448144a5894a276a456c5a50a351d2e2cc8eb084d75754135935f029d09ae135874b00421094007842b0276243428d86bb0dbe482c3da8cbe8e9714740a7848b8b3e151a135c7b5073e148428e814f0a8e4d7c49f414f8916262c2458a1b12660e7c13585fb0daa109421587b5029e08141f5894d082a568c42a81291142146c2b785a1263228622b9d60b0b11122e3a585fb0bee17c4905848b126224543d4957d118e15cc49585370bca16e445688a9290e2342456c6730cee24b4769891c8ae72454abe88c70f52109c21485b5115a24344d489270e5a22a433786771edd122e488920b0bf61b541f7945110a21fd424585731295244690585fb0daa1ebc0a748d18e5a245a3a5d20b0bf61b543a589310f5e28022b9c9a913fa284450a857328d11d2e2fd86d50f521b0c1f789111d521d2c36f94cd28aa4c1447588d110ae2b8c6d6892b13462c023a5c5fb0bee17c424585e50a6e2824495448b87de1b0c3d4842508564c140a782050ef624ec3a589a90ade146c094857b091524463d48911260a1b7c370898c94130fbc932948a9403514442888550fea22840a7894b13fa26a450a8a110ae64c620a7c021084a003c215818711ee04ec0a749fd89c6109421589fd0a3614dc0948a09029a183a48ac5fb0bee17c4213842b0dbe1b842f2946112291626882907d058a3e221f0c3f313220bec97e856f0ae616244e783e1127d279e1d195fe9353166c1f049a3839e24fa48bc4290856245a4ccc4270856268ca3089e684d7109c215814d029609aa4c6c42708562634a3089989277109c21586df0dc224ea245c427085653d42458a0128c226a263ec67118f93dbe24a891c894b109c21484a517ce27127aec46f227d27f64fe85a112953d1623b91c89b4f0c2c0598da69e3307ac3d24f158dd60df2781c2db2571131e2dc85b7098d1e0601887809417182c11549af8c2a53f2135c9af28c2282a131c26304d53b8e2b888729dbb00742fb82b727ad3166214842b18b13b4e213842911b93b4633f8a80999f16547584cc7999e331a763c36f04a9245e4938bfd122d3ade214842b13622ff44e74eb59e8a09e4813493b927651844a24eb3a26a45dc1a090889d6310a4215950c9d5f165c1f04ea98d12109c21480eb09393a860f281dd037d27c627790409243109c214867d0939237633e84948f5b4fe449f43e182f650521c5c4250852250c1f0838b13ee1eb4a3c89051f2a0c2c4ba47ad871627dc9af8b0087170bcc0f388dd120a0e2c0bd89f302f205ac3dd820b0b6e26dc4ba96cf10aa1eb40ec48dd92ea0bcc0bd89f302f226dc00e85f7057232444cb93570fd717dc33443e185e605ec4f98179136e079c00e85f707c227dc4ba82b91922265c9a2866887c317dc1f094790cd10f8617980af02f226dc0f383e112091eb63d6892087c30e2c213842926be4fe424b89ff13f227941f087ea8717109c21480d101a60e2a3d6c4270856052c0a685788e9b03ac9124579934e51844f8438b93ca48944cb42f38042003c75082f313fe0fbc010800f071627dc1088141037d0e2e2fd82f30db227fca0a89f30ae6474c3d685730e5a08cc3a690ab11ba0d3442b8dac85e717ec2fb838b0dae0bcc39c87710f7e19a2179c5fb00420cb42fd838b0dae27f4010800f084e10ac4908141073e070c0df823303f2083c1088e85242224144fb83ad17ea518417989f0871750544f985fb0042003c2bc89a7065650bc4db831d124205041c581bf042227dc1ed8dad0fef50fc1dd45798bf600843fb832d0e72008400781410af13a860a081c28fef109c215946113e200840078921028206fc0ee87f715a60e9c4ac45798dd61ef40e180210ee215e44ac83a71d4206fc0ee838115a60904aa2943d28953a860f281792a8a2b4a2bcc7bd0ee22484213842b28c227c437580210fee15e40df954503ca1c741bf47f7829a083c10889050fee27da520c30b14813a5686a8af295e32f4caff8af09d1f0c445274e8ba366430c1a291ce9d0b3a141a98cc69d0b3a147f7833d1fc13a1619d83552131158e3d285631d093a1e3b187570f493a1635784de9d034cfc34e4e759cea0e0273cc7bf1a7d39d631186f5298d37363ac8d3e9b97478c82884ed23f5364657095ff16ed)))) (q (q (ReplayFast.packedGroup 6 0x264411b841b21ea09fc868441b93b64c544c884271b5227141f389a1046e23a4212841b085243c4300844288530f9c4d082370bf600842148607088643e422a8eb7063a0cac86e4443846e0e4c06186f90c2218c413f88af26821f2c418955b0885106e06186f908361094214842b21f6440488190f308ae116430886030c6222bc25e88a687cf030c1f383a7001e005c04480c307ce0e9c00780cb0e4a1c8c4ab8b6126364cd44ed44898f7626aa243c90312ae01d448d43e787ce008400b801d001e5a921f3c3e7263a0e4c4ab8309045241f21f3c0c30dd6109c215946112da276c320838b27520f9c24384891aee0f844f1448993a6121e2fb87fc87cf0e4c00e8425001e10a40628b8c877b3b9c63040d381a64f4a1cac68d0fd503ee481820911a21eec2e780fb113e27143f48ea910b226421c9c39912350e2e3e186410e4d0596b79854081f7034c25380fb02c90bce12e8c6485bb1e4c3b8426b8dd60e020c1c72b0e5217aa097c9cd096e3ada061c26b0fd604bc76980c324c9048e23e83928187030c0978183024617ec214842b05ba0bcc23e838b1f9653ac1c9c4eb1f9d0e2e24380c285e710a421282dd085647649af80c30306048c2fd8021001e53ac8ee84ef028640f216ec12f26be030c0c181230bf60084212800f085611bc23984871f8253ac7e284ef027a3d5a061c2dd025e1fac00e8425001e10a48ed86ff26be51e40618fcd08de3f0a16ec1830ade16042bb83bd1d622832097c12f0306048c2fd82f30dae0b72179c425085210ac8eb84eb23dd0b7621491f4825f04bc16e854b1d6d0b7637f87eb1da6060c4ef81230bf60b7436982f30d820e2c00e800f072651e49fc80c28727109421585af036a372a1c5c42507260e2a179ca1308aa27ba16ec12f0fd61bfc76982f30306048c2fd82dd0b46121c1f394eb08aa251c1ca897c890f168cb3443e78fd63b4c2d189410306048c2fd94eb12e20e5605c838a85e726f422a89b485bb1faca3c83bd0306048c010801d084a003c9fc80c305e60b743b58143072a13ac4f842dd8fd61ce43e382dd0ee10ef63f581830ade16343d64395a3d211dc7ee439388ee478a1c5c42508560e4a1b0d1ad1f510bce2128429085647dc8f284771fb10b7609185fb0dad061e3c88770830704bc4ef8123136e0b744ff818313f21ec40c3830d12e9061e215842917fa27cc0c382f31285061e0c383fb06c20e2c4cb85a31d5227dc4f28975041a19c43a5436187f6061c1c585a313ee15bc25585c7113221c4215842917fa27cc6fb870313c90bce1c489748307277c3da8123085610a409789b717fa27cc4ba82f3128605bc2be83f101720e246d3818305f6058c48289f71502265a179c12312ea0b744ff842b085204bc4db8bfd13e613244ef801d0bee05e41fd93d7285e0bcc15b831b0ade168c754867f13ee279498c8455113a20f41ca8309061625644828d37046a09041b089a6872b10a41f5914c871305bc2be83f118f50b763a2826a825f04bc135c5f70cd5064e3178be4825f04bc66786fe825f0f9c37f87c102460074007842708524d7c0c985d72696077c0618497025e250c4a088ef0aee115425191f0825f048c2be812f120a279405a84a31fa504be1ef857d13be17ec2fb85f1025e0b742f2826b12390b763da83a52c4d064e1ca83890ade1bfc9af83e70e6216dc4ef8123084e10a421581931d521ed416e894913da04bc22a8deb140e5a1442586df23d647bc24388aa85bb277c0c987b51d5210341ca856f0dfe4d7c1f385bd024617ec768867f0ede53ac74382dd128223bc49b84a301a64eaa16ec3b5003a17dc15c89df0f6a3aa42fd85f103fe0f7c09784890dee21545fa838507464ffc4a896cf11e5064e1c4856f0dfe4d7c1f38193133e24e476989951bd62254400964d12c1064e1c4856f0dfe4d7c1f389df0326252449d8ed3128219dc3da889083270e541c4856f07ce277c0ff83df13b63b4c09789cd0f6a05cc39885b70dbe235c44a884b10ae2124455841705ba0ef2097c3df03fe277c3da8173084e10aca3089ad082a21543ff884b032637ac097891c872b0e242b786ff26be0f9c09189f912863b4c4f28deb112a2004b268974871315bc1f389df0246109c21487b1071213241ca866f0ce212544f244c993be048c213842b0af10e5639885b7084e10a44548891117227947548be7132e343c482438993be1ec42b786ff26be0f9c39885b7084e10a4215838912760e5445588911096250446b8a1712890e5621384290cde19c424a894087273efc1ca8fd08713277c346856f07ce05cc39881230bf607fc1ef83890ede53ac244884710aa0ef49b28bf505460c5c1899207070a0e4c47993ff11f912261ef8731084a10ac2644389884e10a45f383df03fe15bc1f389df091202bc1c487f90ff6223c4278deb11ae2fd41c9899889131bfc10983df13be1ec42b783e70e6216f409185fb084a10ac3b794eb09124dac42a84c98ffe212c988854d025213bc8e844898852109c5f3868d0ade17dc2f883051442041c9da81f301be3a1c4ca86dd0ce222421f3c3e7141e1bfc213842926be1f044ef87b1128e048c4f9858d099212245f389e9094217ec212842b0ede53ac1ef91cb237a13ac8e74489928e048c4f985fb003a1094007842b0912241a264c16d2696) (q (ReplayFast.packedGroup 6 0xdc6c345c7806e33da2d7c0371d5515de01b8ec08ab300dc767454d806e3a6a1c6c5fd17210d661c683588a43587c4fd442b874a14820ccc20503310fe632d8af887730e945ea435b8b020d6a192c39911ed0c761fc889a860717bcb3742e18f523bea16fc3a514dd0b46377832484530e44a42420b85e6417483e82691e1502ce60784b70166082c152896a8417082c5308225285e006c1ec89bf041a4da4112942f2992298418e420b8bfa17e42f98b95096e0894a1780b3054a08a447f9205043e02dc7b040b384b2005410f822104460034059906b2192097c0438f2081670894a17801b07b212dc53094c9041602cc45e896e81670894a178a612992082c11480b28417006c1ec84b7137e27ac1cb93c1105e20b4422884d0b8e10443b9937c8167006c1ec82d0803712dc11182df05c20ee422c82df0166303c25b801b29924d7c4bf88f5041612b418193688037303c05985f9003611a4b1182df096e0884111896f12f6115489190eb05b645321dcc67127990b861128223181e4c2c170896705be481421542e1816608941118c0f26160ee42a6935f05c115361128223181e4c2c059854d26be26fa2a6c4b7044a088c607930b07722704182867305be083434a43b9844a088c607930b05be02cc25b801b0bf22984a6489bf08d20c744b3962305f626ec2b89354863b26fc24f89b285c7038440f42e1938212ac4df42df87b608941118c0f26160fac4b341fd9efa0b0c7b041d9895e02dc3f6416d810a0a72060d583125d02ce05982250446303c985893d0dfe03040b684b7054a24d20b6c225043e088c88a86e320dd030600f800d027502ce05982250446303c985801b001a030447a85770b5d030616f82250446303c98584b70bfa007c00d85f9001a57742f889670a9a4fb44b7846908b2299ca3c8973247615bc2ca897b09be1da422a88732376048c8e240b38dfe03bc00d800d03b2030417080b302da258c0a5890e82db02cc0b681d9096e0c0c37f81fd01a203bc112801b044200340608963016a3e747ba8ce306be17ea0ecc6ff03fa03bc1128223181e4c2c25b801b0442003468280c105c60c740ec85b91b8e26e41528976863b0b840598977029a243a059c1fd096e03440598e5085c3303c112822326160b82171cc0f044a088c985816d05c310ac4b341d9896e0c0c068822504421f4c0ec884d10665ad420887770f6a0e141718f1513860a944c242df8bd608941118c0f261612dc11085590be2259c49a897f02da080437f85e5219e0ee417082df063a173c4b146ff844a088c607930b0a99173e2da822504421eeca1a8855109a07642e788a88be308941118c0f26161534aee842a8ab317ac2ac82bf057a17c22acc4b7044a088c607930b126a25fc0a48d930a9a0c144c185fd0bf217cc48785592d32261a2f5c2250446303c985821f0a9a4454837801f001a0cfc09d85ea8dc70cfc7fc467185f612da2fdcea5082117de1ed8387190517c625b821f0442088c83f906f05b641822f5c4b70442088c8018ff905b63fca2f2c4b7044a08841119115225e0b6c86d45e1806e39922e7c6dd1739171e20b9435125116be060842a8af35b441fe457791fe0f7c476454d8a9a24d41ef89668a9b0f741f8893c8a273ad47a38ee88993082463e44bd843e08842f986470e4a0a5a25bc98f094b0884111926308b1121e02d85e088b317e4334442b843e088c215844308af3d9c160906e88870af41658f808857087c1119442830b1cdc3b84071830a01c20acc00f01c2102c0ac86f51e3a18b4650809d020d10a610885a10379109e00680150109109619083d68837187414692f287cf14949b843e387a60f3c32f8e2e87c31c2438a87a4872b06d4050938e8727144c91d418b8cfe30f20b9c6130c0a098431a416f8c16180c845416b8f861c9434e416782ce5a1c8b3846f22b9059e8b2916d08ea4562097d21722a903ee007873d0e825bd206cc0f3120103364e892e6818719f4b4940739f6a47340c5903480e30894111874307ad00860ac86f52ba50076303842e801f0e54007401789c65312007c91b13b601c44c8800f019a036449089c4801f01cc4e985b5003a008400b800f2d4a0f9c4d085fb0656052c10380c313c604bc49f942f01f60f8c4d8412f872604b4a02816b02de31644e740fb87ce26842fd8021065610aca178da51362273c0b988052835030e03989d3003a008400b800f2d4a01c41f0407380e200742fb82b70042005c00796a513220f9c4d089db0bf60cac061853b1da614f44e6891b138a05044e48131094a12dc09789cf076a0c7415283e3199e3abc202911480e3030c03896f713b501c600b800f01120f9c4ab807100e603ec00b85f104aa242c3238b612546041207dc903002e17c412a931505fe2642039c9db00e2255c00b83e70be209541c980c3084e26844818da9262a27144c880d90cee08dc1728831105a20f4426946d1176273429d89d280e30f9c4d0800f002e03bc043895700e20f9c1c983111e4e0c44061871d001e005c07780870726030c0108425085603ec10489d30a7614f448d89cd13922efc0b386e31e021fcc09e88871d5e21044e7407187ce121c03889db002e17c412a931512ae26844fa899080e3121c00b83e70be2095406184270e3a1c944ed89571236268498a807300e2) (ReplayFast.packedGroup 6 0x1564c680550716259e143822c87170e2c02a81f1070a1e6c1c08cb887170e143cd81f1131608d41c0898d00aa1f743cf81f503c608b4119810105ea2abc1c58b2712cd262e4c68055045a4efc1438dbd069e346a3c6c00704a501564c68d0b1b5656ac1a7878d0162043caaf95411d26390443187e126760e144c5805519791e364cc879b070a1e3439381f1046a4e8a4ccc98d2b560cd41a38235070a254c44285bd0b7e14244cc8e8d1c2926663cd81f107021ab44cbc32b001648da4c8c953132222124c7c50b199526364a988850b7a16fc4c6898f132e366c1a48d73036e56b24cbc98d131e0d341a28e71132b254ca928884931b26344a988850162264628488fe931b26341c2821712a622144c7876d2582142438c8d1f06960cd46b586ad0db1263e4c78d9b069e34524c7c34b069a35724c6c3850f3607c411a838112a622142de85bf131a142c4c7834d068a5484738498f931a254c4428d9b0692564c6b9498d870a254c44288692a8e558c6b583311ae50156140802900f601f402a498b9cae35740b08cbc842f085c4c58d2d068a34ca4c5c34b06a238e210bcd6f042e34524c3c2652a7d259e2de85c312cd25fe1cb8399151925f601e813a92e725cc73883391c6925ee30e864692eb242c6d5497386820d4c70a49598b7e1704095952912b2353a4b8c5bd0b821c942a3496f8d421a8c6c6953b1ad525b695e851a92cf483c7004961874653c247fc71925e9083610686df11fd257639283b292b75474731405580ae01524acced906ae3632095c12b1aba34541a08d26825704ac71a833f1b3525562fa866892a7547c4a989551d5a4cdc23f8cf292af015c02c805492ab39ec23d8eac92a711d423c84711cfe4cdc67c4951800e392a4a7c6010c0a366a4a6ce832a76386a4a5cbdb0b0a2f824a4c4df0d561ccc3b84947881216f43e087390c3d1c061cf8700928b081411493e3029608d4315961105bd250e2ca934a927712849c5492da666590412949198f5e164405a81988e5716142e644279a6a022a180c03b278e008c07f8afc82db044427684c281b313ec21840718e3604d200ac0152d6e01c425b82d901b224b40b640d9802a01c4902872b0e920364180401588b2087c11080150c82109a478c4b7044a087c110808711e20b6c82f90e90682436200ac919075a0054006893a923308841128d0500360f6400a821f001a021414d862b12322774af189ca8eef1e1c3df877692833d947d683411f3524fe1ab900e92270e1c48949399bae203440792390f9e36e41ae893291e3089410f8223222641b41a0911c8fe734141d64749844a087c397d13322e217f61a090848603089410f82f99ec23e1c1a08f988417052c3f6416d844a087c49b4087844a087c8a3907d068244b2038c939010e01c425b816d05f1021e038893902da0c02038c01b0bfa01c40b692c280e300540068071010e1fcc105871b0f6101c647886bb00360f6449e895d0f5e5ad442788c10e921cb4397895b00e2255249ec76b003524ee042898882db005410f8221001a1c7438c816c8417087c110820a9273006c2fe92c2926f3c2c79a8f24926752ac31a4931844a087c096892fa01a3ffc1a08fde925b0bfc4a94301896e0b641808952884f109c14d42fd816a0bf2495c1e903c2567a472c06b11c924a642c81bc8cc302ac33082b6924f42bc1a19090924303a4011491d873251a248dd63b0616037c51d44a98952573a48bc2730c0a00ac488c05901ee4b8c69d490d8caa186c21980070012113c228846b091a23ac476925d0f4a190c3de8da292170a4495745058a0a1aac38d86d6920f044426243c987921002482c09d1335240e3cc878b0e4d24062ff88d30c8521960988399029a57d420846398c82030a31bc865135d176631c85d90c6d187e30f96bc91ff0e6c76a400f801e375247ec00f1c7d23de0078e4c91eb003c70c48f3801e505a2bfc00f0afd23be0078c348923003c2484747801e1d1a476c00f149123ae00789a482ff003c0bf48e9801e2b120cac00f03292386007948091af003c98f48d1801e4f72466c00f27b522f6007969a9177003cb4e48b9801e5b22455c00f2d9522a600796fa913f003cb7a489d801e3fea44dc00f1fd9226600793de8aa3003c2a84895801e2b92448c00f18bd223e0078ac0910f003ca3b4873801e51c2438c00f259921ae00794488497003c1254859801e4fca425c00f264521260079306908f003c4704845801e2332420c00f256520ce007929c838b003c0e24831801e4a52417c00f2461201600792329003003c9134023801e008a2ffc00f0bfd1ff63fe82bd1f091ff683b82c11ed91fee91f8ce92d065b823fccc6f20f51fce10f822116c20964b3e47ed840a59923f5c3b1169615ca3f4c7930d391f4e0f48f188f6317cc32447ad844a08846ee477d87b23a1217ec3f505f9097612d825c854f09a4153442b807252421fcc7b508550d6e57d83f8840f081c1ad430389960c0a3bbcd6900350b462fe82d0884b05f421247738072282a224c0e908911d2e33f8cc08e8314342184731841a1df2395c94f096d1ca66c984b68e2b027c84944638d02118a01bc0371a8d1c0e01b8dfe8dff00dc73e46e3806e32ca34ac0371d9117ee01b8ec48bf300dc6d845f1806e389a2f5c0371c91179601b8dda8b9f))) (q (ReplayFast.packedGroup 6 0x144204393800a49621c5c00524b90aa60029282847b0014927421d800a491a08ac0050229085e00287a483ef00140fb41f5870a233c6a2965883e31ea4b2541eb969e2cec5aa8b4d0f662d4a0aec00511ca113a095cf75050a3bca087c061051a4dea058c4b116b901562f7864680a7203c3e78c8c805f1c94b6a400582ba015401796db1a16001430181f100a608b412c955f11aa21743e78932800b00bc02a8005012207d43cf82f5246e002441396db1a16014c4a9888503d606e4aa08d49021e170c2df951d016204ac7498df3129a39ec6e786010d42108c1608f0283e30154017822d0b7a17041d3854682bb00bc0029541246e001c4a988850ede34fc95881f10cd6193402a96db0122043c10c8d0b2b82557c4ba898d016204ac65e8cad02ba32a4350891483e3107420f8e7683d725cc002415d8b8216fc64e9529196900be0028953110a56a4058800507b201544ac815d005e366c68a95310df21c94685894f1b12014c08884ef12de07c46bc8e4110b6217c42e887d116e1f3c48384c30d9218c428f81ea83e3254c44285c30a0e2b2460a84851b0507ae3d5872d12a616cc34792ce82e305c441f41e3aaea26ba017c055005e0d5c4b88d1e805f254c44285bd0b82558402a89710162342c01782731c1900be05881e31a16357401793031c8221743e780532a4e4b420aec02f016217042e1815d03e2114c4649557021e342c68f81eb04be014c4a78357006a55fc0f1930311aa35fc706415d816225642118953110a17042e18d9b12de35f42a78d151192555c27781111a16324c4a7826d12ae00a410b885b11aa35e4283815c842f08643e4808f00a6086491c88a70f92200c15482d9104e35920f8c0b11a7a0d5c75341eb816232f41ab8c8e83c702c474983571a710256015809507d102c64ca8004812b4a9c0af4005800a254c4428509000a556402a4005800a02546cd8e7106a204ac71a8d5d0232254c442850b296a546c6884095812a02c20afc02b00ae097c03d40b1800a35cc1ab8d3312a62214a8d8e9119c902560028953110a0d4c1aa8d152a3656bc664402f92a6221425a95992b0e2562002c12b12a622140f880052b3254ec71a400583e201540958953110a001471a8e2b2b8232740178d0b016202546dd8e1a812b09b4029805512ea04ac69380290c0613b446a8d7f1bcd00be02a812b05224af40658e1b008a336c2df85c32a3a11dc712400583e201543ca81eb0b7e170c04a83d5000a0a4495e80cb0012002c022832d2a8a17d46888e9308da11dc75f40058f2a07ac04a83d5000a07c44a988850b7e170c68595ab03c60e2c017804d2a3a0e4c75f871b197900bead5802f0716342c02a897502be3b646f18cbd1d264c0c21181110436024c4ab934d11a9078e3ca81eb012a0f540f8815f046634420afc05512a622143568216812b00140f8805512ea078c0f58233037608f468595ab00a6057cae080b1045a096404a8cd5191633fc014821d19d6180c2768d7f11a902560fa805503c65704119810104b2552404a8caf12a6221423b8dbb195102560588d0b00a656acaa489570eda02546fd476dab56062416680f11459025604a8421005e08d40fa879f05ea08643568e0502221f3440c880882bf08cc151805502be344438d95c119791c6e0c4802f012a3b64088842300aa255c38d82831b7a383410c82cd0fc51c6e95e84771d2508f6b6d8054800b07c402a897512a622147338d331ce2108c08886ad000a1c6c9fe40058eda08cc67295491cc6025402a89751a6607c473895c1194600a43568d0b0162014c4ab826d043208f400282d9103a2026a13835d06561e6e00c88268edb07c473886ad00aa254c442879503d60f5410bd5450652002c06583a7285107c60f895ab06aa085c1198ce48717570402a42178b7e170402a8975071654a40f895ab06aa399c08886a10846342c3008053005e085c6e4821b01261db4404800512ae5704651476d8b7e170c327895a842f07c4ad58355042e550472e421783e256ac1aa9549042d0e2e0958e1506aa349a0f8c0550522032c02292bd03e20d5472e8ce50b7e170ca8e821788ee398a0f8c0550522032c0228975257a16fc2e18d391986547423b8d4280ab01540f88e57042e38e41a983551ade4efc696421780aa16fc2e182171ade08cc66f951d1c8a550423b8e3c842f085c02a81f11cae16fc4a988850b7a0d5c6e98d2c842f254c3b7888483e301540958e1112a622140f8879b132202c411a838110d20e2c10b876d0d5a254c44285090db10e2e02a812b1c221ab43cd81f1132202c411a8381132d04ae095833b0672015419e890b071635bcad58d2d12a6221428b88fe921735746cd890b1b550e2e4a9888507161c6c28492f48717254c44285bd0b7e56ac68f951b0a2e56e4664412b80aa0e2c1a1812b1c72570c738412b871604ac02a83431cae26564a988850eda552a095c38b02520c6c4a98885025657041c58953110a3a244ca8d0b068632f411682831b7a38341198d1113325504749499981e23cfc23b815e932b5b6c094831b12a604ac442438b863601544a9888507162654696898d02573a24095498dadb6347a4c5c0072815242e72b890b1b3525ce4a988850b7a16fcac7438b80aa38e4699838b12e635cc48595aa871734cc02a952b1c71) (q (ReplayFast.packedGroup 6 0xb4b1d8259051618f482d805700f21f5c3e589b715fe083c05e93832c5a54144e59072936f006c4db423981121bec0579337065e50f436283e32b7e18ac0ac906f14be03bc4e48f11005a58ec12c828b0c7a1904830805705b601e45ef87d724723be411c90a52c5a07e49f149c987c605644e2c2952c7526d6a84845692971e7c2ff43e39296022437d943d266e1b14057832f14be26d415f90791e12180c016963b0536022415f8f0904fe05642e488f9122241cc31394d72c5a0d9c10783e315fd26d6adf963b0112252c78886fb287a4cdc36290ad14be03bc8378f3f20c217244e489b492971beca1e8a5f0b92022499b86c5015e0cbc0ac894b057e41e434886032b7e58ec12c828920b6184c31988af0f9627146d4907329de272e2209074938b58ec03f95bf007603f407f943d003639a434e8787135648bc227845115fe026c468494b8df650f452f85c901124cdc3628159070a41bcadf963b051226d48308e6905b61a743df87c7129626e6a348bda935717b42f7800f1b011bee52f808908ae1bec41380a3020e083c1f882fb15e91bee0448457104e002437d445788ae0afc1668f5e922f0c2459e46c5a1460afc838408994be245c15e82c902b20224a1e9337223e58ec14a828b1e46432cadf86410b921b144dc40898592110c4138657135600240088089138619a2044c0890209270e34c88270cae350405389a4922f270ca1e8a5f13860af416481590b924cdc88f963b2b7e271414d891713935bbc69886390caa36024e2cdc50036020407e807f08de448ca77934f0c7220fc1d649c385920b2c7dc84432c7619847d98fb502b2297c08282891eea184cadf8d3119da270c45787bf0f961a742208e691f61270e30982c908860b2c3308fb319da22bc3e584411f6234fc74f49a79a7e095a48bc2bd059217248948f23122e4482362c0570c16261c27186c508f644aca5991268ff3015c3098d168df73d9c3308433234105660ac943d0ff2041437d47f982b2209c32b80090022029c15a87f90112269c4dfc6991349269ea8481588ff3056432b82b5104e029c00887f92c760a64adf89a72b7e5a644ddc2fb13751bee0ac86fb146e0a8414b89ab8c3a006c41386570022029c15a85ff242a1cf41e942b38076018415946fb82b249b441344859f663ec42428fb486430d3c85742b39c5e027c2f68321056505664d5801b2c761bec6b8906f05823d9c99b90a314be056415082972b7e42a44df89b4938311bc85349bf8c3a5bbc9b8852b1a620e2c47694d282b31bec4d5906f2c761fe40ac810f20c20b6cadf864113772a8c1d28bde82b31bec4d5906f05823d9c52f90a901fe4cdc851963b053256fc4da815926e126d66d4846f29de429a0acd6ef02b2535a37dd63b1356006c15e84431b8a1bec99b911f14be26d414b861d2b7e1a6434d85c913765bbc9b894d71a62497c32a85c10bfd26d652f89ab057a110c37d85c92b7e4cdc88f8dc5137a36a44da49bd8d3603fc01d932b162a14b42958d310c5a2164910934e937727ec4dad4ef08de448a37dc9ab2c761fe400d95bf0df626d4b4c46fbab7e0af489481630d3a1f1c37d89b985f62f7a37dc6fb22561524288834b1ff126de43583d4936b19ec33c88b90cd526ce23790749363381c32149af896a095a4d6c7a5018926ae20787f893531f0c39c88ab042e0e2c33d88b8934f006c3c98849281e26724d2c01b0c7a1a6c2a785fe8643006c011825702fa0c841f147f98ff20b2415f82cd20da50f47b249a38232008a3fcd09b057a0b2c88c943d1f41152e2a587f893430d2c1a7908c92eb23b44ba499f86964212253c4a714a1266e402853493331d643474997a10a3e4c167914e8c9b04740ad45e986960d3c86144a7894e2e822a5c3571a0513163ee88270ae5129e2538ba888db17a432684c50a9611b2489c3991225121e16d8486932b42748a0825b21c91ff69c880af0ffa4214162910c93230d5c81a498d8b820caa4bac65d08d903ee20480fb042d25ce1a88353201925c60c0817d004525be33e8aea92b71b24a2949599f1a45642399156828b4cdc0a249579aa60f424a9c61b2b4d249e66389271fc912ce22f873f096612724a7c2af03024ecc921406980d201940fb494d83ce4a7c9108681093524ce09286b7297905b6350816c925301641408161005201ea484c4a1121124360cd81f69217145ca5a49079cde0d0470949019202241c82a84f1207d241e27284e720852406829905691ff187420d869b10d617fc377821691fb1d6433548e5814e07da46fc46908ce19742b448d3908a5a7a002c00511c90c0600283008c3f001430f48cf800a24a2464c005120122de002890c87c300141f0488d800a5ba2442c0051cb121660028e608ac700142b14841800a3a1a41fc00511f920760028c2e903300149fa4809800a4932401c005145d075600281d48fc700146ad47cd800a3af23d9c0052dc91e8e00287a28f570014b5d47a5800a2bf2357c0050d5d1e7e00296d68f2b00145e3476d800a404a390c0052df11c6e0028cee8d930014446468f800a32da318c0051c3d170e00294fe8b8300149e145bf800a51022dec005289d047e002811e8b67001442c454f800a4f1228fc005250d0bb600282ec8987001446944b5800a4bba258c00511bd114e002872087d3) (ReplayFast.packedGroup 6 0x29443df96d10b82212a528c9e913ca498c120824514a256c49f3934500ca4d5c9e385732dee2aba528c9e5268627a493196ef048209149a281ed03be079c33f82d9096e1034012840714a24efc119923710d606f400583d70656263435887c30f8e574a528c9e913ca498c12082a114935bdc1d6473d8e7a17fa51ec131120105660038158945f31fc37885fe82cb05942a44a2d8f121f0c6ce4a1ba9da146c293854693cb27944f44a19878e0ffa50bc9c9042d28565128a7d128a29b2509c6af0a35133616c84b7081a0abc1e38023042e049c26684d30ded284647a890292cb23b44b24a0f89fa344a506c11f25d11d9e3b382169417282c27984f5234d282e8d184f7236d28262789028940f187c2274a0187fa101c3b2898d2da127fe37986ef0bfd15ae476817f0ad527f63de82d9096e1c2c0ea88f493f3197410b454f8a9e151a4fbc081019127d62fa86f693e71c2c38b821693e33e9c165909c93df350417849ed8cae17fa4f5d6e31719278e00c815a9397427415e911a939314bc2a3454f85b212dc20682b9100a153a1e2c3c5137f029cac4454f878a07da160c7590eca085a15fc3ad04731c4439182168257515c15b40419c7619aa012c041045a00940209237007e278c0828a5e804b010491b8009004a0a1c4df89e8804b278c0209237007e08e414f89e9020a1a341208235004a4efc1f5954104b227ac9a182bf0582272c2a796ef0c06272448895eb0df203c409592e493d727a432b96f71b0108e60209237001610341418239065e566a4dfd26324a2195cac481e7137d27a619796ac847319fc93192510cae35040f3866b0f7e08e431849e3846601024efc1e103e604224e9d5db0a8d274642c866a85833ebc160911e93973ee4160912893933ec4160912093830bec5ec489b8036226c1ea49b38cd61ccc2ff491baa724d9a488c30b144523ce455872691a702e405b8a30910b464c8ca846f232d1b1642c88410cd5172617a88f303da028c9c082b8847308e49754485890a3ed22d8c0a92a09153e79182c11de5121607a80f11e810b363128ec6857f121415f82cd1efd0dd611a80510b820dd442c85fe825704ac0b08f54890b3e841609118882b16b42d888ed2c7906668df8485237905f618489d082b3004c47040898f760662020c041011205f418695c502b10c3698a832e82b302240be804100360c3420a867f0d36498c928865702b234aa20ac17d011254242a982f0861b05f4044829b061a246c928430d81120cbcac241af83ce077c0df417d808202240d7817d0cfe3254765935701fe26d20bec1af008202242a98c9502fa3b2a164c7910f0e1c9a0becc950076238420680ff26c234ac442817d023a4bac33641af811201040d7861d061a1a6c32693370592031c2a780eb05ce53bc2e489b30d890c360d7861d011210342a988d3047906be0209337059202240d78f11214642a4856802d0c0609fc48890a52dde50349a182b113a506be02081af011219fc34e87c70f0e325472d801b05aa4b1c4e589ab000e0c34a23943113c61722186c67f081a1144b7792451392534a16ac3f307e22c4a0d7c041015e0b240448553035e3c4485490ad01ee09fc3488a7b16ae037c9b0929302120a841518c4103f20e1416a87bb26ba10520d7d6ad008202242a98c95139602fc18641a3835e068c0fb49b38592270415f89b28a9f19fc00d934511ee34ac0bc854e8c9b006c06f864d11ed272e06292c70191193633f935711f2153c695424b81be103405f8179285e16f41258069100a19324dac67f192a00ec470840d003634ac442817d105e047420d83d30f0e1a7222bc5e91fd10c36186845680830b2402083eb1ecd115e1f88b0e80830b2416690a90082041423e89de80830b2402082cd13d2115c32b8089081a26d433f869b1396006c30e85ff0f3e17047b8833d1ec526d616489b48083010404489eb0592115c32b96ad13974944b7681e7137e246a020c2c913d60224a098f6708ae272cb5690a324a210cc020829b1235273632b89cc93d70b2422b865713d2006c30e85ff011210344f596ef26e25034475873d07165ab24f5c2c921523d9c22b8089288e48fc23990a693d30b2422b808913c7195c4e949dfa926428a4e9c9e30cd1272e216923f23410f8e3c9801b007603fc03f889b113a0f4a164c08900360f8c32b89cb0cfe0b2469589d30d36277c928815983ce056248dc3091235277e34d8d2b0cfe195c206801b0c3a23fc2ff854f11f205e406349c998d6170a4d2d19b06ae4072242d1bf13910b2604489cb0cfe0f8c32b82cb0592006c4ef93152dda4944a098f75055e079c12d89d30d3626942a785ff0c32186c93f8467090a0c2c51e49e58cae278e72d866a93bf02244e5867f07c6195c16582c9081a006c4e9869b0c3a17fc3cf85c12439277632b828d11fe515c15c49d38112272c72d89d293b731fc42549d3aa160f8a4e8c30b147527364e68666939f2554a4c94bc939b1034174861d1389272ea8483e2932326448e749c9a39a11d48e149c58c861bee45583e888871d743cf43e3857a0b24044934308864cdc88f94ef224611bc8924047808e0312197ce3b0cd108e61b5898c82b3153c2ff86190c6219aa044d5bf07c602240ac86fb015e50f499b85c90d8a0cbc11c82bf14be03bc4e288f91e12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19042a388a3004a083411984b1052e3254067840d1296511c31e801511ee0b9ca1889111395297e1068a5e92974cdc31e864127c21a6434d80151686175c2a485470a56149442c894b0a352d0e0d680c6942707b492482f4814f029ca7949cd85725bb430e96e691ff23fc1d649c9877e0ca42fa84b891ff0ac41df89ff0705228e37a94008eeb1e7c50947158a8e1bd41d6430b841a0c2c51244b18fba524c451432f8c7a1e4445e89c8841b0834258832f168512c638a820d03d600944e6840d01be1dd498a867f1c76041408388ff0962083c2014bdf814e0ae24e6c20d2c75133e26785ac8e2b2f7c106872903d6009406f8e3b2d2e0bd49b093090e2a28744e64bf58c7603ec1f4840297bf00945ef8be183660c225efc1eb041a2d0c34c869b004a1ca495180af266e34944cc863b17be1bec3354bdf804a07ac1068b430d36266434c8bd58ca62022500c40914012e76ae388f893335bac32489990cd52e4607e811510012c5e3aa87aa90d721ac1eb4ae584660a5a4edc61d0ed927261548404920b216433448fd8c8653ec3b287590f550836106832f041a56fa338c04312090ba617482968aff15fc692811e841b07ac01286410c7a058c10688fd266e19c410781b903660684a3c892b0a8e1a6c3f9807f01fa07dc46889c90eb20e2a3f9c1b928f2151c0d081b3017a02fc1078bb12c5a256c3d989db044208943f9898893b71524011884b2a722b8c28d4671841a07ac3208163004a0c042a3854514ce101a180c69b28a65264aee86410e7a19c4a3c8d2f0d8a14bc1804671a8a65264aee8e550d360c044e486708e7b514ca4c95dd13be23e44ed8d37287a2802154c409042e0aa439e49db8d3618f451e8405108a276a51ec86b071623ac37a825705624d5a4ddc86b18fd23f6119820c8ce30e2c42c88fc841b083408244c58a8e576c557420d83d619040b1828d1a6e0a5410683af01b626ec262420d83d634a43208163051a34dc14a87dd147a19c40f5820d004928f64dd8572841b0f1c32b838b11d6151a0f5c1eb041a58ea451c0af24da228c0678d24914700ecab9926d11464f1a50bc03b138349b406249ab9316507a15ec063043b1efc520821683d726ac10e816303d601fc5728025057a03fc07e869d0f1e1f1c4dcc7bf0a8e101c468c0bd181e234215ec21d02c62b946bd82bc9327285c0fb42bd804a101c10e81eb01022b9415e820f26c61e243e38a21020e0e362a4820f181e34fc4398e9f2ba6507215ecae5043a058c34e421d95ca1f0c0f5808100fe00945ce83a70e3a2f5415e80ff01fa4cdc3b785d70d3a1e8410e86710f861a741c6800e843b0094aae81f7041a526410e815b0a7214a44c98a3d13810e363d080bd11a222741c68540857b2b9410681eb01022e445ce838517aa0af433080250e3a209c3b78663275e0064219961907f604ec3f88b1708f611f417dc46f1f990af6106802507b21dbca3c8433057a1ff423d82fb13712f565728bc78f8623ea5cecb9115ca1f0c0f5807f041a009414c8b530ed62b9410681eb00fe1f0c5c8829916a61c2401283ff055219aa4c9c20d13252e469f381ea96bb1dac333c8590ccd2d4e99287270dd6095a5a0c0bd11a10f1e32f83c69147228c28f4b3d8e8656f258cce170ccd2c063d280c895c71e7c36a4917881607940f68a21107e50f448b49e38022278a520c61f08a21bb442549e9a46e0a6a165d25f26e10af64f482bd05963e0a1e3c3c7056926ae1068a5e922f0f5c20141eb841a297c0828ae51482083c9c194ef004a06e43f493750342277c5d8895b02122b8ca3c80bf041a50f41198729122e2d044d5887304a62d8458083fb03d52c063f4802511f60ffc3e1842507562d2c24f89ca95c7009452081a1017e0834a1e8233017a083c572829b0542088411a805100d2008c11a80510442083401287e913561db45718acf884a0ffa47dc8fb0d392906082820d287a00945678ae5080e0ff439487bf0cc623e44d5869d032a360449687992c0a290257eca071b9a113a500c40707fa280433189ff0c612b3e567810495f71efc2034acfa8a62b94106802504660a6c150823500a2101c3df875915c626ba3f4c7870fd12a1e58c8a87159d1afe15086bf053d2be6002845095eb48dc003800b2a9a113a575c20f03792b9610695be95c700943ac87650ecd2b2625a876c94c31dbc53049e589f610da3b3c23500a20dbc1d38163042d1d6e3ad876689631efc56287590961083610689e515922794197932895934d5c0be4ac58cfe0b6425b840d1583198c3df8759148f27fc10b4a4587fe0c8c4ab42f1881a0bc4921806515812906962948c82b300440ac4a3fa142423c1a18fe28b071ef4390420d841a396ca844309a93259e212ac2d9096e103410b82f513fe189412a420d8612279401283c5080e0ffc157866d1a7e28e41df89e5148e19b433f96bf13ca290499a87c30b0631dc1858a3f041a291251cc2d9096e103406f820f262a07dc0348255105e02fc5104a1d8cfe0b6425b840d0f8622ac10b458386162874522858314712b0625a8254948f0c2c5234aa3842e12d44ff825493d3582483849e593d227940128e5b07fd2a06279890094df240427b91fe94c3077c0f3953c94a303d407b8ee9057a3bb24f2c9e913ca498c122934503ce19fc16c84b7081a) (ReplayFast.packedGroup 6 0x1fc043801b004a0a6411a80510566226c2668777907e4d3c57f873c899b4d5c11a80510fd21332159c9b505650b3e16380fd010201fc043801b004a4cdc167840b107e4d3c3a5c3eb0e7b453c8a482d588de4532167c6990d360b1c1469315287a0a5431e80fd01fe0204043801b05aa0d6c258854f059e51e453486c503ee0f1c29789f50cd5153e0128dbf0586359a167c2cf0a9d12c6012907d058644121adc025210a0b0c88642d5804a2abc89c42cf937a36a2163c08100fe021c00d80251a5236840fe8657058e0b3c3f4832f06b60a2498a8661275e59141e9883f0646162416a8f8b08e645321adc087065e07f416782c70cae0c0c14c82410cc2591469883af10a50cbe0128996859f0a3498a89c2858f0eb419741fd804a0d6c0fe82cf058e41aa0fec02503f90cbe043832e878f198c53388eb0a890e366af882a86b70094a21432f955e0c0e01291391f120b3c83e42078cc620c45234087810e081c63642bd8eb2194c3354207a7ce021e04382070c7253bc1974207820a0af4043864100de01fc31c87e92d321ff41ad8385074e19440128145040e101c1078303020d081e1ec876f28f2431caeb84110fda21545df814b114214e45f88bf7040e2fca1adc6510cf64d5c32093730532240c45c899d0922291436c42bd810e1f0c320802514424cd4b4c835b0cc2083c203876f028a059a06ac6e902b5021e15e8233010e0af41e3935701aa0a8414d8221046a014447c8bb10fd2256c1b987bf0ed61dbc2c4869d0bd251e41b383d711220ff405e80bf286e008a1b9c23500a2256c69f825706ce358206ac2bd01aa19ac32a832fa66e0094180c0c102cd035634c869b057a4cdc04389df0c7a1fcc3b79479010e0af434c873d0a8d021e15e823301020af4aae83c7010e035407e80ff00fe0304a3c83010d3a1e3c4dc4301818251e407e80ff0f42304c0fb40d581fa03fc040807f26e60a6411a80510fd24d5caae81f701aa1efc69f825706e6245a06ac23500a21fa49ab85e9107e0dccabc4087857a021ca3c80c183720352043c295078e4d5c08789d301020af4aae86990d360a5407e80ff004a021c33586530caa34c44c98de90a9e37f2043c699057a4cdc14a863d0ed6021c2a38549060206cc3a54087804a030404342bd820a4f9c1e38025065e1ff415e87c7075e51e434e94c30ca20c0e6cc8714857b0cbc15e867d26c61a741078afa857b0af4144832f14420eb418182250eee12c2181c2bd078e0cbc1d68a211056020403f85470a921bd41818589080e0e3441f45898f7e065215ec32f0fd236841e3882b01024d5c9b98299057a1f1c1d7947904262b24439876f159d0af61978299078e4d5c41587e926e60af4012858910a61ff215ec08100fe36a433e80e129ae0af441f840690a7431c1d2943b188520ae0128dbf288a33423a5c76f1096132c28d45e9846a014412b8dcd135d0cbe1e39357004a0a5408787fd0b120cbca4985e9075e036c01295050e2b256423e846f1f210cbe14a863d144234a434c869b1b5234c49b18b151cea195410780c1065e17fa2f4c025052a16243fe89d30a9f2fec86343c787b2009415183c7015e50f41698ed11056214c2a785e9070a037c1ec8025021207e420845e9878e50f4768854f0bd208cc15045e9878e50f498a8ed1048609146958d5f044628f42a3454fa87a037c04f8657010203fc2a743c7820a0f1c32b829505124c54b0c8a21075a28b4258cd5107050f1e08284b1078e037c72d8107041e101a1e3c07f09620f1c2e4d3e705310f1e32b9619078e357c1118a21009a133612b8e79135d12c632b8d5f044618f434d86990bfe04141468d37078e591463f83af0a8d115e06f874b07590f16a6783ac841b03fc5c84025841a0094acd430b88ae17a41a6905083d718f434c80150bfe50c432a881e82fb170444f40cf8a561252026c9ff06fd0096106817d009a4efc52f80cf03d6083432089cb03d619040128a5f0d32083400a830b0516284c47f89ee861707ac1068a5f0c8201349df8699078a0a5c11a824106150f160ac941e8617009402693bf019e08341ec830b122227c49648a7d045229b2026ca5f03d61a6434d820d002a009402688a3268a498c0f680e70c3a4c24b6c83750e4a2b4a026ca5f041a07ac2589493019e19040269263050e0a2c12089bb0ff901360f5863d0c8212c452f840d0d321a6c10680150cae17fc4a5954f009a0a2c50992510f66077c38a404d804a07ac106801514be12c402686412926033c1ec829704822abc4f892c91429013634d8699081a18f432b85ff0b820f1432096db050e013421b89ef24a217240f680e7099912c610684b102f9228e32b88a30eb22862451c40d0d36287434786488963297c06781eb041a190445184b11397498c3fe828b051a09044ddca511446582a258c1eb0c7a190452f840d0d321a6c1068015004a195c2ff894b09621dd42a485450bae07743d9494b881a1a6434d96dd01d650344dd96b8914707ac31e864114be1a6434d820d002a009414389ef24a2498c15882a903be17fc47584b10e2b175c2a344b18bea3702197c32f18fd033e067820d02f9033e012820d019e4f849fc80c6819f07ac31e8641004a083434c8a5f192a033c023840d27c21a6c00a85490eea17fc258871510b112c60f5869914be)) (q (ReplayFast.packedGroup 6 0x2ea45b78b8117424a1411b89f085c32eb41708ba294db16145d74a5f893e2a5a528c58515412916b188bce947b1ed43d78bd29473127c2c28bb6945b19ac21987371447002461b4a1d87de0fb45794a19a50a21443fa8a9528ba2e9250ad67521c109d650a8a19215a09d47a14a1984ee0a047884a15a332426c13c8f3894032eb44c986df1749104e3da841293e34a6c9a0431d952a2ebc5d4831d15cd15e62bc840693bb2dbc54a8ba1072e08149a0929b0821272e1d183a1153d26f65c0820b1529264e5d6901915cd24765d693e31701245e11a82511123014425a4875952a2e940958ba290cb522c5d4482b9a0a56eca30464d8c3e2be22d9cbaf152a2b9c43a8ba28a9f13ec448412b840a2192043c087045a04aa1bac3a107462af216ac6010ff10b0e8ef91db1f850ace871826d1e7504ae1f5812b266e0b5433187bf0b66006c04380251bda0acc34c88d10c361a3c39e8da90e6e5a82159c2b30b66021c012868d01de454c415891685670b5409582b3266e0dd42a7835b0c9a26f46d482c291a31bec324464d86b64cdc3df869d0cfa0b0ea7782c286eb04ac159935700760b543df85b3010e272c34e87e92602264a16ac12b0b660dd44ee864d287a0fac16a464d8d364c5430e864c85ab16cc01289dd02564cdc8a48375229e41fc043935711a236a4a7782d491a33ca44ef861b2b7658b48678213041e097c4688b55123a2a32161c02505852776043837513960acc2a786991a7e19ac5ea8648939704ac99b85b3004a37b44de8da929de1cf24dec9bd02550dd60958375139650f41f5882ba62a16cc012868d01de20ac3f949cb86ea16cc04380250d1a03bc9ab963507d6245e83f8f290fe6181401595bb0ff2433a1bac2b3122e04ac3f4803b0b6648bc1ba491782560acc2d993570fd200ec043899300c2245a4c9c025220e57dc59d82a5245e2d32159c12b01fe16cca1e82b3262904ae08285b303fa195c1c6801b010e264c3df812b0b66264c3df81fd010e4cd4a2b882682571a644ee93151a82274c09549938b66542c0fe48d196b616145004895881620bc01181f702420e0a3f5cf67215211fc85547ad989627c47b4447188fe11c423d8fbc8b67264c3f58bc70f5a16cc3b794790fd61d643318a1d0f86264c1ec808713be23e45d8869d12b619f47a68afd16c223423d6c9cb0b6704143f587590cc628743e18087112a083c50a840b0dd61c849808da11442041c1c18eb90f5a036c08c85b2912b1fac3ac8663143a1f0c0438a150dd61c8498083fd14420e0c1918894942b1fac3b58993010e1f0c6ab948c91a3021c0128da92c7223420fac1f528cd1fae3f594790ede565460787c71326065248bc0871e9a24b473c869c8fd7245c3f58993010e27d60fa83b328cd245e48b87eb1326021c1ec802513ea021c20587bf158a355c08288f917621a744ad8f4d18a1284e3cf86d29403164456f49f596b62d542c292fc922f021c1d88b4b0fd6264c012868d01de3c9c8a2907d0c0a00ac48b87f9227a48ac86646f1890211f476146298de218a24f8cc4b1ed5276eb4791af08fa3ea216fc14d05bd270e7cc908d058a44424d7cf89228211f489d47eb93961fac510867f010e4c043cc945714ca26ba3f5c9930d3a1efc69f8a211b42355c04394570fd631449bf8a39080d1fae04387eb25e64c5441349939326270c4ef89ba93a722ac07d49c39386272e07f9337010e2e7401d80af28ae1c14064851f036634924e1cd29132626ee34c82bd101126e68409161068244c24dac40903ed264e4c9808718b5264e4c989b5036602bc34d808713721a6ca498d25133126e64ef8998936b264c4da8699173a5774a4c8a0107f926d60438d2b287a0fec562931528a65b624d7cc510fd5265e0128f8d21020b1488449939a521a6c04389989297010c38d49178c0a245a010c0210a8d245e01589168ff309b43fc491784f257aa488d2c7125923fe96e844b000e14e491d465f8cbe085a095c1052dd604aa468d58116a9228e2448b5491370b24b79879490a70e6c5474839a2a63ca413690ce8fe741fc8a98f2904f21fca266d07f22a609e479442c7a4be2aba043c2c7010e4f9c08243dd8492081a1bac3f307ba302a163c233010f0b1c26680870c820a8414d83a7046a014447c8bb12d325bdc4ad899c810f0fac1ba82c70536021c077868d04b200943f9882b80da08d4028801b2dde19f469887e90caa087433547f3a0fe454c794914b0c0a00acaf5437586ea1334163808701de0964012863d05164c5499b943d11f226dc3f9835b15fe083c9c194ef05870b0c841846f21010b0e01282c3221611bc88447f3804a453c83f90cf1e52452402b860b1956138c23d846f22a24534a5994bf01421954691926886eb1334163808705420a5c31e83eb17621a6c3268699266e006c012914f22921fcc1ba804d0caa0b523f9c8390e9723e411a8051041e4b1c4ed44cd820a0b1e0438025058e133431c933729de1d2a266c08703fa133414493150cc20cbc0a280250e291dde83f915506ae400a266c087058e190403f801b05325a64b7b8a211206267456982cf8d5a003a163c08100fe021c00d8025058e03f416787e9266e13341449315287a226c1d6840b0eed1fb607e80ff1b5234c4a6388d1269d133616382cf266e1fa407e80ff0102) (q (ReplayFast.packedGroup 6 0xe9c1318ac885ff17341e3820505fd0f1e5d68b9f29aa28e4a344323ac462f2212ecd3126c64e0ca649350828f0f1c3df814704ba18f43208295075a102c19194790426299c4a185a3020a58b42a2949928c24cbc26f4323828e097432083ad078e0e1431e832300361a64261c40b0f7e081a191c6410c7a021c1ec84c307fa102c315896b1326280436e8d0506462322261c3d9010e5324b178864878f051c12e86410c56021c54a8bad0e022eba179c1290a9509764ae8147828e073c636829a828f0e14043814703f20774109820f1aae09741e38383044a0bcc3df85890d3a0c8c33e962f0d8d0bce0378385010e0bfc1798a9485ff2f341ed8bce85e728f457883db1d2909760378385010e0bcc3df869d0cfa0972179c385010e0c7212ed62f05fd051e12e840b00de0e140438d57078e051c3df84c30d3a19ec33e83b300fe113c4b58a95175a2e543da90d505e64cbc57392731751109610283db87de208a179c7e908161a740ca8a0702924cbc50c414784ba0f1c1c280870bb20a3c03f808105e6051ca3c856f152a2eb43a78bae828f34fc22795950daa355c3f480872c5e17345d48a3d181e01bc98a80871cbe4e940948147029a0e0c31c80db10e6209c212812507fe51843a583db173118e62058107107e2c022e6caa115360fbc2e642f385e64d8a2ecc3b3078f02cc04383a716590bfe54a8b812bca2ea212ec25d07590bce040807f1a6219f49a7869d29921e3c69f87ec846f08dc319425da62a073c040828f010e18e4b4c867b02920974a1e94ef266e059c53480c1136e598439e425d8df2041c04381490cf202cc34681451b321eb48af89590bb208de9dd8772839f021c0598b2c8317062c83e8f0f04ca417a0c5c2f304ba09c41378f1a827701a412940b3831608dc3df80b3039e102c12c8bb105fe1e6433d867f0276084c4a18a67266658b42a28c53070504ee12c818b020a08dc17f92a3010e052433f867b01661efc9bb892d02750bfe12c80b3046e1efc0c58bb1039e1a743d896eb261227fc628418b846e1efc05981cf081609640c58ed11286299c17f93011cd215146298d0485ff51e43df869d2cfa0f1c420418b8166073c12c818b00760bfc3cc867f260221d217fc18b007608dc3df80b3039e102c12c80870d3a524c3ee8e810cc636a494894572d1659f4ab8962f11c203244ff96231082059c3c682ff08aa43dc12d90b885ff0bfc5ba478d85fe2dc20c5c087016609640e782372cfa515c3df840b14424ddc0c5869d29261f74b75930913fe58bc23488410f5a059c12d90ef1ef2120487e42378166073c12c82370f3219ec33f878d11c6084c5d8933318a1238e3c681050166021c11b867b04b2238c4888bad175e2ea44f38ae691c71e3411b80870292041412c92a30cfa04ea3c6c0b3046e19fc12c81cf0f324c043c6803b10eb0ecc471478d846e09640e780b31442062e1d9818a8eab02f405f80228e972644854423784b208dc0598c5a846f1d2c059823704b234fc4fa80410f1a032a3a5c2370e532d8412c822c8df70f0c3d142379a7e021c05989cb04b25afc11b937f2ae2037c01d810704c7083c18e423784b202cc1d98262816708dc34c81cf0dd6102c3a584c3046e18ec12c85830df6006c394875501651d2e1d881ce8d8f2bfc43243b18dd61f0c20589d0846f096411b822d0f86021c34e9335076205140a4867d2602515cb2f95052c5e57c438a441b9a7e4dfa11bc7c3010e1a740a483b1046e14ec29e96a710e90ec63e1869d0cfa021c0a4867b266a096408292a316c208d44888a9713b908de3e1869d0cfa021c99a825926024c4cb17965e827758bc11740b3803e021c006890f016624d409d893083ff055c5a041cf84b207fc1d881cf010e106c11b82ff26124c545b74237839e09640ff83b108361efc043823722825bac9bb962f28f2250caa784650b673d7489d441b8f7e096472d8c6704c507fe12c874b010e4c54b1482590e9607fc0438237039e1c94386863b1bd216cc261967d0d321bea114d62f228107fe12c83a904c5073e12c841b0762073c04382291da21f1c63382630c561b1c17f8b4516f62b845b581ff27c91b1e12c8229010e08dc0e7841b07623b443e38c670b6601bc50e89bc8b67096408292a32c8508a620d81cf010e08a436380410b652656a2981048b670bfc12c85b28d8f08a4043823714da4b7a2d9cb4516f6279c57042298836073c0438a450451106e0e78087046e106c29e85b2883709643a59315039e021c11b86c704b21d2c20d8263010e08dc3868575132a073cb21967d143a37a43e18087227259445fa474b8f86088463393570cfe38ec99a89d31399106e392841a8d8f0bfc6c88b4488374c543e18087046e1a740a4867d13e10e866c58d3084c709642ba8262839f073c04396a6871f106c3a541cf841e021c11b825907520e841c794791da21f1c0e78db3257e319c36381b926c6041c08280db086a2942363c259227243848cd8b450d8e2dca1c7c3a1071e08a21d0c259010e08dc1d487c3074251e47688db318ce28540a2820f03724d8c08380db14a3119c5c643a1810e08dc56f438f810e2b3c11bc3a1071e2a4a114c08715362f345c58229046a08dc98a8b768b9b294452f85cc95bf2ea40438acf94da51a254bc3ed15cd2a3e3cf86d693e3) (ReplayFast.packedGroup 6 0x196432e823889b7156c26d49599f7e11e48eb46c993423f7c1a6900c84fb0d54846403180621ec4a49897f171900c64bf803084df0e64545426784fa09bc8604031a92600c20acc14902b2071a018cb8d07661c7441189592626022c6948da114421b24018826717191b26b4586c90115099e1d9871d04ce0ebc06f81c684cf0ea4133967e8fdf0cf41a990948cef0524420403187661be41d480250fe20d9c87f87ad0cee1fbc018817311d31814a8047efa3c223a48f9426784ce1eb41b387ee92d70cfc8994963933e401a4acd4930c711b2697086c912f9253e652866492872474842493d86ae401a49ac1d52ad20bb2429c3970732214a3c0c2db0f0124c61a09132925f0fa4160801a925b046c4be44b5896a427248ed00706ae45c2488c7691631205e20586eb10b11c5e38b881685e70bcc49748e191c21982487cf9322ca11e48b64905a35a3e8a018c039006123ce3de88f291f71ef43b848f78816291a0c4d1cd1fa6062482745ab96d216aa474c4771fa919de33b8f7908ee43da473d34325aa1d32471c4eb22d5224601c889091c3511c91f48db97da2cfa018c031006a3d5a2d5d5030b565372464c799118f1e4c35c855090e3143c21a44a99c0e191a058ca4316be290c25480b085eb21c417a489180663d8243ac75d1209212e8999171108f0d0c80345b38b664502411c0410115206e301952d085d205e385849190b2124207dc7c301f51fce02b89868fdb129447b4781858a1e023f1c01b11d11ec614a895c8f1b0fac50e47738caa28b21c4c02507111d9e252884685a700941694319804a0c62100c20124ed12ce34084b281c7038c4a7474f8f82250a215c02508551cf63318041002a17fa187c2351121076618781d8824711bc091471580221f8a380c04128fd12f625e8b1a8dc309b440b46c7a00241f41ab91468d7f3f7c7fb82c51ea1052601281488cef43bc87684731eed18e638a895922ca11dc7c945d986a20d4c81645cd939656da185c30b28f511c61c0872518a10dee1bf9673105d0136026822106f5021e23880868b9313a454091e68b470044129417d8f86089434c817c849b0934928454ba13a37e48cf44b584e646c222bc39b07322b42212c399157909764ed825d08fe3e8a20dc399070e2aaa1eec38707322a9a1e3c39117fd0e3e5a48b6286b304840fb4147810e051a0c0c0190302569217dc6111bdd0b46ae69636858744ec23e8f8884bb276c8d14229864e2b2c19441cf91da1ae20a3cfd323e211dc8ef40b3a3fe29bc9878900810f0b0c8ed82fa8083021c1c7955104520e3c05981cf0082051c043863d0d320bfc26195db0036243c4c2898912ee0f6447342298166073c31e838f0082051c34c822928f2299c2d1876f0a8a006c1d0840915fe38da114c04101661a641c781cf0c7a051c0438a9504520974b178e47078d09760598699071e073c31e804104ba151c0f083a08453087c00d8963130a0f644a240b3871e021caa88147039e4dcc05980410f7e021c34e8d570b12052446d84b501022a5411482d128f2299c2d18be3276e4002059c04106b202ca1e3c54707431efc425883118fd0d663df81471cb61a7433d86bf078e1722059c38f008202cc0438a8b166e2ca404382050f6a1efc34e814908320d64428438f8082051c0598087063a2a2c1cc838e863b19043df831d0d390e3e02081470166021c1c783a128f25afc3b48902871f02cc043838f07431904596438f80821efc0a3808704531a740a4867d04510c7633d8903127a22e2170ca9508362ea2020c041063a021caa8814707ba0e3c17082130742152c212840b0f8e576c37a925f0a6e5184110861d17261adc4768849042d1096043838f063a0f743159273143a2802170c087063a0e3c3e383a1175a0f740a38b8f152a17ac315820508ae14dc51e8b6f175e2e845c0842505c219dc3708db3118e55bc5d3454ba5ba4cac9c64457810e0e3c1ee831d152a08143159273084b287448e438f810e0e3c1cc8a94871f0e3c18e83dd028e02cc0438145084a467c2a4854709c6576c30e810f020a24b41438df92139109604383a12c5d0e3e043831d028e2e3c1ee80b30d1a03bc34d866b1a7e0e8432b962f2236391c8a088590a8e14ac8d4842521ca043c1c7899504ad109616d881a88372eb41b18b8087bb106c0a384b507ba1f1c47d43dd87ba0e6418e808707362a7a1eec41b07ba0a140a2831d028e02cc0438425213a467c2a484e31bf1109620d83dd2b2a10941248221010e58bc43d8d3088370f7420d81051a7e24b220dc41b07b910961ee8147084a115c25acc6d0541115e1ee842500fe269a212cd3f04a10f760a38373063a02cc0438a8b1672109459b43c784ae018435f431d8f860c7447d437385324f9c14f431d8c82073a17fc7bf046a014411083dc84c728bc10b4147828e08d40288385010e073c144828b020a23e45d887e904c61efc72d869d096a256c0a4867d04ae0e9c54a8b6f17422eb410293410f6a50aa131c147039e0a2c3f48289176223e40828283046a0144043868d01de098c1098ed10f8e5afc9c18069287a2b243b3892306e65a9c3f94263839e098cb7b845684c7051c0e7828b051204143f488f9070a021ca1e826324320f5c18e820f27060bfa131c14705160a243f488f9046a01441c280870f86)))) (q (q (ReplayFast.packedGroup 6 0x29e690684af095629e25a2d25b0a352a2e54591c0968702343be4b3fa2b64584273915c8e9b4d0ca81874c966f48643be40e981d2095a594c9eb24a525e6ae884ab12f12bf61b394e295f70cec4c3907a8ecf4d0cb7787672d460bba57cc28325492bce02493ea95e32bc49a9916c95e3598c7c6847b1f252b866068db895bf1fb4568c1e703be06ea567c23500a11db614d83a70ed92b2e7a5908522de09e479740a5814a5412417c9d3028220bc08c8382879b0da41b583cd0fa607da555cc4707ea2c3a553c33b1fd12a8693d92290a352486072892080cb019424d4a9b828e3b7c3f74a978936039461b42dd8f160b720c3c789030d18a6834951c888f111c314412388fa11bc0914907920e35c2549d18708ee3e7a545cf451f75230e00e860711851fbe3f78bea941714ec1d949eb8356067c0fb49d38012526a402c4af14e502b6056880493a353ec6d1856c8247048c7e546458d1e19124ddd41924521ad4a2543cd83ee0f344fa49af8f0e4c324d4c6af25d9222e4459474932b2acc5a8807514e52586255848891cb3d5423b903291a711dc82547ef8fde2fba459c7910f321e74131481b932a0caa3a5c61f0bfd16a661b85a9010d051e3a5814721860d547f447f9834e26b23d1c663135115b6476856c8dc30e6c1c38c0081a72e8c5398c2d01a630521c7c961071d16ae0f381f30c9913165158b2c894f129c1a783372021129e81d83352301121628886d682bb00140fb815d01ca008a212c48501ea03dc77942d1804a593a167caff1f150ace7c5914f01e63ca2134c0a311c9057e08c87a28157057c14f897f015508de89d8f890902450a055c15f053e02aa103d2d915fe3e82055c0ab02be081c0208a47147502ae0af820701561f1c02080c71b664d7c9fc94d327c2221415882330539081e54582b304d211f479e417391a633620afc23702e619040af80ab02e6190431e8297046608dc34c87c700820054557840b040e362c31c423782e60a5c320869901561f1c0208015046609745c686550cd6167c2a28cdd11d61b120b9c0ab05a2010400a87c70d320b3c31d870d02e608da168c853059f1a6402082d1059d0b862c98451002203a461b881e85a30b4405592a3015e1a643e38041018e4fe40da870d1a4a1b12168c2d10d320104167c2cf135d0b46b7580ab0082031c9af866a859f28dca0989ea82e7102c5a3415f804a554207cc509142502ae055815f01f21f0c0b7c1490d39057e05580f90f86010400a815f1e2a1bac167872682bf02ac14f80f90df20104346822d03ea2d1c8a2913b1e4e43340b7907d0c0a00b40b986130dc21fe4459881b05b202dc3ef8f8902be50f409884b12002347489c42b187d63a8a0a8c81f13e203a422840fb89122cca055c0f90156102c78a826b0dd6054434c87c30082005407d87a2815703e4320804101562d1c15840ab81f226ec07c86410f86010400a8b470d320b4417092630cae274c44f8d2b01550b863208041146d0b4634c863b0082005489c870d125e03ecb5942b1881a28dc6f4423787d227420c5c39b084903e6262818b053e0b44596818b05a20a7c020868d004a44ec79390cd228a28ec5aa8b590c0603e4370418b8316291c0208a4f004a26ba0c5c18b004a1a6c34c8041149e08dc9319624846f0054a1e8d2b28260ac425382e11525062e34c8041228250c404d80c5008a062c14b8a2e82df44ec866914520fa05bc3098236815733745c685c1015616aa504ca0b203e28248164363943e296c52b83631495197e6cf865f09712a4e951818b1a124802545c25925463c1a540c0a503ed29be19e8355201d134609b819b000a008a1e5c4d118c50ac615888f713fe0f2c1be4a6d8d9e17fa534cf15168d299e35784d88d53145c3548392946702e405b8a3282770c3c09d4a5f8426040a528c1b5018d28f6b778a3c93f3047419545f7965217dc59549dba426276c4fc91548a331e7c28c4a47a592544c8a04a458d1e17fa521c9ff070128f6aed844b16ce188c1c04a2b817202dc51542f78d120bda51cc76b0cd528be51d84ad16a928b602080c685ef03ac17b4269945a3bac14082691ef50ace15991a48def085c30f86f6945b3eac778826d1ee5287610295b494330d4c8cb4a15804a4502354c6a90ea61b62500c12107a926964d2909a93f30d3483f49f5823a0cb2137c39704dd276e909913884bb09744ed919e93e3154424a49598a164d2a493c4ab0b0a311a169d17f067e40d20a3c35328d5021e043814705a625623bec77d124d279e8dd91bd08e63eba4eec75d0ea223da4e6d50324890b4e2408fc8838f02e41694159836206940fb4031811600c42068041038e00c42058159168e37a20accee10063022c020803101fe1c1428f80630076515c0ac8a690192253499b81669397006c0d98c56937b010418681c6893f240c9b0427d84fa3f7a1acc49f1769047608e8358920321d433645c9a652494451b40b38166240427a85c8936b1ce434749058f3a1e3c3934361a35a0d8448284751f49269e5968bad0c5e2eaa4d0c605277a08aa4cfc02504e637e232cc65908c92656090811d136a0ca24c9c3b30d8f1b2436349918cb211aa4c4d001228e0d0c896498786a20cfc89749858f7a1c9a411c34d22e100c6411928b0061196632c89f892fb05249b081c692ef) (q (ReplayFast.packedGroup 6 0x52436485b293ef27dc018479b808257c43364223806201041118b8b00321e6caf895668f3700c41118b8b04264adc3cd4b8b810221cc400809f075d2de610b836b1119279e4f380849627190431e873d0da92c2e1438293015526d62ff89b509710196a6b806504ad2bf6031941e949720bc5894a1f9496296c4a28a1e888f111c1d0436fadce5622128c36f04a127e65bc82b2939f3d8477782791f2d269e68489a71e6519c6a458bca859b01a41664239820a08e433889cf00820c240da866d1c0e30f24e7cbe10209272655a89f88ce319c4082482f8b2215ec58546718472010402189c9003619c414588f917620c244ad866d017a06d45008187105d19c64e48239008208cc18486710cda083c0da8b6b17620a6c3169219008225e43f749c997c208e611c87250472257e02089b092130c144c1476d8082272497b895e88471ee44844239847204121acc42327e108e611c8c7126be083c6368041053623e45d892c70c5a273c1ac8e070ed90d66020835917f60a6a4e7d35f07f62bf462b82f2847331b44e783a704725264020895517152cde193877c939f08e46368b37053508e611c8c6d0082273c14d423998ee31c41fe873911f25b4404f8c6d0536550c11c4c7798e231b447c829b07fa0eb490c96d1048250f2638c0410cd931be1f88b0c98cf57e45d54c65a29e452423d915098bf51a45d44c5b886214dca914aed8b0e2bb262cc04112f13146b558c50941b010462c45298a5228323ecc025008257b220fc41f00b21f6211fc613047d312e0128c4a98b300940a48bbd1a6e59aa31ad2e30c690d660128359028d315e01283590fe12e0e14192a2831f063c5c149bf937e07f249dc61f08a1236e49d8c28871f192c5bb838f11b64512588cadd162218bc5874c53a916309a5bbcb7716a125f6020897c98a345448a484752299312eb358bbc927724ec60a492f844201b4011468b8d1624ba621c579079d02a60548468987b006c41888fa987322cc29a495f823a257a61acb0f09562c32617cf29219e015c8a48f2918d2454a4fcc8270af1257e4fc895f13192f2602092ad12f12bb65768bc88e7f51cc96a82b90e7e1592553cb0f0b22311a484cb0d071230e21acc90906b22f2a169c2d3212a2a9c8544c2d974e15ec5d74c0f8552057a606d10f2115302e4e681fc86730ce47ff4bfb85062fea600c14919822c9a5ffc24128252ff60a48b27081a085a5fdd21905e51bc63788d0108f633d25bdce4f0281261e801898720fd26365bd898c930300944c047f9818e010c3fc4bf591be159a3a5c8590e9519de934867701652dce27884e522e92c964aa8ede8de7565436a41d58de60752074c0e90939238e20e841f23a912d68a08f8908fe450a13bd17124c2238a133c27704ce12d213bd16f210a09dc8a04b2391ea22ac0ea41418086050258fc30f04ad2c5e842914f06a2401a267c50d086d0ace1598b23164a15ec58f41cf8b5a133c0e74a41a2e613ac8bb494f8ed2253a49cc60512712396472902e8d7f009435f495b92b6254237dd2bb16e50ace2c382b2890b1c6424244a58f82539a17ac4a505e91a163c386fa888f1a1422343cb8b360f2a32dc5172cad0bae32d82ea934708944d149ed844627b24ebc0150082275a4c1c0150082260a49cc26d12712346b4b88d08aff007c2bf49058f122902125c0bd049520fe205883e91ff186c47f489b920a226a3b0c761162d07ae02081ea87c703f41f142d7804a0b5a48ac41f12291bee3c986fa84170e4410547a388121e8a5e8d3c917a12fc61909591242107961909229242102b60f281ed0159233646681c082ef274c0bb9274940304e409b802283130cac500832880e701cc0c44aed8afa2bb2529c0b514a52fbe0a489ef164d273632b91c7275d0bde4e682f697db295c18b8bca86b70d6c8a74beba356467c23b8fa6979f2a044f18c368b2b2e6486b412186560ca409092d8830b1f042ca8184979b37c433042eb85d65912540cc79150230da52ccbcd095612b452c4bcd94ae12bc5e549a58482576a2ecc5ef0dde5a221a2c507037d0c862ec8345134a0c847f249a586920d1c7f745d9934a176485083551fc522ce3c488b2943328647458349069a42a250cce8b143242725e1cbcf17990d161a58345069a40ea253c4a717850cf689c9147067a44b25ead04b08e63d6a5e7cbcf201a0d1c8aa4bcf86920d3c8014bcda272451c1aa9000978f047419342b38b220aca268c495092e1e2c26845ab83be16aa5dfd03721560d5c8e94bb786522ed6205836b10b12e7e40f84970d0a11425ceca79028d2e667f8835720b92e561ab9084831b3c847be80f3221901ce0c68072972745cc80584ef22ed193e327914c972313fcb194b8b86561df24dcc48113712e06005959c93cf57242a243c386d60f0c10b49219242126a091ca8b13ce13ac09191ca96f710241934b77985218bc6154b758b3a534a5b9c0151ba21d1a5b8c63915e2165461b4b6f85360eca5b5c7c1269501de015807696d31d9ca6b4b67851625ea5b1d6b901ce03ac2264b5f9f3e11f48c1482f905e0eb2268c1df0bad10960d384d0856715f46384265884a0aca0c7c26504b63c4a0c6c18d031e3d625adc7510eba1eaa5acd14f16ab45c41a9908485a70b4c1a883392029065e5b08367032e0bca5a4c4f722b1) (ReplayFast.packedGroup 6 0x2d8ca2349f38e3e1c3433349b384720eca4cdc4ab01f523a611c82a091b3006c08e832d079a25c49d943cd8b820f3245ac97125b109a64f1826884a31e443c4830f04a120de3c4836b13190e8e3da83a306225362407c7690a122974aca8d3f0ca253ac1ca83e081a729cc60a84a301a5201e53984ad184d0b8617087f3952e54723efd5410f891ede1ca87710cd50e5632989b2831b30145d18a7317b20a94012818c860f1a6c020801507161a3c455864884c300941388bd6806b5a7cb3b89f3163100be5349099005e437c8c580352322098430983951e6e00ac1834395806a00bc53488070cb90c1e89b825b804a23a46764035872a096c07780350866460a01aca69213200bc86f918b060e3cdc23e8f9f0c16015c12f8035152632aa1cac0352316010c0258b5e84b700d41ca825b23050e5691e8034860f22d401a802304b7462c23d846f08fa463c8c383951f3d00d601a84e304b6461c183843123050c1e80d918b0f6e13cc8c7847d0ab6534c7cf425ba316096c237918284b75c2401ad137006a462c01790df14d2426412d91830c161fcc23e8f371f3e008c62e425b806a524c12d918723164cdc2398f9e84b738cc99b8105002a22da01aca692132406c01a918b005e437c8c2861500b644dc012825b1bf2460ca498f3701ee01e43eb87cb24721104a8a9187179a445a07ac02501ee2f5a03bc6130856203c3e7880d2472182c12d80252b1a0c1c46c402f80ee03bc5349099226e00bc8c887df2306462c07a8f9f133e11ec237918f230e0e5432a94cb0f6d1f7e03b913729263cdc0788a4480ef01dc79b949323061f7c8c7847b23151f7e03b8f372926460c3ef8f9f106e02848c3846f231520de03b8f37007644dc403917d24de103c8c047df80ee3cdca498a4080ef38cc0378077005e29a41508239226e0094527407794d2426489b802f232209cc0128b2c805f2c2c79b8ad51f3e44dc534909904e200bc41b899b230603c4219923d000e406c1a5917d05162d9c9bd868d05b20c62017c99b230644dc56a8f9f16163cdc0788a69213209c43ef8b15230a016403b923d203605840174b159336460c56a8f9f044238cc8c58473116e461a4cdcad513363e7a56acb1515aa44dc0128a69213209c499b80c12306463c6fc84f30b1a406c0d98ae695ab29a43be8ad5162b3cdc585c28d00612b5691e9183231629a484c9137004a09c46fc8a9388f6138ca5f918e94eb1bac4c2402f805e45f2534ca75015e55048c18a6909022a4c8c786551b8129d61198f9e94d34604534917d081e44da537c023011529a689b88071e6e08cc7cf80f1004a38cc1168991149d29068c1899b88fa462a45ad4932305201e52088070116249484c82892322266c89b90df116a205421595652306291699b8f9e9483462c0119191008244dc4fbc0250d222eaa4cdc99b21be27461448030933744dc3098ced23152646147823892e726f451b495f84c624ea3bbc7bf265109f63bb897304f91d4e38c85090ea61b4a0e2c21707c24fa40e2491380c6109a478c4a7118f29bc5e2902c90ef4d7c2a4475f804604123a9c75f0ea61e7c522481b881652e448b80aa8f8b0a44585479b80824c2404580aa8edb3424793474798b65bbc055464d8a561932053cd2b014e06f239dcb3f16e6290232ec299006107fe00d81ff244513265d08a4f09922eaa2d9c259006207d22d4c71d285903360fe80cd15cd15fe3c787970ee10f361e6881a8adb1da450944d38f7e1d44331869908862912117d27b28e650820dfc5a5115a06fc1fd925a831f063c11740d58e420352248c2050dbe0e946664463a5be310215bc2b70af10dde03f8030861300c4082429580620422149c25d19ba2102118ca6910a5008e01880810866008a06bc0d7060a08c206bc04114e9027602080d707222fe402080d707222fda011c95f0e3200c414a8293051a02744af80230612118c248932b01023164185949f13a60dda248c30909220104945808689230c24011809d008225e40188293052a257c14684910cda1dbc50c44919a5218fc38387130922118e510826b0b650c264af87190612008c018809d05260a54231437786ee1502231c04112f227dc55a830a86ef1ba44cd4309804600c404e8293052a010405e897906ee286443b830a8047257c38c8463015e257c018807f0526134c01187a1144e34944fd8747139614e458a402380620a54146895f0c7e118c269856d1e2a03fc03f80812bc20c24011456d81fe02bc11282bb2bc22002269c0310526038403f846301fe0064057857f0102007c26982e309af010494544d38f322274463446381c200c44af863f013a01fc0208da11a52118c00c801f0cba154426b853909a62e7c3c58799132225a44e844d7803e154400c80e1020e083c6d085411b6e135cb29856d0b511976018895f1a52118c00f801905c619742fa88090e7611aa32ecd2905c623bc32e880888c7257c0188295051a288413585b31002118c3adc0410cd116ce00d804116121dac184c91311e1088e58d8ad50c8623ac60d409d80620a34111809d27da257c31f87c50e1a34a497b804110b21a2c333409d8f3602f4184809d06ef1c644af409d8f36027407e803105261264a4980bd0142088c14682950642101c5b58213015e34940fb8579080e1f043b683770eb6))) (q (ReplayFast.packedGroup 6 0x553c2fa804f097602b44ff8c06815b07e402781990ede06941e4838a809f06643b7869903f21a6c2e086af0c82543c02080150c7a553c3ef8159039e1bb405695a7024e074c027815d0362174c20a41d3ab4e249478e8c02815b1abc00a87b328c202b402789251805073e31e8041002a21ac32084010a8a10a42a34159aa1e17043b7886b02b20b842008597274d05662e0879f0d5e1bb463f89652d4233c40e9800900320394ad3815d02b2174c0e741f983321f7caa78d25140a190412c8041055224940288409081a11f46118d851bfa32c4a6e805703f10aa62058aaf19b907e63c08dd8833307e40048433002218f4020801507620d0c0cc85ff0e7a19542b5865502ce009461641998762010400a863d072a07e400484330fbe004404781990c821a6434d82592b2a0aa496e840300a228146af8d851bfa3a646ec8039004a121a201d595008200541d086af0a7e18a445e80868553006400880090082005404d82a912410ec602080150c7a0e540fc80090866006400881990d3250c40f5809b12425654154c21d0de228120fcc1990c7a1a6434d8041002a0aa41ca81f9076217d4aca82b7080611ac25a94310dba207c46e88b30b5512d62fa846b0082031c1a184b5004a243a25acaed15cd100e34d863d076217d40fc81990c821a64020801509690ec60fc80410552031c3ef80150c7a0e540cc85ff13da1cf432a81eb06861ff415989f915ce4dbc27f840300e507ae0f581f30c990aa60cc86410a92010400a863d055217fc32a83b10332010400a863d072a0aa43ef84cb12560e2c39e86410daa286a326c38b0082005431e85ff0caa1a6c0f5943103ce077c32688dc8997010400a863d0bfe066499b850d099607ac3bac1e703be06f2265c43300161f7c34c869b06161fc45da898c85531f7c02086990d3617d441d846b07621dd499b843315b2001c15443b1a47a0ec404344b58fa622cc2a342a9808218f40cc86410d321a6c15493370f8a031c99b80af008200542ff8549117a280469242a9833219040208015055212d40e18a010a9112d60cc86410a920aa402080150c7a17fc41d84b511d6132c3db8c388eeb24ac3ba44b5833219042a342a98082005431e85ff0332190425a82a911da132c2a348ed833219042a38041002a18f42ff86990d3623ac61c87d30f6f113c33586dd8d320b042358a26855312d402080150c7a066432086990d3614fc47582a907f912d631e869b03f219ac15bc041002a29b43db41f9833219042a441998c8218f434c869b008200542eb81e1033215141d08d8b27f2010406381990862021a0ccd3f900820054320869b0bae07840cc8791056e12d43c686dd03f218f431587df2b2a031c4f681fd15ce55445f28a5b17a6246454f44b59526129215bc1990f221a6c2eb81e103b64fe4320863d0d32010400a83d9080e198c39e84c30b820afc55784b5056e272400484330ee912d602093f9018e1f7c34d85d703be190456b8a47143e009425a48bda66e0f3c3ba41998d36175c0f093f90c7a1a64020801510b20aa410b85ff117a06643ba84010d36175c0f086990f3e1ad4aa0877c8333010400a863d0d36175c0f08699042e22f4154853727f248f42008b0313162ad422896f112ea06623e9c8ed0fa64a324fcc63d008200542ff873d13f10d0e58a87251d861a6434d8041002a2b54549834316162b8a58ad16d004a010458a80311a123d2258acec3162a0e2c02080150c7a0e5258ad1af0c321a640208015162a130c56a4b158e1a2aba585d23d0f8a42fc31e86991d861a6c5678b0b23fa0d048c44b0b808200545854ad59d861a6434d8041002a2b548fe83430c7a2b8c91e87c5217e0d041a69189235e2c2e08c8837181d2b8e8fe904f0aae0d3c14891ae95ab1c645714343a3fa0d0c116855686870d0c76192af217e0d041a68353231246bc8e681191dbe0f0c19543439d861e7c2e091fd23120d0c1a0904f255e42fa567c511273602349af8cfa879f031c1d8c50b07624d7c9fc866c8763010c062850b00ee49c40d9851104660ec49eb82dd013650c41e7895515350f3e285851105ba4f5c3df815f0fdd0ec602180c5014201dc3fc81ed24e206cc28882332b2a19b443c943107620f3c54d43b180ee1fe43368d3f2b4e0ec45c849e798925aa48cd4907a25e455419b91388f13142c5f1433d867a0cc41a4802e838b1e243c88799038914d62858dd1296901de7488c87247a02bc9df878f00ee1e5c3b882bb08125acc48341ef8082014411a81ef0a6a08cc14d881b92a2507a29ac1ef00ee014411a92a3291e48f432e80aa83df07bc0288235081629bc91e8df5015507be320804103de1e840f9878f03c21e7402195cb103e29442eb85490a8e13fc29a895125b901de9df89e708162b3c5a389e71dc2206c7298d6d00a2327c6f4807719112b3e4f380309037279c3cb878f081a29bc91e87191036192a4f3c051046a2b3ca5c8ad5159e1c6428894b900a208d43ce8043052e04f44f3854926be52b256ac023052d2b3ea5c8ace827b010c09e8b8100462a5a567d63f00a12a5e07f80fd12962b3c32e4323a6be0c8a549c4d316b524365c093c70a923b9c02f805d042224324f9d4fb13e6190a534d66d0d562122522c0df052926ee3e39334897312e45ef81ba879f05e44dd83ce9483) (q (ReplayFast.packedGroup 6 0x3494057856b0b9325cc0278b268b87014411a840d12e61f1459345c18b2e16ac02882350f2e1e3c3ce840d12e61f743e289df17f9035e20687d9004a102c06b45ab856e16ac66882331a4916ae50285a188fa37f21a1c2911c390ade2cb93bf00ee281415b856f0de10ade15b8d4b00ee28142d0847d0b560d0c1a08ecc86870d0c6c745ab9a960d0c71645a199ae33141a08d0c8ad7008c94c43438812321215bca050f420adc2b585a108fa39ac3b583431b45168650284810ad5165e50285a10b2e1204ad48eda8b432adc6ca8d550b423b946f0833f1c61168655b8d9506ae35522cbce09004a0144204840d0576341c7188d9f1bbe0b6c54e8b6c8aff015c01686030c2618d22b6c35f076e2dfa2b5cc310a9f01dc69244db8d5636d2265c5250b25108e42483e0812f1adc04b412f825e02b41d3853d084616942bf81ef14f25ab48a744239c0e0e1461e856f0b32317c012846325be108a097c53d05120a3c1d387bd09960e14097856f264e317c26ac02504f904be3b8857f05ba1ce409744cb85120a3c3de83a7052e16942bf82dd025f22344f78261025d12f628485a8892f149424b44b5808a519224bc4f909b60064640431196a20c44539448f9476128c5a74487892e0984a18884a888f20e46174441876a25f2172c67305c9109e0128e8f1659083603b820c8497083c1254425803622d2166c79d0599108603b87f8856f365c15b4415937a1722202c0770e29100e3cc883688030e9c01843e58f2e1a121e6c3b524e10f2621088e2876b0104a8441518aa205421d8c79d12090c7e021842485c3083c5a0424b8442092a168c01b11990b162fa8bb6857f0f6457d42b78d52196a156cbff07590aae25784a318390a5e39c85a507f6225a146c53b1865098616880412865097e26a854083f30104a1841ef84720ea20e9c52b16c50566459815883931f0442085d68363109c14f40bb96c20a6c59640798362074c05d900d029201e40f78d59097a27cc0e4861d052e26f499441c9906208f20d8c1ef036202ec0e48079201a00941508b2c81770724806802501762cb20e4c0791fde4034138827303f102ee0f78d59017608e40d8c28d20a102ee05d905080f301e482181ef04663d6c334865511a503c633689551c9e539406340bb80f2410c0f7847d08de11ec3368f5b2096415c5ba80c680f3072407881d31e0a55047f780bb086210cc00381ef00f20164823861b08a214e432140bb81e2074c78281ef04b2097c4bd8ff480f303c40e98f05266e3d6c15b8433001655047f7802703de01e43eb87db10421f9413085db0bbe06c415f8ffd0126247c15582ad01760c7c16c83b507ca00bc196903b29ee1dbc8068b7d0b0e415a15fc1ef2a1106c60f782c50361098607881d31e0a098480642b781e641420e4c0f10866002499b8f5b086207bc6ac954f0a7a415c321966d0c3253ec1608185186e0722078c0f129263c12078d00d01e24cdc7ad40f1a0b203c4057806f03de4144154c1050d2229ea0f7d00d004a07bc78280412bb241420f7d4932086010421682a9208e018c0f793c71eb50aa69f38fef2086074c82c868d201a014e01c8605004a09cc029958a851b074c82c89f7201907e678281d320b107ae12c803083a7074c01894932086414412c828d201a3fd4215880d0f9648e40f5932b208e016c30a84412a2a412c91f8ffc83d7524c821900d051a3fd4215880d247220840128259004600546ac9413009e07e47ad943d1ffa0b6c77c810b208e412cb29861b0caa07aa0fcd493208607be23e90508347123c0d187cc83d7271433241d38fba3fba0e7c03b2b95072623c904a837f0ccc01741b1aa123ff208bc67d0b8503a669f95950cd627b432a8b69268603a207cd3c71c86017402f81a2815b02b4027954129260a6c1508433000e1efc02080150d3a065472d86cf133a0d9c2a740ad822e166405680f90cfa0524b4186388333013c34e415d8082005422341599156151a093c00924da27a208bc0ad01f2052457840f9809e35ea066c1c3019902b605681ef0082031c2d28233266e24aa056c041018e169433187bf002a02b433d867d029229b415b81b3034206b49af9337286206fc42540ad8082031c00a87bf0b4a22f42c4804f8082066402780ad290606640568509009e1f7c0208a5127c218f400a80c7072a56542d081eb028d02b602780af0332553c3ef804114a234949f086410c7a1a6434d80150ada15141d086c50dea2abc1d689e6809f06643ef86410082013c056840b00a208d407c83ad052d03e65c0898e815b0664027850b0c821a6434d80ad02321b14626898c815b190434c869b0332013c285856d0fbe18f40208015015a17fc4f6873d0d8a03e408b85450dea0eb49084117836e101207cc117167a499a056c6410332013c28585450082005431e869907425652027c7df0d321a6c0fc804f015a1e7c2e0877c815b010400a869b0c7a0664027873d0bfe19543ef954f0f5a2c4c4f6869903f202b44db96b311ca0d5c54540ad83b6079c3be83cd0641013e02080150c7a0664a87876f009e17fc1ca80ad01f233f41ff40f98d3619040cc87df0ede1a640fc80f9009e010400a863d0bfe0e5432a954f0d8a1eb40938b8d06160d2c1a68bd4824f0dac15f40ad839206944ab8404809f19040cc8041002a) (ReplayFast.packedGroup 6 0x92ca178e9d023a20023d9c3ed07d62b9a3d6c3b526c11eae1da82ee86bf037c69b835f05dd1e9603f808111290f1e1e38acc8ec351d401487608cb3085c39b86588203168401e804302011e861da93428ec3538402c8f1689eb1dac00d8760819b1e7c06644e7972613d480484e700f11e7e0a49243164d1e7647b898c85eb091417a402f947e1e7403c833f005d1e761a0893e89eb2e4c27484f522e907bea8887fc80a301440f7442380a2108a3cbc05111b1071602881c48f2b0144b00411780a2045a38dc0510e3509a602882688f1f0144486478180a226ca0e4c05103911d860288a9282bb01440ae40f980a203e23a9c05113211d2e028895e8e7b0144407472b80a21d4a269c05109a50c1e028830683ff01440ff423980a208e2394c05113891c5e02889b48e2b01445bc471380a224ea294c0510a511c1e028894a8d17014434546f780a22f1a33bc0510ced0f0e02883c28de301443a546ed80a2284a36ec05115811b4e0288a808d8b01445e7464580a2191218fc051063d1ade02889a88d5f014459446a980a227aa0afc05102bd1a3e0288a668d0b0144547451980a2146209dc0510275199e02886f68ccb01444fa411d80a20472170c05105c1196e02889768cb3014432c464d80a22d72320c051120105f6028817c874301441d042c180a20b0231ec0510e2d098e02882628c6b0144468462d80a21d8230fc0511601186602888fc8c2b01444cc421d80a20872307c051140d18360288ac888870144221406980a201a2302c05112b5001602880048bbf014430f45db80a2233a2e4c051116d0f8602883e08b87014444645c180a221622b1c0510ac516fe02888408b57014440e45a180a220622cbc051100515fe02887aa8adb01443d2456b80a21aba2afc0510f29153e028862c8a3f014434744b180a216fa08fc051023d114e028851e881f014422943e980a20fa2206c05110650e4e0288392871701441c5411580a2045210bc051042d07de02881f688170144551416f982a128c53940fb80a21efc39b868e813f16cc20580ab013e1f1c9af816f056244e204fc04112a216cc04f80fb004a28d459c8b33095a0ac439540fba2720fac07d409f80821efc331816f227203ec258809f1a5650f417395430e72095207dc5b3146a2ccc25680fa881719b49af840b076a110489c84b11666266c59a440b8cda4d7c994967f11451026a4a86d287ef0fdc099803e8243048498542f5adbe0bd21efc05110e90ede028880883f307e44bc438d841a00c21afc0410d124bc4174802305310d160288f2f068a010453988070862128c3e38f2b182a11f4237847b0cfa5b0c7778f2d1e62066432a94d30abe0c1a1a2cf2f18520d140828804868b19b479792031e5611ec2378f311e5a03043b494d3030a309c40384ab008230a215dc051044223dc15d8216806b014401a434380a226b219ec25900621ca215dc8ab07550ade3558a0e84e73cac23e8f2e84b70ed4063423d80a21c4c383863f10b223d433341cf8232242a0d1c74100f1014e0a496ad26c2098201fc23d1dfe524c8178053007e400c0d1903513ee40e20d1c03f047a3bfca49928b0346239201fc051007e08f477f9493205e400c00d80410cc61efc0a481cf206e1b1412d8619009e234212dd003007e05246bd41cf890211d47aa81cf206500fe11e8eff292640bc01f8053a06e11ec81a403f847a3bfc0298fe5007e096c33680411381096e11e8eff29260aea029c23d1dfe524c8178053056e068e028823d1dfe008c07c4053a00640e402986912069014e81c823d1dfe524c817900300a640c415b8051200608f477f9493207209cc8178039206a11bc12d90330c1a1954a7795a7034508f611e93371eaa10c4283903708fe40d211ec23d04660aea11ed02f00a201bc8018025003640d423d80f7206e293c4078051029201042208e070cda23a43ab823c85b70b6413042bba05e0ade7aa847d206909b6119832083e702d456e41e9873e56ca0f0c88f120506ee5198a5315cd035e19e8906816f45bc308916280ef313c307405180ee07cc0f08051266e041a028c0b7081a1e84028878f03322c9a028c40d016e014411a8972816f01dc05b8437016e2adc06b80770f2e10243c78ded03763c7c58141bb80ee07840f4850f0689035e05b84cf00ed02de05b8d211ace035c7058de1067e379206bcd67016e0d5c69040b7a47a01de15b80771bd2102c1ee4077856e281403b95c101ae02bc2a74077856e014403b8613192e09b40dd8d6712720e3405b854e83770adc0f081e90466334405b80b5277e2adc0dd8ae684db0adc64b807700a209b4502862b046a102c2bf86f907560a6c11980d6856f103413040d78b42334203bc2b7057637b473680770ad60f7a03bcded015e01dc69283430b86035c71b42bb80a208d420487a11a820b6c2b682bb06be00941ef840f0a9e15aa1afc2bb00a210242058dbf19a2379403b83b71a4a34841a187dd1bd2325c1af8161154915b650280af08fa15ac6fe83df80a208d420685c885b710243d08051046a350415b81e103d210347048ddf004a0b6c5b683b707be38c45738d4b1571103e028840908160d0c2078dbf1bca15b46f4440f8686170c20780d71b85103e0288409081a103c16d8d4d1c1d0ade2d582b70b2e014411a840d0b82))))) (q (q (q (ReplayFast.packedGroup 6 0x173c031813d069600da09ec22b00620074288941f139604f405e820c83b300740ec949d0dfd07661159337194d075e32a875b2b95073e276970b11a9055e08d8043265a272c0cd81a70eaa21cc0ab81f6839b08cc11540038c0600b4217885d0f9e218c40a885b10fa1e0c2db81cd03ae1de42dc8279133e375c70184c1097e000c2f18cab03b218ca085c10b0ed6073c00d888e82172c24a7d810a839f13d43a883928217223c32182550bfd00060e786e302161f2c457822b00760074000857709fa0c4c37f84390b6e16d412786950c2207ac96886f9295a0c346138c250e9e4d7c721430d803a13f4355822b295a53ac3b585fb003611d427985af006e0284a82811b0aa22482127c01d09fa39ca0e7c01d000215dc27e81cf1ce61a520e7c3130dfe0c343e588af003a00042bb84fd0d561844127801d05020adc2f5410b803a042c21e8330800308ac99b80010dfd044e5018719021f013c321400180021394276810f022621fc433835e821f00dc115801d0be2073c2fd40018002216c3e5887d2e060d7a000c5b70b72043c26084bf00021774217410f90fe219c087835f887a042c115801d06be1a5438c8cbb00463464288878e86bf0c34371410f90fe219c18686e3021e21fc433810b003a0cc62fc8cbb0d29096e27697028457096c1af822b0bc2007401b8d630be2145ca59801d0e3a0cc42f5425b86ca15dc191842d04b60c8c00e85c7071e11dc2d7438f8caa348c00c850086cb171c191801d09da5c0c3e8885f06be1da423b85af1b460d94720869486cb1da4284869b0d321c64376435f864610b412d4323803a1d0437f41138d4a044c26343138e820072087c10f1c8109563298392821716ec2dc84448067142c2b586b70a06149c2ae8216803b00cc00e810b0b8e16bc23b86fe8067042c00e85c70b5e11e4aa785fa803b042c2ac85b90b6a19542e3801d0dfe4a2c6c594930ee610c4aa084330f7e1b8c05685cf000e00240068307186e541434a85990cfa09e410e82632de22d9200ec65504aa1a546c584810bf61d5c3b1876f0036007427583230aee25542ad856b0cfa119200ec0330caa00742a6831310be2354371965300c61d2a191c4f709d600dc930857686271f4476b831284ab19543358655090217ec3ab82550cd10c4e24b857684b7171c2fd84810dfd09560278306845756a401b401d803a043e935843c8217042c12a85b5021e19b411594ef29a61c0c9a1874f16f908ae99b85af0dfe156411584f109d613dc2fd85772c9200da115c2550bca117443687d10ab23b5c2bb84750bf60304b2485e106aa00da087c10b04aa1c0c336810f29de4d0c593410f804a031c2db85b50645042e12a85590bca1c0c01293370dfe181c18987c70292096c0cc869d0b5e4a8c22e85cf10de00e44128815021610ac11582d90bf209c408786e286271c0c12a8025008216ec2da8bb32686587212dc04129a6326406342558e0600941da85b504aa2fb4afd825a84ab34aca1e8657029200942dd85b70b7216d45d08ba517522e9c07587c70e8611240cc8254861b16ec2dc8059087d0bbe012827104550ba60e1922325f230e2157cb4715a6214a142c5bd0cc903d602c80f484972ab434b841a84173884193414b853e0e3a081c6d3010d038e0b18198813b02745a8804118520e5c04e8103184e01040718960820702745ec82131489038e0128bbd06262cba04ec4b717b20274071810182921eb2071c0e3020652dc071810102062fcc0208c291566287442888cb107a1ee435d814b1856518c9fd86fc8297038c06f804118522acc50e8851107a040c5f9814b06ca1eb43438683041623d43db913884171e2c326410380822e8c5ff83eb11b5040606f810104821eaa080c06f01c6010408083eb17e6082c5594101977a2a645c28205272e2872071c1010496038c081424b870a0abc120823306bd04061c282af00464f9c84b40e3870a2314157409d97b212dc174809d01c604041c2824b055d040606f87ab020a27448a087a118b1027625b8bd9050a0274071c0251745027618680e305d20bbc12082390f42010404e96472281027604e810085df08e406f82ef096a0d7a142c4b717b20ba407180df00fe020407f871b050a504c69b8a0d294a316444e884a870f211c899428581fe0e1c06f80e301021c6c174830d13a20a141c88801023a0abc017439180463254344890318b21b8462942e981c60c3406f8041075e4a4c174839113a20a141e38499192a052446d43c784261c1c400811d005d0e4694980df075e34dc9cf94a507c657c4203438781be090469b94a50f321e92174c0e3070a4a4c040802301be0ebca4c8d751716240c9ff86e0855f0e641c38aa8849726942a04101878e56040128b8507222a62071c0e3041e037c080939f256d040608080e3041e037c12192b705c20ffc9af85408203038c10780df0202092c69b82ef0d0612e2125c0e3061a083c06f82410dee040496389d1094d038e02082af05d2038c125866c85d301041fd866c855f083c06f8d3705de28343cc878b055e0ba41df810107a6008c03f8081081a1ecc3a982f28f671c9c2a243d39d3a08e457242e981be0bbc1578d370f2605e410783d3023a200474e823905d202fc91b430d861a5aac3d983d901c6092c3dbc3eb07de2f02125c20f01be) (ReplayFast.packedGroup 6 0x9ac429410d833605e44df40d5804e005c06a81038086069c1e785a081ab011c0138093255e0c0c06a81dd0356061c5a3885304d62614422858281ab4d7c0e0811503ee49d43ab87630b7e14bca6f80d50a85024e01392af002e194404982dd14a206ac0fe82eb02ee2994aa192510cd1024e32887930f161e640238027255e005c00a83fb036606a40db8093022a54dc081857310a6261428f86348207009496a8f948127009c0ce81a903661e4c3c58799008e4abc0f682eb020615cc1c08b46808f009401380470f321e2c3c9809307f606cc0d481b7033a02c40f6810305d607b43cc92af07520ecc1c181191dbe496c34f86f904aa00943a29537132e1cec44888c282070bb409d40b1804e06740d481f707520da408a81b70366009c957953705f226e47594093808e1e2c0128027255e005c16e931714a214540fe95030c71011e01392af002e00541d483b30dd61ef42c182c10b7e1ce40af80470986007490f824d1815011e1d9802707521bac16092af002e4d7c02381a714f20cba023c3b307521bac2df87bd0b820b0401392af002e00dca2c81fc804f009c08187650eb2147c323802702061d643318306804f040c3b2822d023e0434012810307f6005c00a935f0372009c9d78ac5008e1a240588942808f195c3ac88f6804f06e4023811f021a009460680310206043435f825506ba00941fd802705e604dc1ab8b9924b63d848358f0b0432184c843809300ae0d64a1341b9823e043401281370679011e0868025023e4a8c00b810307f606b40dc8047026f0bcc1b386c6808f0cf401292a305e61b1c92d836909ce15b4023851b16a1047e116810d004a0ea4363411da01642241ab9176821b040c1fd8017002a04349948a3702921ddc3ac86dd058227bc178862506dd043610f811d02060fec1ec801726be0c6c92d8da5021a138c93495410d921b1c10586eb06d20d9c3988411109a210c08f8471067904369af801702060f641fd831b24b6369411d811d041209e44268843026e047c2d288ad072e043439283a903d655040cb4279882250d41cb8b328477295c5268a550fee50d208ec27926be08ec08e8bba84f3040c1fd827924b6087a13cd2692a82264a11dc10307b250d44268843023a04dc10fc22d05e504de1fd8b9707b20c6c92d83bb1b4a2ee208fcb311655047608183fb0b9a16941d9810d8d8e2624aa08b4482070434116826f023a09f4018822d002e005499481490eee4cdc331801d12a20ecc0558103013d0476116801703862b443ab876304fa4ca40a484150cc60aec190410d845a1352081c845081503764ca834481b70b2447d4099843e089417984b7004a242200bc0171b423ae404c820f002e041c06d80e126be03742ce85a508ce18e40a494ed0b7d03761078017020e036c18481050102368422989a3285e026406f8a210602165c06e949f1b4a040a06ed41d1402087c3fe96a48133083c00b810701b6037c1848105010236842298a210602026406e921f15d60fecaa085970ffa55ac50084b713060c143a440dd8b4a48ea04cc881047610d200bc3b5023a02fc0208301023e1164439810d01fa03740f6801708664b7426b809912fa052409b863f0e1a0fa209bc20f00824d7c2a4891b0b4a4f5409b862d1435086e7038643072a0eda04cc04101de44348b191591e5e086c01691650132107c12c84a8802f047406e811f0082005c703844e802f047407e830126be4cdc020805322de458c8ac8f2f002e0cf41cb827922822e0c8424017805a180c02c80ef1956005cb07411d841e0a54084807f017a02fc0208459081a2264106935f023a2b1c2d28540823b083c14a8109017a0104180845910020474106876b058e1fc208fc20f0082038414a810908b2047a180c20f00824d7c180830d01c20a540849621023d068625589d6823f0c8c0d081b900fe038405e80bf041e2004206811f173e04fc189432380fe038405e80bf041e006c1068899081a2b1c5cf859d06274a3c29085ed298d0c369af8c588603041c0708c58858f083c1198a61020d0a9639790851dbe247212dc78b0152362a12ac0251385093e046935f058e150a115d62f004a2bc20ecc67f0bb24bfc05540a98caa010400a876f03b2052433e884908ca2e24054929112d2002491d8af083b319540208015058222ac0cc86150d39030e3c387bf1ac100760208015003a030c36581cf8ea2108a09ec4fd0fcd030e00e87c30e121704335401da66e007201bc3cf16f5007600e87c300821fa4b4989030cfe08cc01b83a70186285c14d40c392a22c7a01bc01d0f865a4c0a4867f2ce2010448182330fd2030c0458037027a07361b38916827b0104a77833d0176059c24780c106b500de020801d2d26022c0a4867f2ce208cc3f480c329de00dc19e80bb167604f41528b4d06020f4209ec33d0082123c8864037803a5a4c33f804112a23d3200ec699076e010400a863b072900060008255003a000e30d8112800300042a68323027a073400e85cf0d2a000c01b81cf0aee13f429284dd067e17c2001c13d0d2a07342e7822b003a136c00194c10aee13942fd413d839a076409e86e3003a093c12a85770e3a13f4292854484ab00042a6424f80021534115801d00c6173c3828acf051200dc38185f904b6220c215413d8bd61b8c0e680010a9a)) (q (ReplayFast.packedGroup 6 0x29e11981c2814b01a401b80270032005c0128b27063a02b44c08b8f141101360348037004e006400b80152a8202940268b2702920bfc33186dd1d42290a052d3d707f650f40e1404d80d2401401b8027002e0054119923703862b64003800b0eca013445680a5065a17d4521896716a6115c05340a5a00a2b4c22b8236809b496c92f837f009a1bbc32a80a4814f009c11b40a5ac461382051c9a306f501a601b80a5004e006405380a30eca06740d48759277e039c14c860d14ea038c0348017002a4d7c37a837903ee0394500854281cf028c3ac8765014e029400b80150a3e18642a982c10e521ba4372865502a1028e16e80a7004e006400b80eb01ce186c61e80a281cf039c075c49b092a487c02195ca81cf4efc14c82a100da507a053c017006e0294593935f014e4f5ca1e8661241e243a053d35f014a005c01b8b27241e25549df82a4814b00643df8199004e006418e935f02c60b7412d867d015a55ac0d9822b121d00de01b8027003202943cc878b0cfe1a0c16e80eb01ce4ffc4628241014e2c941be40e7814a009c0a486890cfe005c9af80e7155e483c8a040e78cde1cc4481862b241e092c8a040a5806e009c07380a50f7e03ac00c831d002e00549af80ad13de09141d0854281d71ce429140e7806e009c00c94010482061c1fd89ee814b009c00c801726be02941ec83fb01ce2abca06920f228200941b183170ce1039e05283fb00321ef42e182c113de1ba437386e504864dc447396e301d600dc0138019002e1fb40f381df14c2039c15093c7037903ae1fd89ef006e006400b935f050e03ac073c1b3247a021a052ce07006e009c00b935f187a2abc052802514b248d49df8a18814b44e490993bf178500de00c80370f7e011e33f8198806f00dc922876f004e005c9af920f143208cc7038955277e2b7a01bc59d0b4e4d0c3fd4027814a00dc1fd8047004e005c9af80e70eb21d943cc80ec81cf029401b80e38aa60b0201bc027008e005c9af8b9d01ce009c0e18763008e00dc00c80e304f9039e0528047006e009c00c80170206039c3b281af04fa30041d64103802e0294023802726be1dbc5ce40e7814a039c0c385c10cd1039e00b80a5008e009c9af83fb0eb2039c076c71501d729e43f840e7802e02940a4802726be03c453c884a81ab098c29f40b1803202b490180171c9e1efc0c381af05ba4c5ca6989490c62197c33b934513023142052c019002e1efc023802726be06640a4867d2862250a023c0470f7e550400c8291051e00dc013801726be1a7472d80e3046602b433e9237286200248b8900722b2209c27b93d70319011e00c8283004e005c9af9237001629e44aa950927ae2fbc196884a806f009c00c801726be0e9c01b96db050648dc003800b008e029453c89550656212a052c019002e049c3de935f2dee209c9eb8327014a1e4c33e95050c1e03b424340a58f7a0662023c7bd0032005c0a4898d285e06645f74037a6be005c00c8037008e02940a483a70f7a009c0a387f107f6170a052c149004a1ef434e8a58810724f48424047804e005c9af804714f2250a023c0470e22009c00b935f003a070c160825b0cfa50c44874047804e1dbc13e40378032005c00a804f0c7e1c3c2a983e8804f006400b935f004e4efc01b83fb035206743b28759096207dc041804701460f12023c1f701064efc1d39419008e0a6c034860d02b65bdc3748a7917fa1cba023c04f0aa6103a01bd3bf004e006401b80a50f7a0e9c02385c101620a6c0278668816300640528037277e005c9af941f29be02b4097829714f22fbc5aa40a5802e4efc00c803701460a6c57e935f17020eb45c88cca8147013c4d8408380be507a01bc019004e00dc9df8017002a4d7c90c83ad285e0db412486a905ba130c4aa8a79153500de00c8017004e0e9c01b8047830e1ba42d281ab033e537c2d540378f7a4c5c00a935f0b8219a401b80ad2dee537c2a094d704ae26742f785bf05d1009e91e801703da00642108027009e1efc34e81490cfa02c2013c1ed002e10840ef8027014a1b4c075859d164e2bc2013d35f002e29e40f68421277e021c0db87570ec618e45fe87ef0232100a00cc017004e00640f68421004e48f404180a30062011c00b8d0904e63bba058c0a50c71028e00b93290292024e0b583b28107011c1378019004e005c00a809301464ca451b81490eee198c46b80eb01ce55ac052808306c202ac3ab840a8147011c00b80a2812700640f68027002e108200cc027002e040c00b80150032024c9948a3702921ddc20a8663057620c412683a8812700640238027002e0ea41d986eb0162024c16080d481630ea401892af0d520da405840d5876600c495788fb0e661ce476f80b19a1224da049c0b105b90066023826f002e00640498047014700c43b64093a6524d1451b4019804e4abc00b80150cae006439c942f07f604644ed81490eee1e7200cc047004e562496a80192a6e09bc4e985a506c1011e01392af008e024c06a83fb036606a40ce87650eb20b040af80a303ee14bc08695891a820de4134410d8ae6490c09d8230814703541fd8093004e1d940af81b3008e4abc0f680a3055e15ca051c0a32b1103560498047004e4abc00b810d01aa07b421081ed255e07f490f83030cae028cb2287632b120b9ca178119131a) (q (ReplayFast.packedGroup 6 0x4ce08e802518cd047601f850709f600349ac8139026204ca01fc03f023a04e60278126823b00fc99b875f14f214f44d8403f8a0e13ec006803f0262047409c8da3027e076cb0341398ace26bc2b241318fd215942b481e7250216c201fc00d007e04c4099c1f90866288c46e4131807e04760a28a78807f141c01f814f023a5ab208fc025099104760568126807f00fc4dd8260807f55040068261007e1d343fd82ab023a11cc8fc91ed05f642ea08ed3371fb6524c15440f98df64a3c01880f900fe05fa087c85314ea2d1a07cc5690ace1e4c05089fb11bd00fe01f857d149500fe4178c3e801b4cdcaa7923d2a821d0421894930866001c01f800d01f2542c3b38261023903e63b287590e26183c2958537058219f40828a790aad00362198007001a00fc07c87650eb21c4c307852b05821bc433e895481f300fc2198007086248f406c82bd01f219b469f856508a2113c29b82b30eea21e207cc65508660024234848d001a001c15e8d8b0eca1d2a01fd541247a1d0408f80f9021e1d04aa0923d023e03e401f83571f7611fc0a340f9826203e43f541319ee211fc86140f986aa3d3c23f80f8823f550408f90ab1fd60d54862411f977e043e1a8835300f103e67f48355215103de1a681be81eb005c33640f3821e192206ec03106220372022d02501e63d4c0229337203d03ce07980f91df903ce022901f01e655047f140f3808a407c0798609034503ce800827101e640ac057875f002a011480f80f508e640842e4902281e7011480f862b02624002022c04501e640ac348900081e7047c07b8233026603e477e8f5301e61d7c527411f88fa3d4a07bc46f08f6408c8148655018229741904045808a3f8c01c860b200203e477e80f7023e0bbc408883505b60c62022c47d1ea6011423781d7204503e609c90012926407c815902501f201044fb41598eba085a0a1c159042d04e6a499025203e008c07cc47b08fa40a407c8f52826700948004131a056409407b827f00de55040a282a11475049e2208426823f09c413d8fe2822b04c40998a82801f062c00b9595022a010400a800e822b013c4bf410d8bae1502081c20f27aa006c3aa81c302720b42076c8b90cc617bc0e788f281d722ec1db40e78d061a1c16c84b71422599a072c6f90c5e0c541ba82090d261dfc1d140e380921b6400b814281af017402f86ae81ab013c14d40c5a2820d2c80340b18082005c06340a78b36174456182150ac207da052c7c70331027e027949d0f621c643cd407da4322dba034c52b0ccd00de1cd8a88804f0c3c129401980820054424401780321dac3a8875d0ed2009c00b801500fa070c911803707520ecc2c188170da227f447a94df014a3d34a1c946e806f00643b5876900fa070c3a88017002a14440e280370d96108c1ef403780321da43b5807d0386009c2888037002e00549af806910a6150ca1685b30606497ca1785f680fb009c01880190ed600dc00b801500fa029c0348853266e027a053c0190ea200742a983e080fb009c00c875d07520ecc40b801d0cd101a63a8875d09a6191201bc22d004f00643b4876b004e4efc0534027803200dc0628027034e010c28885a0804f031403e803700d202c400c876b002e005406a80d72aa2009c056879f200244e41a8907c81af1d443ae801d047a035c37583de804f1dac01386d681ab031401b806927ae00643b5801701aa009e35684430292009a06ac0d5003a02b436b40d58ed61d743cf8027058a19a2062c03700321dac3b48017018901f601b80190ed61da400b807d018b07b421081ae80fb00dc03480190ed61da400b8015268a490c03e8887034e010c2d0403780321dac3b4921f018a03543cc9243002e00643b4876b0386487c01b80d481af0a641508061163d00de35387990ea21d7406b8511006e1b5ca6f82990e422c7a06bc6a70f321d7400a870b0dae14641d680ad13ba300432a863881ab00649af80d50d96229206ac0190ea21d7410b85c10ed61da40e180c527ae50e49118017002a17fc4478621053251bca5b40c580321dac3b481c30ea21d7400b8015018902c600c876b0ea21d743b48017002a02c40e181fd018b195c06286ad10d227b44ee86170c4207540938a64818b195c00c876b0ea21d7400b8015285e273415c80c5042e221c4e940c58cae1e6435382f513d902c601280190ed6005c00a935f00d202c402195cb01ae25447278421018a07b40ad80e30a661e64459849d0cc6035206bc0190162005c02187510eba108406280e306e2035a071c641015a274a06bc0150dd627fc1bc86630afe0a6206ad20f06b502c603493d7004a005c72780190ed65514013407d835e154c921406980321d443ae8017002a50f46958657164650bc35689ed0e2e09140ea95fc800300043c2404da282401c05b8f2f22c6529ca9a807c806f0e4c3424027930e0afc19c8fde803300dc0138019002e00549af804d0b4a01a459381490f7e0c74331875701a901a60268069036e169401389db15e6035a052d3d713a6209a034c04d006e009c00b8069164e1dbc5e14069804e006418e804d0b4a21da026c037004e006400b801500d2013405287bf063a013c14c82a100c202c42f486dd02c61b1a058c0b1038502960268069004e005c01b8b270d8d0136aa0804d004e029411983dd046d) (ReplayFast.packedGroup 6 0x450479782a100ae03247c9810515e218e4285813f002e06dc1978df9001e253ca7b8276827f28ac0f98bd68193099c21680a30542010c09f80c901421e240b3413f802e06cc158914e80af3cbc02b805921a6458c15095bb085a028c09f8af102ce010ca7783cd268504fe0519141264e044600b800f0cd9034621680a301221972051c963228102469b8852b0c4e569cb77822100c600f4a0f80e1076a2da4051883f0f121014578408f849e1b6a016c02d00f74efc803402d825200b489980d1066a4502016c12922b23cbc46a88630fc200b48a082a71252434c8b19371069e0d1c8b8914f0d5a1dac09f85390db100b68ac815111aa216c43e87cb0c5600b48b8807b22c602dc02c94a71162051c8b587d50d42023c10c809121a5023e088848310fa10ec48a808f08b611b48b241478c5649ec499835d21a60cf40f140d1a00e0e1c0ac407b91aa218c3f0885b10fa48e41c2802d0c56107418d8af902b6434c19e916b0432051c02b958d02221f540b68c690f9201ec068820302e1056e93d8af906ba36e48694159a2e205461198120828f2b8446a412faa822bc2090c121099e2bc2090c4bd1d1244cc19d914e821713b421b915880e342140948b17067e44cc3b58070820f45c407596db172903ae1a79140813f1ec48a080eb013e042a07fce2922c503f619a913281d70d3c8b840e78ea20562067c08107ba02043b180cf102e062a067c669002e1dbc00d87630eae1da433180ad11ee05240468bc2810f1d5c3b180810082021c1ee815b0315021e02085530261020600b80810ede1da4043850b008a09b47d683551f41021eaa7808101ce1d8c3b4816501d625543b78769030a033c0438b8d2932137c1de40cf8ede1da40c28655251e12eca8182068103039c3b18769015e0204b79801702e6553c06785490ba62c7432a8d99020d033eaa780eb015e167c33480cf0caa07e45f54081802e03f407f80e70ec61da4040816481ff039c3b48a7501d625543b787570a1605cc1da818911e103f6245854481d7198c3b780e7003603b40208017018e05cc6c08f8881cf1d8c3ab851f01e6026e04d83b6819f2554703876f0036154c33485bf0caa033c0a8409b8d32154a04cc69901d502063b7935f0036026404080c702e63e8457f87a32d5a3e2204cc59f08621dbc9af8769030a14ec3de890314ea174c34786c5010e3184a588b8c810f2e8c58383f1110902063b487570ede006c020895503c20eda03fc031010201049f3866d002e021c3e0807f27424d2c3b48bf080ff01043368017010e1f0404c93a100fd02664ac808c80ff01044aa866d1c0e021c04c83ad00fe4f9c04d877c80ff00c403f83b5010210943e082130f2e0dac16280fd0e02072204dc099010e0104336891116d502661da89d125ee021c020866d002e25549f384010a7a0262043c0411c0e19b4a4983b512aa4f9c018807f010203fc073809b003610940fe8c671536244443d80868137039c04d949301fe0eb46d083b5008219b400b83fd0ede1d942bc83c302c62bc2073c0ff1b42026c07380410cda005ca4983b512aa00c403f808108021b44090876f154215e2090c6d1002e109457f812e81ff026c07380410cda005c0188081019203fc30f8121080214e44f14121808219b400b8031010203fc30f8c130137039c27180410cda005c7039493076a4f9c018825900fe008c04083730242057c12b817702fe0604064809b028d0606020866d0a8e1bd4149417f81ce00c401183730242062a0bbc03100460dcc07381210316039c018802306e604840b1914100821e64320803101ce008c1b9812127ce0ed4336816326e6005c63386c70ae62ad4106415f806209641209343155e051e0fc814682430104703866d076a00c403f802302b61b4424f825681cf010470383b5006201fc011812106e615240ad825701ce4d820adc66d0dd6190453a41218a920ed44e892f700822554336801727ce100404cc09906520484385864082430ff45a14099808219b400b808d29260ed44aa803100fe0204090873903021dac3b780c9013225c44008c43024a08bc0598c37189618e203cc349068e01e206dc6d101b5042e0858ce10d9653da0a3ca150a9505160ce81a903ed04fe803834f066a45c409a9132827317b40794131876e147c079411f8e4a013c1d9403fa66e13ec283803f023e010409881f90a7a4fe49d881db027204fc05681f927f20104045848f028a29dc53e8a310f6a0e24527414589462c1460c8ab1016a15f403a8ef4827f04fc5388a7714fe28c422a83f5073904fe2518b0518320bf4610413998e62fd2098c11f0a0e13ec006867d2de2126c0f3813909664a3409881e70ad21e440f68041002a003444f95ee8273047c006813391ba19f43f9411f823e01bc53c411fa66e13ec283800d00de07e45f389fb0f261a04a498f0d0ad231cc235406f807e141c99b800d0a6e14f4afd811f2696053c3d3878b13f6596c0778133183a311455d8c33154e2aac83383a5083212440a686df27320ee42e5884d00de00a416a882d14be4d045ee41338942308460b8ab1183e16446d783f5029a1b7c0fd83a510a24e641dc85cb032622243b0411f801a0474283928b09a104761558a71094229ea01fc5070a1e4cdc006803f03860f6408e8133085225346d084d1023d)))) (q (q (ReplayFast.packedGroup 6 0x2a407080d708c205ec3ca820f01a2001407187371b4a0f2c29885f301b1038e0548041124d035e40f879326e9034605480a50b8a07e4068817b002e035c4fd82e308c2038c4f0858b138d038e10780050ade038c2a040d98eaa0362071c79501c2054c17080d881af17142b780a5015203440bd879318c6097c06b40d9841e176c55f40d7841e07e407085290f29034605480410b8a03262c38c34815302942e281f90ade29e406480a90b02201a054c7370cfa501c054845f002a1b3c53680fb0b1102a63df80a90ee10326256858514fd0316a6393710155029625684ab0ae229dc0208c3a809b250407b804d1ee1028e588812d1519027e7c88eef1f2e3e3c7cc89cf0c0232349208c9a812f0ffc00b83fc812b195c74b82b4811f010407a4085810e2daa041c399151101ee0fc801e80e308540fb405585963c52026c3371ec500b60168b26809719fc33d867d0b462e22004c0090022274c3f1403d94f22374a184039829202940934033808200945278baf175a2a5410183da805b04040128a590202009401983ed07de2b9c00b802c80670404a99802517d900b60128bd0805704dc2ca4029824e007e014802d247a007c027802b006613e4b2486391b461954691801717c500b6016804b005100b601580c9005300e4015803309f2401c00f803d005a450407e84dd0a4a458c28e8f2f02c200a412c80850fae01343e5828724f2434a01cc0a3005b401c0168033172a027c8b8402d803e00ac01e8291056e45bc8b8807b22b213dc0164033805600cc4f280c50067007c01e803922e200cc150804f0e325aba019c02b007245c427e80330e3a3aec58b4039810600ce8b68039005613fc08d804b086e456406b84f10065012e00f802b007a0a8414d8acf012e1cba01cc01f007a013c9df803922e21c6456796ae80734efc842923d22b200ac27f916d003e096401e8f2f09e2023c392828b0a8a434c28e852522c60d4c6158095128a18da019d1710d56038a00fc02b01b200ac03884e30072007c025917122b213dc278900722da01540218033292a334c31c4033a2b201c401584e30072007c025917109ee401c278916d0e3e5a5c019405580e2456401584e30072007c025917109ee4f3c803404b8e32044c2048e2301f6192a00fc02b00aa01c427180390096002c00f811b024a36dc80380d1027248ec8ac96b109ee45c4534872a80ab00ac03884e309ba015408d854501a344cc01c871922e203ac2fe405580e2138c01584dd007200f497486b3292a01541db872501b20762025c61b0a4a5284225801325d21acca4a896f076d00e6038803900960344842900709c600ac29284dd12d5034603884e30056012c29284dd0072401c07582b701fa4502025c03922de01c4015803d1e5e012c07582b701a20a048a040eba00e01c48b8807b169103460388039009600f401582b7009a1474a4b813c8097401c842834b22822c5c48e900709c6034474496b0807303cc0258039247a4562025c0f300e22b3c8b880eb00964564278916d2b522d62079c02b019301249e7407180e2401c06480d7009603ae9e7802a81af45bc01584ff023600f48ac802d01d642145658acf1bf2274c0a0872f03de2d62064c071200e48f406492af011f450401584ff210a023c41140c980e2401c01584ff0a0a1c948b8808d002e312205bc61b01e501c601e8f2f005601c405b92a309f204144ca4071807a3cbc06481612282035c842812900e2247206bc03d025245bc06b803d15964214015891d09fa2d4206bd2bd0059032609480d7210a247401584fd0192035e559802b09f202de951812e80f72794015c02b00f645c428680b70a1203161198af0816f00ac03d91710a22421405b80c480f700ac03d908501ae143c49e40d780f6421435d802b123a142c35d872f16b2224c578407b8d7600ac271803d2a8200b48b7810700f500ae06b80f9210a247401e8f2f01f2421401580d722e203fc8b78acb02160d04ac5913316b204644e9814103dd042e07f916f01ae45c48b5803d1e5e204c430923d2ada456207fc0f9210a035c8b8893122d6035c07c80ff0c3a1554112923d0c7219542ff86b10d6a0e2c94540ffa2e248f48ac84eb0aaa00f40c7923d22b2421431c8df9179a1ff207cc07b01ae041c06b917122d613bc01e916f086e00b206bd16b01ae03e49df810b200d03e607c9141210a03fc80381210e3250b41999132824300e4440915881ff421407c8129018903e606b916b159e401c27684e922b245b47449203097a453c09082be81af035c8038881011f2b3c0758719159e450424286ad011d03ae8ac803d22de00b401c40d781ae1c6421886d701921ab48998335067645048a782332da62bc206bc129007a45bc0689159005a02dc01c40d1886e0326094908512c60cfc8a085a92265021607f8f2e807b00f40428031051e421448e80b78e3a42148038b17067e5044899409f9d122c5a042c085293a45c401e80eb200d02168ac803d200e027c9f38038807b01fc01e808529be015c287809190362bc202bc50b01ad00e68a081110072015c21680a300624dcc01e892d01a202440b3865501f102462858a970a6900e602b842d01461974133916f210a00e48a08af1012202dc993850b210a06dc007832f129e5a344d04057885a028c13390850c16) (q (ReplayFast.packedGroup 6 0x19f40a4801f02e605bc08a8f508017006c005802d080e1e340198c10805b28b400d400baa82002400d94930cd648f4219959501aa19e4005816b297a101c36a877c8037006c01a802d01b100d6004807f0472012c99b83b5011e23e401a876b25b21da457f805318c9012e03f8104804f452c867912f22a6455402d8611043208fc35186011015006e00d80270cda1f043b4934a804f006c01380088037012c336935f018e19a432a87c12a12006c3b485d7159e077c3cf80cd2a823e5200dc6690caa19b4025935f018e006c7038395094a10c4b568638809719b433495090aa61f043b7865516d6175c0ef879f103e047400f402780fe08e2004c0a1010e009c9af81730012028404380270a7a10c438e853d26be031c09380dd00a22ad45b84009810e009c9af80a1018e002409380290096167c0378af08097049c05080090952035c043802726be031c1c2804b00d605cc7cb8b1117362a42025c0c7011626545bb81bb1ded009e336800992ba021c3e380a12d86002419e933501310026043895d2d865bbc004822d014200540458027009601a4203404b824e1a3433c801f009628e40638173013d009e04380090f8e08440498793019206949fc4009823e00c4093822d0012021c3e380a1003e4cd43f4869d039a009c04a804b12a207f46848eef08e63cb2004c07901420054043935f2b2a4fe439e954f26b21f1c6d9821114160ecc26c8091001249f406996a9024501e601880a1045a031c09381730a2646d403c40878052028453c811f03f2028453c867d010d0286050822d024e00c41da8041061223e400f80af011e2574051879307aa2bfc2668b57165a2d340e58b3b25264d0c45f40a38062049c1849337045a257404780a101de028c5b080bb236a2b7422384e3011a0fda051c7ad006201041848bb111f2381c3028252814301043368309018202840188b6b0eca1d6416080a311f208b40938031008203244ae8bb1003e2d842a788be814708b40938031076a077c4ae9243003e09445b0809c81430c24047803111f203043c5934b07fa5a5c3c98127076a0f5c1d48367067a007c04eca2f008259fa01dc01f01820bcc363803b1c0e19b4078807f04722dac1d4864701a259fa01dc041003a393c063840307ca005c0d6838b2b2a0cac1b48343007601f204dc7350e6623bc1644099891e098400f4087ad260eca03dc7c700f501a60348071075501e67c584cd098901c636e840680d72af45128a8d01ca2aea011c04f004600542a9821a80d3198c45582c0801314f403480a1001101a632d846a80cf08144458ce6809b17d432a89f0809312bc514402f8a920f9c053851a8007005c01787bd0eb2177c0018451000e48ec3ac809b0091000e29d800280931ef43ac85df0ede5bcc3938a75018e114437280070026494c19592e9246e02cc0dd804c805f1ef43ac85df0a7200bc9b88451298e03144c5853d01360a7c53c822d061500be3de85390eb2177ca8b8450800710c4a76808d002a1ef43ac85df0ede000c39385c10582045cad385410c6a1a242498525119202cc10a81f715ee09ac1438a63026d000e51e8ae900061ef444d88ff09961c344a985930c364b7404c85c10d1617fc29c853b14d620c432382d90d72537c0678229187a02cc1fd83c1013a01c2001ca3d005e3a7cb3d80630c460b0400187c1128e170c024941f00f1012651e967b1d3e188c160800300d22daa017ca3d00d202dcb77802f089a113c49186230582000c9af8049008214dc292800d011a02cc3d6814a809328f422785ef016e5bbc0f281b1045900be05b96ef00d6019c14f802f0092000c051822d28620c2a017c087005d028e0a2898a810f5bbc1da80410eca1d642af85df0a560b0497b8aee809302dcb77829f045a4d7c4c58a3d169601149af80b72dde3c1c0528747014500be51e96ef016e001c14f8b4b002601a416e80030f824d7c4c6898b019600ba001c003147a15240249431010e2bd450c40878a920124a18800322f501a604080cf1695000e0348a3d0eba1d44307801317d2001c2ef8e9f0abe005cb77852b000610cc079829f0156494c065920f05a501a63ae87510abe177c00d80490a5615242e088f4809328f400d80490eba1b3c368875101e6038c0344049810e01242a3859301b5012604396ef147a010429c852d0a4a2abc11180f50bde01244bc865d046600343148bea809303dc14f81e5009225b207bc29f0196079207ac017089e021c4c5800d0a3503ce3ae86cf0ed61d4400d86f081d7001424440e38ca245a203cc079094d037e09483d90d9901467a88f9909ee3e32021c051008606d40d380df0e46043206fc0912bf6150a048c01d0a8901461e785110366006c0da819b020602f41c6860502aa0142021c1b300362b3c0218539079e02f41c6878080872b3c0d9801b036a066c0d3804327d62dec0488157017a0e340fb823901be20ac0284033824e0524b4c803281b329e400f40c9859a032203cc079118d02460ee809081af00c44d340d1832e07d2064c935027502a63c883b0812307b40ff405790e22744a0f805d00ae262c00b866d24a2098404840a5808a427c1ab91b8800b17140548041019202a40d080d10b8a07e407080a50ade05ec10780d708c200144fd8793079603641bb8108800b02942e281f90ade) (ReplayFast.packedGroup 6 0x745c0403b803a26aa01cc015115100de00e8b86806b00749364033803a031a018c01d147500b600e8a24804700745384015802a00760038023001e01fc0fc80e1255200840118a850082003c63381f9004e007403f84ab0f7231bc5868417005a02e442a884d109e089c3ff882d1052071c151934317b619ccabb862b053a08d417281d10baa064200ec01d0062008c04e800e806301fc2ba81f4805f01fc721402180160002004c00b16ad0016284800b129d00060008c47157600140178007004e0e641f7802122710006002935f1576001c0008399001100160028399157500be01780070002062c00440059882009c002402f988a2aec1d28c45002e311c1f7800118521b0455d802708260814666884f0ef623042c581f080430f640008c29004e2aec095828c800b03ac2314001804e001406c807f245a2aec0008021161e0014590808918810086007807f000a31040008c3b041e07e45e48521017e02f45d5802102ea05e44978c0905ee32445ee4021800a003c03f820f13ae2f2405e800103f2148418f802f158e0f64010402f800a00bc623802107e62eaa017c5a5161e15bc0028c4115761eec19240058a7a31140028b0f157614dc1fc8c32800b2aec0008c3b26be311c396853d188a15ec361952e800300cc29e80330002311c9af8b0f157614dc0188c32800300cc29b8c33000a00bc29e8abb188a1ea40a68027074a000406f8076805f00bc55d4001988a1ea455d820313aa2764013818b2d6a0b7c428885700ea0002019c005188212b4007400594f600cc623814f000900ce55d87af07de514442888cb004214dc29e8c3303d23112002c00f1882009c2cc873700420f6444b818b000a118a010c00f1882009c010402f840a1ebc01387451556105c42a87ff11422c3c0178035185200cc1008c40806b163c0b44033961e14dc619853d00630fe4622402f815e2c3c05a804b14f500b61f880b905ad008e02080850cd9004e0118a6e801b19b4005c041002a001c00c80130f8e00340278699026200c40058394801b006400987c7008200b4063802f0d3a01040b980c7004e003401988e104b64ee41674033804e18e2017c027003200bca8e8638805f0034099402d802601049af80152b2a1f1c0ca401380260104007800d002a07e4026866a8027003c00681f90cfa010401e87f3002a01343df87370285003e013801e801b0104003800f2dde0034055932b1225003e0098031009e19f4b498041005a285c3798007005a004c0208063283e00c401983e70c4e569ca49804f2d8619f43f49693022e49b4017851b186e16b40078b8c8067004c018804f0082018c00381b08027001c019804f053e004c9df8033000e00d49b8804f0cfa00b4b49803724be04d40138bc2806f19f401680e8806b004c119867d005a010400a8007001a19ac074865500e204445c640138066013c00940338cfa00cc003869b026202dc329817d00aa48ac01a4033800e00ccadd8035803202aa019c02d000e074c3b38b63282614b4915837f2d86001ca068127077e007cb54822d04ea0272016c041002a001c006802d0cfa00cc055806d0bce0872019c02d0cfa010400a800700c600c402780ad043a03b42f3815d0a8900b600687bf0082005400396ef01564cac0318031142e03b4a0f80ad0152183c4918a3d2a321d5c3a886590a4a0d8405986e0804f009c0808260804f5ab40938025002a013c0198017015a02c45738ba3000e03b4aa88173010216347d44021800a4bf200ec041095100663a080188037012456d4019a47a001c2189541007e0c2a009c0070541004601b839f0105002e30e80aa80031fd444488cb00ce4de402c800080130234543804480031ebcb2a947509221b7c3008c8d0c221af445787cf0f96229c0c188b10cea0002003c00b002e34fcaca89ed0026002c00b95951a7e006c0038019008200541ca80270012013cb4c8195292601f40084013a66e001e01380070042002c00b95951a7e00b401a801b0082007c00e8255002650c49ac8c488043002c00b95951a7e00b401a801d284a315200ec00b008600ec13e4007804e002400d80350016005caca8d3f0042010400e83a7005a001c12b80d5283e2e0419582f2806b00841304027803608cc00580172b2a00640048013004e0662010c00b002e008400d8009008e009e019807a804300245ff8a490035004e00d867d02d60024156801b0082004c93694930cfa05ac004804f0fd25b0c00580170a92151c6358c370041004e00995410036002c00b866b0caa0082009c01b00260024027867d0d3a1fa4003800b002e035469f825706ce0042009c6570cc2591443c40118082030c4ab81fd2d66099452740078022001c00995050866002c00b801b004300cc31c40138012006c0098007246e035412182470016005c69f867d00c9004e0048013074e0d74a8b805d00360a24928806300be0044020828f00160e14413802700ae58ac0108c37038600f41ec87fd10c9009e00580170de6565400d9251104e002402782592d86084401c95050b7a0a141e480972d66009c3279106805b006c02080150daa18f436c40138026002c00b95950656004402e801b00120a2492888270082015c147804f296e00b43f48956805b025c59b400b8036002400580ad0f7e023402080c70332))) (q (ReplayFast.packedGroup 3 0x163b78757000a008c0238015008a012200bc00d002e009400c80330c7219540214009804e0084004801f046612bc00c800705860e640164009800e00240fa82a1006200a2005c00b003501360058baa8097002c63a4009854207d40044049870a043a00ac007009200e43de8015008e1dc2024c01d002e14f404681270072001c5e140398e12000401c80e6808f001c067404580161912021c00b0cd100fe003803e8047001c040400f80162552000c00f0016008c00040418016381a00ec00b004e0072011c2ab0942008a018c4af0061007600e80d88037007400d4015802a026a001c01d000500fe00a81e0807b) (q (ReplayFast.packedGroup 2 0xbc01d80010ed600e412e8011001601ca000c003007a00d49f3935f0076004c3e08007000a000402080170cba013411a8061001200dc015825680134d0c5209245288e1a24674873f0a6e14ac2b140038f82001c00285d703be00040048039002a000c24d800f007d00263e080050bae077c000804b0011) (ReplayFast.packedGroup 0 0x7400687c126be001c00c80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36151 : (runProg 6 (evenMask 217) (s36151,get4 s36151 0) p36151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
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
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h38 h76 h86 h88 h90 h96 h100 h102 h104 h108 h114 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36151 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,(R Z7083 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z4676,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5636,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2543 49),(R (R Z6376 u88 88) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z179,Z3703,(R Z7205 u88 88),Z179⟩,⟨Z990,Z4886,Z990,Z990⟩,⟨(R u38 Z1942 38),Z5923,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2846 127),Z6547,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4010 u36 36) u100 100),Z7387,(R Z400 u88 88)⟩,⟨Z1188,Z5134,Z1188,Z1188⟩,⟨Z2168,Z6086,Z2168,Z2168⟩,⟨(R Z3095 u44 44),Z6738,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4300 u86 86),Z7587,(R u79 Z658 79)⟩,⟨Z1392,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1392,Z1392⟩,⟨(R u38 Z2359 38),Z6203,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3242 63),Z6935,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,Z7109,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4736 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5767 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6418,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z7237,(R u65 Z227 65)⟩,⟨(R Z1022 u88 88),(R (R Z4951 u76 76) u86 86),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u38 Z2033 38),Z5984,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2920 49),Z6587,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4096 u76 76),Z7435,(R u65 Z449 65)⟩,⟨Z1273,Z5184,Z1273,Z1273⟩,⟨(R Z2212 u44 44),(R Z6114 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3115,(R Z6779 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z705,(R (R Z4432 u36 36) u100 100),Z7646,Z705⟩,⟨(R u32 Z1411 32),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2387,Z6244,Z2387,Z2387⟩,⟨(R u127 Z3261 127),Z6971,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,Z7133,(R u65 Z65 65)⟩,⟨Z948,Z4780,Z948,Z948⟩,⟨(R Z1788 u36 36),(R (R Z5783 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2691,Z6460,Z2691,Z2691⟩⟩,⟨⟨(R Z294 u86 86),Z3847,(R Z7275 u104 104),(R Z294 u86 86)⟩,⟨Z1079,(R Z5029 u76 76),Z1079,Z1079⟩,⟨Z2105,Z6031,Z2105,Z2105⟩,⟨Z2977,(R Z6631 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4160,(R (R Z7505 u88 88) u104 104),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1297 26),Z5218,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6139,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3165 127),(R Z6832 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z721,Z4502,Z7696,Z721⟩,⟨Z1479,(R Z5402 u86 86),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6298,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),Z6995,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z7177,(R u65 Z117 65)⟩,⟨Z974,Z4805,Z974,Z974⟩,⟨Z1912,Z5843,Z1912,Z1912⟩,⟨(R u113 Z2745 113),Z6503,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3881,Z7332,(R u79 Z335 79)⟩,⟨Z1142,(R Z5073 u86 86),Z1142,Z1142⟩,⟨Z2135,Z6058,Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6698,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,(R Z4256 u86 86),(R Z7530 u88 88),Z579⟩,⟨(R Z1363 u31 31),Z5295,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2330,Z6172,Z2330,Z2330⟩,⟨Z3216,(R Z6903 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4586 u36 36) u100 100),(R Z7751 u104 104),(R u79 Z745 79)⟩,⟨(R u32 Z1504 32),(R (R Z5472 u36 36) u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2514 49),Z6346,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,Z7040,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R Z7089 u88 88),(R u65 Z20 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4688,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5669 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6390 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3719,(R Z7211 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1004,(R Z4919 u76 76),Z1004,Z1004⟩,⟨Z2001,Z5954,Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z6558,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4034,(R Z7401 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R u32 Z1193 32),(R (R Z5151 u36 36) u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u108 Z2174 108),Z6091,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3100 108),Z6749,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z688,(R Z4310 u86 86),(R Z7614 u104 104),Z688⟩,⟨(R u26 Z1396 26),(R Z5347 u86 86),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2364,(R Z6208 u104 104),Z2364,Z2364⟩,⟨(R u127 Z3249 127),(R Z6947 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,Z7114,(R u1 Z37 1)⟩,⟨(R u26 Z875 26),(R Z4749 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5771 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z6426,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z238 65),Z3767,(R Z7241 u104 104),(R u65 Z238 65)⟩,⟨Z1039,(R Z4984 u76 76),Z1039,Z1039⟩,⟨Z2040,Z5992,Z2040,Z2040⟩,⟨(R u113 Z2943 113),(R Z6602 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,(R Z4106 u76 76),Z7441,Z459⟩,⟨(R Z1283 u90 90),(R Z5195 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2219 108),Z6122,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3125 63),(R Z6795 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z709,Z4452,(R Z7653 u104 104),Z709⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5378 u36 36) u86 86) u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2396 u102 102),Z6252,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3265 63),Z6978,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,Z7146,(R u65 Z69 65)⟩,⟨Z952,(R Z4784 u86 86),Z952,Z952⟩,⟨Z1809,(R (R Z5788 u36 36) u100 100),Z1809,Z1809⟩,⟨(R (R Z2697 u100 100) u114 114),(R Z6467 u104 104),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3859,(R Z7293 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1087,(R Z5033 u76 76),Z1087,Z1087⟩,⟨Z2110,Z6036,Z2110,Z2110⟩,⟨Z2986,(R Z6643 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z517 15),Z4180,(R Z7512 u88 88),(R u15 Z517 15)⟩,⟨(R u26 Z1301 26),Z5240,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6144 u104 104),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R Z3199 u54 54),(R Z6865 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4564 u36 36) u100 100),Z7711,(R u15 Z727 15)⟩,⟨Z1483,(R Z5408 u86 86),Z1483,Z1483⟩,⟨(R Z2476 u44 44),Z6308,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3317,(R Z7009 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,Z7185,(R u65 Z128 65)⟩,⟨Z978,Z4810,Z978,Z978⟩,⟨(R Z1920 u102 102),Z5856,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118),Z6519,(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3934 u36 36) u100 100),Z7342,(R u79 Z344 79)⟩,⟨Z1168,(R Z5081 u86 86),Z1168,Z1168⟩,⟨Z2143,Z6063,Z2143,Z2143⟩,⟨(R u127 Z3050 127),Z6714,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4268 u86 86),(R Z7543 u88 88),(R Z591 u44 44)⟩,⟨Z1370,Z5307,Z1370,Z1370⟩,⟨Z2344,Z6182,Z2344,Z2344⟩,⟨(R u118 Z3220 118),Z6907,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z749 79),Z4632,Z7765,(R u79 Z749 79)⟩,⟨Z1510,Z5489,Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z6354 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R Z7046 u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z7096,(R u65 Z24 65)⟩,⟨(R u79 Z788 79),Z4704,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5693,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u49 Z2597 49),Z6404,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3735,Z7216,(R u1 Z195 1)⟩,⟨Z1011,(R (R Z4937 u76 76) u86 86),Z1011,Z1011⟩,⟨Z2019,Z5962,Z2019,Z2019⟩,⟨Z2878,Z6567,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z415 1),(R Z4064 u76 76),(R Z7410 u88 88),(R u1 Z415 1)⟩,⟨(R u32 Z1199 32),(R (R Z5155 u36 36) u100 100),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2178 108),Z6100,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3107 108),Z6753,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z692,(R (R Z4332 u36 36) u100 100),Z7631,Z692⟩,⟨(R u32 Z1400 32),(R Z5351 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u38 Z2368 38),Z6219,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3253 127),(R Z6951 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3539,Z7119,(R u1 Z41 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z4758 u36 36) u100 100),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5775 u36 36) u100 100),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R Z2668 u36 36),Z6438,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z250,Z3794,Z7249,Z250⟩,⟨Z1064,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1064,Z1064⟩,⟨Z2050,(R Z6002 u104 104),Z2050,Z2050⟩,⟨(R u113 Z2953 113),Z6614,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4116 u76 76),(R Z7491 u88 88),(R u26 Z475 26)⟩,⟨(R u26 Z1289 26),(R Z5203 u86 86),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2230,Z6127,Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R Z6802 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z713,(R (R Z4476 u36 36) u100 100),(R Z7670 u104 104),Z713⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5390 u86 86),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2400 u102 102),(R Z6267 u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3269 63),Z6983,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R Z7157 u104 104),Z88⟩,⟨Z965,(R Z4791 u86 86),Z965,Z965⟩,⟨(R Z1815 u100 100),Z5824,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6480,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3864,(R Z7311 u88 88),(R u15 Z308 15)⟩,⟨(R Z1098 u54 54),(R Z5040 u76 76),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2116,(R Z6046 u88 88),Z2116,Z2116⟩,⟨Z3003,Z6659,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z550 79),(R Z4192 u86 86),(R Z7518 u88 88),(R u79 Z550 79)⟩,⟨(R u26 Z1305 26),(R (R Z5270 u36 36) u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2313,Z6155,Z2313,Z2313⟩,⟨(R u118 Z3208 118),(R Z6887 u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4574 u36 36) u100 100),Z7722,(R u15 Z732 15)⟩,⟨Z1495,(R Z5416 u86 86),Z1495,Z1495⟩,⟨(R u108 Z2492 108),Z6314,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3324,(R Z7016 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z149,Z3680,Z7192,Z149⟩,⟨Z982,(R (R Z4860 u36 36) u100 100),Z982,Z982⟩,⟨(R u38 Z1926 38),Z5865,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2814 63),Z6532,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z365,Z3982,Z7359,Z365⟩,⟨(R Z1177 u88 88),(R Z5086 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2153,Z6071,Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z6719,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4284 u86 86),(R (R Z7551 u88 88) u104 104),(R u15 Z633 15)⟩,⟨Z1377,(R Z5319 u86 86),Z1377,Z1377⟩,⟨(R u38 Z2350 38),Z6190,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3226,Z6916,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z753 79),Z4652,(R Z7799 u104 104),(R u79 Z753 79)⟩,⟨(R u32 Z1514 32),(R (R Z5609 u36 36) u100 100),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2532 113),(R Z6363 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,(R Z7054 u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,Z7104,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4720,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R (R Z5763 u36 36) u100 100),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2622 113),Z6411,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,Z7226,(R u1 Z213 1)⟩,⟨(R Z1018 u88 88),(R (R Z4945 u76 76) u86 86),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2027 u104 104),(R Z5976 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 Z2886 118),(R Z6574 u104 104),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4082 u36 36) u76 76) u100 100),Z7423,(R u65 Z440 65)⟩,⟨Z1205,Z5175,Z1205,Z1205⟩,⟨Z2182,Z6107,Z2182,Z2182⟩,⟨(R u108 Z3111 108),(R Z6765 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z697,Z4348,Z7640,Z697⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z5357 u86 86),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2380,Z6231,Z2380,Z2380⟩,⟨(R u127 Z3257 127),(R Z6958 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,Z7125,(R u1 Z45 1)⟩,⟨Z938,Z4771,Z938,Z938⟩,⟨Z1765,(R (R Z5779 u36 36) u100 100),Z1765,Z1765⟩,⟨(R Z2673 u36 36),Z6452,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u38 Z267 38),Z3826,(R Z7265 u104 104),(R u38 Z267 38)⟩,⟨(R Z1074 u86 86),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2095,Z6018,Z2095,Z2095⟩,⟨Z2961,Z6620,Z2961,Z2961⟩⟩,⟨⟨Z503,Z4132,(R Z7501 u88 88),Z503⟩,⟨(R u26 Z1293 26),(R Z5207 u86 86),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u108 Z2271 108),Z6132,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3154 127),Z6818,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z717,Z4490,Z7686,Z717⟩,⟨Z1465,(R Z5398 u86 86),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6284,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6989,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z7171,(R u1 Z92 1)⟩,⟨Z970,(R Z4796 u86 86),Z970,Z970⟩,⟨(R u38 Z1875 38),Z5833,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2738 113),Z6494,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,Z7320,(R u15 Z320 15)⟩,⟨Z1129,(R Z5052 u76 76),Z1129,Z1129⟩,⟨Z2130,Z6051,Z2130,Z2130⟩,⟨(R (R Z3016 u90 90) u114 114),Z6672,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z557 79),Z4228,(R (R Z7524 u88 88) u104 104),(R u79 Z557 79)⟩,⟨(R u26 Z1311 26),(R (R Z5275 u36 36) u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2321,Z6166,Z2321,Z2321⟩,⟨(R u118 Z3212 118),(R Z6894 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4579 u36 36) u100 100),Z7742,(R (R u15 Z741 15) u31 31)⟩,⟨Z1500,(R (R Z5466 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R Z6322 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,Z7023,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3690,Z7199,(R Z164 u36 36)⟩,⟨Z986,(R (R Z4864 u36 36) u100 100),Z986,Z986⟩,⟨(R u38 Z1933 38),Z5895,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2834 127),Z6539,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z377,Z3990,Z7374,Z377⟩,⟨Z1183,Z5095,Z1183,Z1183⟩,⟨(R u108 Z2163 108),(R Z6076 u104 104),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3071,Z6731,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),(R Z4292 u86 86),Z7567,(R u79 Z647 79)⟩,⟨Z1387,(R Z5324 u86 86),Z1387,Z1387⟩,⟨Z2355,Z6196,Z2355,Z2355⟩,⟨(R u63 Z3235 63),(R Z6925 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z758,Z4664,Z7812,Z758⟩,⟨(R u26 Z1519 26),(R (R Z5614 u36 36) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2536 113),(R Z6371 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,Z7071,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R Z7084 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4678,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5639,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2544 49),(R Z6379 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3704,(R Z7207 u88 88),(R Z188 u76 76)⟩,⟨Z998,(R (R (R Z4911 u36 36) u76 76) u100 100),Z998,Z998⟩,⟨Z1977,Z5931,Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6548,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4012 u36 36) u100 100),Z7396,(R Z401 u104 104)⟩,⟨(R u32 Z1190 32),Z5137,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2169,Z6087,Z2169,Z2169⟩,⟨(R Z3096 u44 44),Z6742,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4302 u86 86),Z7596,(R u79 Z659 79)⟩,⟨Z1393,(R Z5344 u86 86),Z1393,Z1393⟩,⟨Z2360,Z6204,Z2360,Z2360⟩,⟨(R u63 Z3244 63),Z6936,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,Z7110,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4738 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5768 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6419,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7238,(R u65 Z232 65)⟩,⟨Z1023,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1023,Z1023⟩,⟨(R u38 Z2034 38),Z5988,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2921 49),Z6588,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4098 u76 76),Z7436,(R u65 Z450 65)⟩,⟨Z1274,Z5186,Z1274,Z1274⟩,⟨(R Z2214 u44 44),(R Z6116 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3116 108),Z6782,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z706,Z4440,Z7648,Z706⟩,⟨(R u32 Z1412 32),(R (R (R Z5375 u36 36) u86 86) u100 100),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2390,Z6246,Z2390,Z2390⟩,⟨(R u127 Z3262 127),Z6972,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z7136,(R u65 Z66 65)⟩,⟨Z949,Z4781,Z949,Z949⟩,⟨(R Z1789 u36 36),(R (R Z5784 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6462,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨(R Z295 u102 102),Z3848,(R Z7277 u104 104),(R Z295 u102 102)⟩,⟨Z1081,(R Z5030 u76 76),Z1081,Z1081⟩,⟨Z2107,Z6032,Z2107,Z2107⟩,⟨(R u26 Z2978 26),(R Z6638 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z510 u90 90),Z4164,(R Z7508 u88 88),(R Z510 u90 90)⟩,⟨(R u26 Z1298 26),Z5219,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6140,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3166 127),Z6836,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z722,Z4506,(R Z7705 u104 104),Z722⟩,⟨Z1480,(R Z5403 u86 86),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6302,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),Z6997,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,Z7178,(R u65 Z118 65)⟩,⟨Z975,Z4806,Z975,Z975⟩,⟨Z1913,Z5845,Z1913,Z1913⟩,⟨(R u118 Z2781 118),Z6504,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3882,Z7333,(R u79 Z340 79)⟩,⟨(R Z1153 u31 31),(R Z5075 u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2136,Z6059,Z2136,Z2136⟩,⟨(R u63 Z3037 63),Z6699,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4262 u86 86),(R (R Z7532 u88 88) u104 104),(R Z588 u44 44)⟩,⟨(R Z1364 u31 31),Z5296,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2338,Z6174,Z2338,Z2338⟩,⟨(R u118 Z3217 118),Z6904,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4588 u36 36) u100 100),(R Z7753 u104 104),(R u79 Z746 79)⟩,⟨(R u26 Z1505 26),Z5481,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2515 49),Z6348,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,Z7041,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R Z7091 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4692,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5671 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6398 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3722,(R Z7212 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1005,(R (R Z4921 u76 76) u86 86),Z1005,Z1005⟩,⟨Z2002,Z5956,Z2002,Z2002⟩,⟨Z2855,Z6559,Z2855,Z2855⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4040,(R Z7403 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R u32 Z1196 32),(R (R Z5152 u36 36) u100 100),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u108 Z2175 108),Z6092,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3101,(R Z6750 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z689,(R Z4312 u86 86),(R Z7617 u104 104),Z689⟩,⟨(R u26 Z1397 26),(R Z5348 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u38 Z2365 38),Z6210,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3250 127),(R Z6948 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,Z7115,(R u1 Z38 1)⟩,⟨Z887,Z4751,Z887,Z887⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5772 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6428,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z7244,(R u65 Z239 65)⟩,⟨Z1046,(R Z4987 u76 76),Z1046,Z1046⟩,⟨(R u38 Z2044 38),Z5994,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2946 113),(R Z6603 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4108 u76 76),Z7443,(R u26 Z462 26)⟩,⟨(R Z1285 u90 90),(R Z5196 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2223 108),Z6123,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3126 63),(R Z6796 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z710,Z4462,(R Z7660 u104 104),Z710⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5379 u36 36) u86 86) u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2397,Z6256,Z2397,Z2397⟩,⟨(R u63 Z3266 63),Z6979,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7151,(R u65 Z70 65)⟩,⟨Z960,(R Z4786 u86 86),Z960,Z960⟩,⟨(R Z1812 u100 100),Z5818,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2699 u100 100) u114 114),Z6470,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3860,Z7296,(R (R Z299 u86 86) u102 102)⟩,⟨Z1088,(R Z5037 u76 76),Z1088,Z1088⟩,⟨Z2112,Z6040,Z2112,Z2112⟩,⟨Z2992,(R Z6644 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z518 15),Z4184,(R Z7513 u88 88),(R u15 Z518 15)⟩,⟨(R u26 Z1302 26),Z5245,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2295,Z6146,Z2295,Z2295⟩,⟨Z3200,(R Z6866 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4566 u36 36) u100 100),(R Z7712 u104 104),(R u15 Z728 15)⟩,⟨Z1491,(R Z5412 u86 86),Z1491,Z1491⟩,⟨(R Z2477 u44 44),Z6310,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3318,Z7010,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R Z7188 u88 88),(R u65 Z129 65)⟩,⟨Z979,Z4811,Z979,Z979⟩,⟨(R Z1922 u102 102),Z5858,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),Z6520,(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3976 u76 76),Z7345,(R u79 Z346 79)⟩,⟨Z1171,(R Z5082 u86 86),Z1171,Z1171⟩,⟨Z2144,Z6064,Z2144,Z2144⟩,⟨(R u127 Z3051 127),Z6715,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,(R (R (R Z4274 u36 36) u86 86) u100 100),(R (R Z7546 u88 88) u104 104),Z618⟩,⟨Z1371,(R Z5314 u86 86),Z1371,Z1371⟩,⟨Z2345,Z6184,Z2345,Z2345⟩,⟨(R u118 Z3221 118),Z6909,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z750 79),Z4634,Z7770,(R u79 Z750 79)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5490,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u49 Z2524 49),(R Z6356 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,Z7049,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,Z7097,(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z4708,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5704,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2598 49),Z6406,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,Z7217,(R u1 Z200 1)⟩,⟨Z1012,(R (R Z4939 u76 76) u86 86),Z1012,Z1012⟩,⟨Z2022,Z5964,Z2022,Z2022⟩,⟨(R Z2881 u54 54),Z6568,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4070 u76 76),Z7411,(R u1 Z426 1)⟩,⟨(R u32 Z1200 32),(R (R Z5156 u36 36) u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2179,Z6102,Z2179,Z2179⟩,⟨Z3108,(R Z6757 u104 104),Z3108,Z3108⟩⟩,⟨⟨Z694,Z4338,Z7633,Z694⟩,⟨(R u32 Z1401 32),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2375,Z6220,Z2375,Z2375⟩,⟨(R u127 Z3254 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,Z7120,(R u1 Z42 1)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z4761,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5776 u36 36) u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R Z2670 u36 36),Z6446,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z261,Z3799,(R Z7250 u104 104),Z261⟩,⟨(R Z1070 u86 86),(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2055 u36 36),(R Z6003 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2955 113),Z6615,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4120 u76 76),(R (R Z7494 u88 88) u104 104),(R u26 Z478 26)⟩,⟨(R u26 Z1290 26),(R Z5204 u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2235,Z6128,Z2235,Z2235⟩,⟨(R u127 Z3151 127),(R Z6803 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z714,Z4482,(R Z7672 u104 104),Z714⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5393 u86 86),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2401,(R Z6268 u104 104),Z2401,Z2401⟩,⟨(R u63 Z3270 63),Z6984,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,Z7159,(R u1 Z89 1)⟩,⟨Z966,(R Z4792 u86 86),Z966,Z966⟩,⟨Z1817,Z5828,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6482,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,(R (R Z7313 u88 88) u104 104),(R u15 Z309 15)⟩,⟨(R Z1100 u54 54),(R Z5042 u76 76),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2119,(R Z6047 u88 88),Z2119,Z2119⟩,⟨(R Z3012 u114 114),Z6663,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z551 79),Z4194,(R Z7519 u88 88),(R u79 Z551 79)⟩,⟨(R u26 Z1306 26),(R (R Z5272 u36 36) u100 100),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2315,Z6156,Z2315,Z2315⟩,⟨Z3209,Z6889,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4576 u36 36) u100 100),Z7729,(R u15 Z734 15)⟩,⟨Z1496,(R Z5417 u86 86),Z1496,Z1496⟩,⟨(R u108 Z2493 108),Z6316,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3325,(R Z7018 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z155,Z3682,Z7193,Z155⟩,⟨Z983,(R (R Z4861 u36 36) u100 100),Z983,Z983⟩,⟨(R u38 Z1928 38),Z5875,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2815 63),Z6534,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z366,Z3984,Z7361,Z366⟩,⟨(R Z1179 u88 88),(R Z5087 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2154,Z6072,Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z6720,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4286 u86 86),(R Z7553 u88 88),(R u15 Z634 15)⟩,⟨Z1381,(R Z5320 u86 86),Z1381,Z1381⟩,⟨Z2351,Z6192,Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z6920,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4656,(R Z7800 u104 104),(R u79 Z754 79)⟩,⟨(R u32 Z1515 32),(R (R Z5610 u36 36) u100 100),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2533 113),(R Z6364 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,Z7057,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3501,Z7106,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4732,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1659,(R (R Z5764 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2623 113),Z6412,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,Z7227,(R u65 Z221 65)⟩,⟨(R Z1019 u88 88),(R (R Z4948 u76 76) u86 86),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2028 u104 104),Z5978,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u118 Z2896 118),(R Z6575 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7427 u104 104),(R u65 Z441 65)⟩,⟨Z1235,Z5178,Z1235,Z1235⟩,⟨Z2187,Z6108,Z2187,Z2187⟩,⟨Z3112,Z6767,Z3112,Z3112⟩⟩,⟨⟨Z702,Z4354,Z7642,Z702⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5358 u86 86),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2381,Z6232,Z2381,Z2381⟩,⟨(R u127 Z3258 127),Z6959,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z7127,(R u65 Z62 65)⟩,⟨Z939,(R (R Z4774 u36 36) u100 100),Z939,Z939⟩,⟨Z1783,(R (R Z5780 u36 36) u100 100),Z1783,Z1783⟩,⟨Z2678,Z6454,Z2678,Z2678⟩⟩,⟨⟨Z268,Z3830,Z7268,Z268⟩,⟨Z1075,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1075,Z1075⟩,⟨Z2096,Z6026,Z2096,Z2096⟩,⟨Z2965,Z6626,Z2965,Z2965⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4140,(R Z7502 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1294 26),(R (R Z5212 u36 36) u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u108 Z2274 108),Z6134,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3162 127),Z6819,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z718,Z4494,Z7689,Z718⟩,⟨(R Z1470 u31 31),(R Z5399 u86 86),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6290,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6991,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,Z7173,(R u1 Z104 1)⟩,⟨Z971,(R Z4797 u86 86),Z971,Z971⟩,⟨Z1886,Z5834,Z1886,Z1886⟩,⟨(R u113 Z2739 113),Z6495,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,Z7321,(R u79 Z328 79)⟩,⟨Z1130,(R Z5054 u76 76),Z1130,Z1130⟩,⟨Z2131,Z6052,Z2131,Z2131⟩,⟨(R (R Z3017 u90 90) u114 114),Z6690,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R Z562 u76 76),Z4234,(R Z7525 u88 88),(R Z562 u76 76)⟩,⟨(R u26 Z1314 26),(R (R Z5276 u36 36) u100 100),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2326,Z6167,Z2326,Z2326⟩,⟨Z3213,Z6900,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4580 u36 36) u100 100),Z7744,(R u79 Z742 79)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R Z5469 u36 36) u100 100),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2510 49),(R Z6323 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3353,Z7031,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3691,(R Z7202 u88 88),(R Z165 u36 36)⟩,⟨Z987,(R (R Z4865 u36 36) u100 100),Z987,Z987⟩,⟨(R u38 Z1935 38),Z5903,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2837 127),Z6540,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z378,Z3992,Z7376,Z378⟩,⟨(R u32 Z1184 32),Z5097,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u108 Z2164 108),Z6078,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3086,Z6735,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z648 79),(R Z4294 u86 86),(R Z7571 u104 104),(R u79 Z648 79)⟩,⟨Z1388,(R Z5325 u86 86),Z1388,Z1388⟩,⟨(R u38 Z2356 38),Z6198,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3237 63),Z6929,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4666,(R Z7822 u104 104),(R u15 Z759 15)⟩,⟨Z1536,(R (R Z5615 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u113 Z2537 113),(R Z6372 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,Z7074,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R Z7085 u88 88),(R u1 Z18 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4680,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5665 u36 36) u100 100),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2545 49),(R Z6380 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3706,(R (R Z7208 u88 88) u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨Z999,(R Z4917 u76 76),Z999,Z999⟩,⟨Z1978,Z5939,Z1978,Z1978⟩,⟨(R u127 Z2849 127),Z6555,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4024,(R Z7399 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R u32 Z1191 32),(R (R Z5149 u36 36) u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2172,Z6088,Z2172,Z2172⟩,⟨(R Z3097 u44 44),Z6747,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4306 u86 86),Z7604,(R u79 Z660 79)⟩,⟨Z1394,(R Z5345 u86 86),Z1394,Z1394⟩,⟨(R u38 Z2362 38),(R Z6206 u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6939 u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3525,(R Z7111 u104 104),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5769 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6420,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,Z7239,(R u65 Z233 65)⟩,⟨Z1025,(R Z4979 u76 76),Z1025,Z1025⟩,⟨Z2038,Z5990,Z2038,Z2038⟩,⟨(R u49 Z2932 49),Z6598,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4100 u76 76),(R Z7437 u104 104),(R u65 Z452 65)⟩,⟨Z1277,Z5189,Z1277,Z1277⟩,⟨(R u108 Z2217 108),Z6118,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3117 108),(R Z6793 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z707,Z4442,Z7649,Z707⟩,⟨(R u32 Z1413 32),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2393,Z6248,Z2393,Z2393⟩,⟨(R u127 Z3263 127),Z6974,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z7139,(R u65 Z67 65)⟩,⟨Z950,Z4782,Z950,Z950⟩,⟨Z1791,(R (R Z5786 u36 36) u100 100),Z1791,Z1791⟩,⟨(R Z2695 u114 114),Z6464,(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3854,Z7289,(R (R Z296 u86 86) u102 102)⟩,⟨Z1082,(R Z5031 u76 76),Z1082,Z1082⟩,⟨Z2108,Z6034,Z2108,Z2108⟩,⟨(R u26 Z2981 26),(R Z6639 u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4168,(R Z7509 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1299 26),Z5221,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6142 u104 104),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3177,Z6842,Z3177,Z3177⟩⟩,⟨⟨Z723,(R (R Z4560 u36 36) u100 100),Z7706,Z723⟩,⟨Z1481,(R Z5404 u86 86),Z1481,Z1481⟩,⟨Z2454,Z6306,Z2454,Z2454⟩,⟨(R u127 Z3296 127),Z7000,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,Z7180,(R u65 Z126 65)⟩,⟨Z976,Z4808,Z976,Z976⟩,⟨(R Z1918 u102 102),Z5853,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),(R Z6507 u104 104),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R Z7336 u104 104),(R u79 Z341 79)⟩,⟨(R Z1154 u31 31),(R Z5076 u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2141,Z6060,Z2141,Z2141⟩,⟨(R u127 Z3045 127),Z6706,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4264 u86 86),(R (R Z7539 u88 88) u104 104),(R Z589 u44 44)⟩,⟨(R Z1366 u31 31),Z5299,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2342,Z6176,Z2342,Z2342⟩,⟨(R u118 Z3218 118),Z6905,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4624,Z7755,(R u79 Z747 79)⟩,⟨(R u26 Z1506 26),Z5483,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2516 49),(R Z6350 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3375,Z7042,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R Z7094 u88 88),(R u65 Z22 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4696,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5688,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z6400 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3724,(R Z7214 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1006,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1006,Z1006⟩,⟨Z2015,Z5958,Z2015,Z2015⟩,⟨Z2859,Z6560,Z2859,Z2859⟩⟩,⟨⟨Z406,(R Z4052 u76 76),(R (R Z7404 u88 88) u104 104),Z406⟩,⟨(R u32 Z1197 32),(R (R Z5153 u36 36) u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u108 Z2176 108),Z6098,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3105 108),Z6751,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z690,Z4320,Z7622,Z690⟩,⟨(R u26 Z1398 26),(R Z5349 u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u38 Z2366 38),Z6212,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3251 127),(R Z6949 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,Z7117,(R u1 Z39 1)⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),(R Z4752 u86 86),(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨Z1712,(R (R Z5773 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2656,Z6434,Z2656,Z2656⟩⟩,⟨⟨Z244,Z3774,Z7245,Z244⟩,⟨Z1048,(R Z4988 u76 76),Z1048,Z1048⟩,⟨(R u38 Z2045 38),Z5996,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2947 113),(R Z6604 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4112 u76 76),(R Z7489 u88 88),(R u26 Z471 26)⟩,⟨(R Z1286 u90 90),(R (R (R Z5198 u36 36) u86 86) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2224 108),Z6124,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3127 63),(R Z6798 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z711,Z4464,Z7663,Z711⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z5380 u36 36) u86 86) u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2398 u102 102),Z6260,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3267 63),Z6981,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R Z7152 u104 104),(R u65 Z71 65)⟩,⟨Z961,(R Z4787 u86 86),Z961,Z961⟩,⟨(R Z1813 u100 100),Z5819,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,Z6472,Z2700,Z2700⟩⟩,⟨⟨Z300,Z3861,(R Z7308 u88 88),Z300⟩,⟨Z1090,(R Z5038 u76 76),Z1090,Z1090⟩,⟨Z2113,Z6042,Z2113,Z2113⟩,⟨Z2994,(R Z6650 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z519 15),Z4188,(R Z7514 u88 88),(R u15 Z519 15)⟩,⟨(R u26 Z1303 26),(R (R Z5248 u36 36) u100 100),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2300,Z6147,Z2300,Z2300⟩,⟨(R Z3201 u54 54),Z6873,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4568 u36 36) u100 100),(R Z7714 u104 104),(R u15 Z730 15)⟩,⟨Z1492,(R Z5413 u86 86),Z1492,Z1492⟩,⟨Z2478,Z6311,Z2478,Z2478⟩,⟨Z3319,Z7012,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,Z7190,(R u65 Z130 65)⟩,⟨Z980,(R (R Z4828 u36 36) u100 100),Z980,Z980⟩,⟨Z1923,Z5859,Z1923,Z1923⟩,⟨(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118),Z6522,(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118)⟩⟩,⟨⟨Z349,Z3978,Z7354,Z349⟩,⟨Z1174,(R Z5084 u86 86),Z1174,Z1174⟩,⟨Z2145,Z6066,Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z6716,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4276 u36 36) u86 86) u100 100),(R (R Z7548 u88 88) u104 104),(R u15 Z621 15)⟩,⟨Z1375,(R Z5315 u86 86),Z1375,Z1375⟩,⟨Z2347,Z6186,Z2347,Z2347⟩,⟨Z3222,(R Z6910 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z751 79),Z4640,Z7772,(R u79 Z751 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5491,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2530 113),(R Z6358 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,Z7050,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R Z7100 u104 104),(R u65 Z26 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4716,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5761 u36 36) u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2610 49),Z6408,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3741,(R Z7220 u104 104),(R u1 Z201 1)⟩,⟨Z1016,(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),Z1016,Z1016⟩,⟨(R Z2024 u104 104),Z5968,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2883 u54 54),Z6571,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4072 u76 76),Z7412,(R u65 Z434 65)⟩,⟨Z1201,Z5166,Z1201,Z1201⟩,⟨Z2180,Z6104,Z2180,Z2180⟩,⟨(R u108 Z3109 108),Z6761,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z695,Z4340,Z7635,Z695⟩,⟨Z1404,(R Z5355 u86 86),Z1404,Z1404⟩,⟨Z2377,Z6222,Z2377,Z2377⟩,⟨(R u127 Z3255 127),(R Z6955 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R Z7121 u104 104),(R u1 Z43 1)⟩,⟨Z917,(R Z4768 u86 86),Z917,Z917⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5777 u36 36) u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2671 u36 36),Z6448,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u38 Z262 38),Z3800,Z7254,(R u38 Z262 38)⟩,⟨(R Z1071 u86 86),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6616,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z481,(R Z4126 u86 86),(R Z7497 u88 88),Z481⟩,⟨(R u26 Z1291 26),(R Z5205 u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2241,Z6130,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z6805 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z715,Z4484,Z7677,Z715⟩,⟨Z1447,(R Z5394 u86 86),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6272,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6985 u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,Z7162,(R u1 Z90 1)⟩,⟨Z967,(R Z4794 u86 86),Z967,Z967⟩,⟨(R u38 Z1873 38),Z5830,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6490,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3868,(R Z7317 u88 88),(R u15 Z315 15)⟩,⟨(R Z1101 u54 54),(R Z5043 u76 76),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2121,(R Z6048 u88 88),Z2121,Z2121⟩,⟨(R (R Z3013 u90 90) u114 114),Z6670,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z555 79),Z4206,(R Z7521 u88 88),(R u79 Z555 79)⟩,⟨(R u26 Z1307 26),(R (R Z5273 u36 36) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2318,Z6158,Z2318,Z2318⟩,⟨Z3210,Z6890,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4577 u36 36) u100 100),Z7733,(R u15 Z737 15)⟩,⟨Z1497,Z5439,Z1497,Z1497⟩,⟨(R u108 Z2499 108),Z6319,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3328,(R Z7019 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z158,Z3686,Z7194,Z158⟩,⟨Z984,(R (R Z4862 u36 36) u100 100),Z984,Z984⟩,⟨(R u38 Z1929 38),Z5879,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2820 63),Z6535,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z369,(R Z3986 u86 86),Z7367,Z369⟩,⟨(R Z1180 u88 88),(R (R Z5092 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2155,(R Z6074 u104 104),Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6727,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4288 u86 86),(R Z7556 u88 88),(R u79 Z645 79)⟩,⟨Z1382,(R Z5322 u86 86),Z1382,Z1382⟩,⟨Z2352,Z6194,Z2352,Z2352⟩,⟨(R u63 Z3233 63),Z6921,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4658,(R Z7802 u104 104),(R u79 Z755 79)⟩,⟨(R u32 Z1516 32),(R (R Z5611 u36 36) u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2534 113),(R Z6366 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,Z7067,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3505,Z7107,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4734 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5765 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),Z6414,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R Z7231 u104 104),(R u65 Z225 65)⟩,⟨Z1020,(R (R Z4949 u76 76) u86 86),Z1020,Z1020⟩,⟨Z2029,Z5980,Z2029,Z2029⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6576 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4092 u76 76),Z7433,(R u65 Z446 65)⟩,⟨(R u26 Z1236 26),Z5179,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨(R u108 Z3113 108),(R Z6772 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z703,Z4356,Z7644,Z703⟩,⟨(R u26 Z1408 26),(R Z5359 u86 86),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2384,Z6236,Z2384,Z2384⟩,⟨(R u127 Z3259 127),Z6960,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,Z7129,(R u65 Z63 65)⟩,⟨Z940,Z4776,Z940,Z940⟩,⟨(R Z1786 u36 36),(R (R Z5781 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2680,Z6456,Z2680,Z2680⟩⟩,⟨⟨Z275,Z3831,Z7269,Z275⟩,⟨Z1077,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1077,Z1077⟩,⟨Z2099,Z6028,Z2099,Z2099⟩,⟨Z2966,Z6627,Z2966,Z2966⟩⟩,⟨⟨(R Z507 u76 76),Z4142,(R Z7503 u88 88),(R Z507 u76 76)⟩,⟨(R u26 Z1295 26),Z5214,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 Z2280 108),Z6136,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3163 127),(R Z6822 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z719,Z4496,(R Z7690 u104 104),Z719⟩,⟨(R Z1471 u31 31),(R Z5400 u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6292,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3291 127),Z6993,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R Z7174 u88 88),(R u65 Z115 65)⟩,⟨Z972,(R Z4798 u86 86),Z972,Z972⟩,⟨Z1897,Z5839,Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6496,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3879,Z7329,(R u79 Z331 79)⟩,⟨Z1133,(R (R Z5063 u36 36) u100 100),Z1133,Z1133⟩,⟨Z2133,Z6054,Z2133,Z2133⟩,⟨Z3018,Z6691,Z3018,Z3018⟩⟩,⟨⟨Z567,Z4250,(R Z7527 u88 88),Z567⟩,⟨Z1341,Z5288,Z1341,Z1341⟩,⟨Z2327,Z6168,Z2327,Z2327⟩,⟨(R u118 Z3214 118),Z6901,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4582 u36 36) u100 100),Z7747,(R u79 Z743 79)⟩,⟨(R u32 Z1502 32),(R (R Z5470 u36 36) u100 100),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2511 49),Z6335,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3355,Z7033,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3697,(R Z7203 u88 88),(R Z167 u36 36)⟩,⟨Z988,(R (R Z4866 u36 36) u100 100),Z988,Z988⟩,⟨(R u38 Z1937 38),Z5911,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2840 127),(R Z6543 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z380,Z4000,(R Z7379 u104 104),Z380⟩,⟨Z1185,Z5098,Z1185,Z1185⟩,⟨(R u108 Z2165 108),Z6079,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3093,Z6736,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z656 79),(R Z4296 u86 86),Z7577,(R u79 Z656 79)⟩,⟨Z1389,(R Z5326 u86 86),Z1389,Z1389⟩,⟨(R u38 Z2357 38),Z6200,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3239 63),(R Z6932 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4668,(R Z7829 u104 104),(R u15 Z760 15)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5626,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2538 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3454,Z7081,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R (R Z7088 u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z4684,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z5666 u36 36) u100 100),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2549 49),(R Z6387 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3716,(R Z7209 u88 88),(R Z190 u100 100)⟩,⟨Z1000,(R Z4918 u76 76),Z1000,Z1000⟩,⟨Z1983,Z5943,Z1983,Z1983⟩,⟨(R u127 Z2850 127),Z6556,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4032,(R Z7400 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1192,(R (R Z5150 u36 36) u100 100),Z1192,Z1192⟩,⟨(R u108 Z2173 108),Z6090,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3099,Z6748,Z3099,Z3099⟩⟩,⟨⟨Z671,(R Z4308 u86 86),Z7611,Z671⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5346 u86 86),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u38 Z2363 38),(R Z6207 u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3248 127),(R Z6946 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,Z7112,(R u1 Z36 1)⟩,⟨Z864,(R Z4747 u76 76),Z864,Z864⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5770 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6423 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7240,(R u65 Z237 65)⟩,⟨Z1038,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1038,Z1038⟩,⟨Z2039,Z5991,Z2039,Z2039⟩,⟨(R u113 Z2940 113),Z6600,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,(R Z4104 u76 76),Z7440,Z455⟩,⟨(R Z1282 u90 90),(R Z5193 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2218 108),Z6120,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3119,(R Z6794 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z708,Z4444,Z7651,Z708⟩,⟨Z1429,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1429,Z1429⟩,⟨(R Z2395 u102 102),Z6250,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3264,(R Z6975 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,Z7144,(R u65 Z68 65)⟩,⟨Z951,Z4783,Z951,Z951⟩,⟨Z1808,(R (R Z5787 u36 36) u100 100),Z1808,Z1808⟩,⟨(R (R Z2696 u100 100) u114 114),(R Z6466 u104 104),(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3858,Z7291,(R (R Z297 u86 86) u102 102)⟩,⟨Z1084,(R Z5032 u76 76),Z1084,Z1084⟩,⟨Z2109,Z6035,Z2109,Z2109⟩,⟨(R u26 Z2984 26),(R Z6640 u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z512,Z4172,(R Z7511 u88 88),Z512⟩,⟨(R u26 Z1300 26),(R (R Z5237 u36 36) u100 100),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6143 u104 104),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R Z3198 u54 54),Z6847,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4562 u36 36) u100 100),Z7708,(R u15 Z726 15)⟩,⟨Z1482,(R Z5405 u86 86),Z1482,Z1482⟩,⟨(R Z2475 u44 44),Z6307,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3298 127),Z7008,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R Z7181 u104 104),(R u65 Z127 65)⟩,⟨Z977,Z4809,Z977,Z977⟩,⟨(R Z1919 u102 102),Z5855,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R (R Z2801 u86 86) u114 114) 118),Z6512,(R u118 (R (R Z2801 u86 86) u114 114) 118),(R u118 (R (R Z2801 u86 86) u114 114) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,Z7340,(R u79 Z343 79)⟩,⟨Z1167,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1167,Z1167⟩,⟨Z2142,Z6062,Z2142,Z2142⟩,⟨(R u127 Z3049 127),Z6713,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4266 u86 86),(R Z7542 u88 88),(R Z590 u44 44)⟩,⟨Z1369,Z5304,Z1369,Z1369⟩,⟨Z2343,(R Z6178 u88 88),Z2343,Z2343⟩,⟨Z3219,Z6906,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z748 79),Z4628,Z7758,(R u79 Z748 79)⟩,⟨Z1508,Z5484,Z1508,Z1508⟩,⟨(R u49 Z2517 49),(R Z6352 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3378,Z7043,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z7095,(R u65 Z23 65)⟩,⟨(R u79 Z786 79),Z4700,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u32 Z1617 32),Z5689,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2596 49),Z6402,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z194,Z3733,Z7215,Z194⟩,⟨Z1010,(R Z4935 u76 76),Z1010,Z1010⟩,⟨Z2016,Z5960,Z2016,Z2016⟩,⟨Z2865,Z6566,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4058 u76 76) u86 86),(R Z7408 u88 88),(R u1 Z414 1)⟩,⟨Z1198,(R (R Z5154 u36 36) u100 100),Z1198,Z1198⟩,⟨(R u108 Z2177 108),Z6099,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3106,Z6752,Z3106,Z3106⟩⟩,⟨⟨Z691,(R (R Z4330 u36 36) u100 100),Z7629,Z691⟩,⟨(R u32 Z1399 32),(R Z5350 u86 86),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2367,Z6218,Z2367,Z2367⟩,⟨(R u127 Z3252 127),(R Z6950 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3538,Z7118,(R u1 Z40 1)⟩,⟨(R (R Z913 u86 86) u114 114),Z4753,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R Z1736 u36 36),(R (R Z5774 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2665,Z6436,Z2665,Z2665⟩⟩,⟨⟨Z247,Z3793,Z7247,Z247⟩,⟨Z1063,(R Z4989 u76 76),Z1063,Z1063⟩,⟨(R u38 Z2046 38),Z6000,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2952 113),Z6607,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z472,(R Z4114 u76 76),(R Z7490 u88 88),Z472⟩,⟨Z1287,(R Z5201 u86 86),Z1287,Z1287⟩,⟨(R u108 Z2225 108),Z6126,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3128 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z712,Z4468,(R Z7669 u104 104),Z712⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5381 u36 36) u86 86) u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2399 u102 102),Z6264,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6982,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨Z87,Z3615,(R Z7154 u104 104),Z87⟩,⟨Z964,(R (R (R Z4789 u36 36) u86 86) u100 100),Z964,Z964⟩,⟨(R Z1814 u100 100),Z5823,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2719 49),Z6478,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3863,(R Z7309 u88 88),(R u15 Z302 15)⟩,⟨Z1093,(R Z5039 u76 76),Z1093,Z1093⟩,⟨Z2115,Z6043,Z2115,Z2115⟩,⟨Z2997,(R Z6651 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z531 15),(R Z4190 u86 86),(R (R Z7515 u88 88) u104 104),(R u15 Z531 15)⟩,⟨(R u26 Z1304 26),(R (R Z5269 u36 36) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2302,Z6148,Z2302,Z2302⟩,⟨(R Z3203 u54 54),Z6884,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4572 u36 36) u100 100),(R Z7717 u104 104),(R u15 Z731 15)⟩,⟨Z1494,(R Z5414 u86 86),Z1494,Z1494⟩,⟨(R Z2479 u44 44),Z6312,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3320,Z7015,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3670,Z7191,Z141⟩,⟨Z981,Z4836,Z981,Z981⟩,⟨(R u38 Z1925 38),Z5864,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2806,Z6530,Z2806,Z2806⟩⟩,⟨⟨Z353,Z3980,(R Z7355 u104 104),Z353⟩,⟨(R Z1176 u88 88),(R Z5085 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2146,Z6068,Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R Z6717 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4282 u86 86),(R (R Z7549 u88 88) u104 104),(R u15 Z622 15)⟩,⟨Z1376,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1376,Z1376⟩,⟨Z2348,Z6188,Z2348,Z2348⟩,⟨(R u118 Z3223 118),Z6914,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z752 79),Z4648,(R Z7797 u104 104),(R u79 Z752 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5499,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2531 113),(R Z6362 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z7052,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,Z7101,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4718,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z5762 u36 36) u100 100),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2621 113),Z6410,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,Z7224,(R u1 Z206 1)⟩,⟨(R Z1017 u88 88),(R (R Z4944 u76 76) u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2025 u104 104),(R Z5974 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2884,Z6572,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z437 65),(R Z4076 u76 76),Z7422,(R u65 Z437 65)⟩,⟨(R u32 Z1202 32),Z5167,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2181,Z6106,Z2181,Z2181⟩,⟨Z3110,Z6763,Z3110,Z3110⟩⟩,⟨⟨Z696,Z4344,(R Z7636 u104 104),Z696⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5356 u86 86),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2378,Z6230,Z2378,Z2378⟩,⟨(R u127 Z3256 127),(R Z6956 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,Z7124,(R u1 Z44 1)⟩,⟨Z922,Z4769,Z922,Z922⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5778 u36 36) u100 100),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R Z2672 u36 36),Z6450,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u38 Z263 38),Z3823,Z7256,(R u38 Z263 38)⟩,⟨(R Z1072 u86 86),(R (R (R Z5016 u36 36) u76 76) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2084,Z6016,Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z6619,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z492,(R Z4128 u86 86),(R Z7500 u88 88),Z492⟩,⟨(R u26 Z1292 26),(R Z5206 u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2269 108),Z6131,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3153 127),Z6817,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z716,Z4488,Z7684,Z716⟩,⟨Z1452,(R Z5396 u86 86),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6280,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),Z6988,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,Z7169,(R u1 Z91 1)⟩,⟨Z969,(R Z4795 u86 86),Z969,Z969⟩,⟨(R u38 Z1874 38),Z5832,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6492,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3874,(R Z7319 u88 88),(R u15 Z318 15)⟩,⟨(R Z1102 u54 54),(R Z5051 u76 76),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2125,Z6050,Z2125,Z2125⟩,⟨(R (R Z3015 u90 90) u114 114),Z6671,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4216 u36 36) u100 100),(R Z7523 u88 88),(R u79 Z556 79)⟩,⟨(R u26 Z1308 26),(R (R Z5274 u36 36) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2319,Z6159,Z2319,Z2319⟩,⟨(R u118 Z3211 118),Z6891,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4578 u36 36) u100 100),(R Z7741 u104 104),(R u15 Z739 15)⟩,⟨Z1499,Z5450,Z1499,Z1499⟩,⟨(R Z2504 u104 104),Z6320,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3351,(R Z7021 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z162,Z3689,(R Z7195 u104 104),Z162⟩,⟨Z985,(R (R Z4863 u36 36) u100 100),Z985,Z985⟩,⟨(R u38 Z1931 38),Z5883,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2826 63),Z6536,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z372,(R Z3988 u86 86),(R Z7370 u104 104),Z372⟩,⟨Z1181,Z5094,Z1181,Z1181⟩,⟨Z2156,(R Z6075 u104 104),Z2156,Z2156⟩,⟨Z3068,Z6728,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),(R Z4290 u86 86),(R Z7563 u88 88),(R u79 Z646 79)⟩,⟨Z1383,(R Z5323 u86 86),Z1383,Z1383⟩,⟨(R u38 Z2353 38),Z6195,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3234 63),Z6922,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4660,Z7804,(R u79 Z757 79)⟩,⟨(R u26 Z1517 26),(R (R Z5613 u36 36) u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2535 113),(R Z6368 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,(R Z7068 u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3506,Z7108,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4735 u76 76) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5766 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6416,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,Z7235,(R u65 Z226 65)⟩,⟨(R Z1021 u88 88),(R (R Z4950 u76 76) u86 86),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z2032 38),Z5982,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2912,Z6580,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),(R Z4094 u76 76),Z7434,(R u65 Z447 65)⟩,⟨(R u26 Z1241 26),Z5183,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2203,Z6112,Z2203,Z2203⟩,⟨(R u108 Z3114 108),Z6776,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z704,Z4360,(R Z7645 u104 104),Z704⟩,⟨(R u26 Z1410 26),(R Z5362 u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2386,Z6242,Z2386,Z2386⟩,⟨(R u127 Z3260 127),Z6970,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,Z7131,(R u65 Z64 65)⟩,⟨Z941,Z4778,Z941,Z941⟩,⟨(R Z1787 u36 36),(R (R Z5782 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2682,Z6458,Z2682,Z2682⟩⟩,⟨⟨Z284,Z3832,(R Z7274 u104 104),Z284⟩,⟨Z1078,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1078,Z1078⟩,⟨Z2104,Z6030,Z2104,Z2104⟩,⟨Z2968,Z6628,Z2968,Z2968⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4152 u36 36) u100 100),(R Z7504 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1296 26),Z5215,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6138,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3164 127),Z6826,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z720,Z4498,Z7693,Z720⟩,⟨Z1478,(R Z5401 u86 86),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6294 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6994 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,Z7176,(R u65 Z116 65)⟩,⟨Z973,(R (R Z4803 u36 36) u100 100),Z973,Z973⟩,⟨Z1911,Z5841,Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z6500,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3880,Z7331,(R u79 Z334 79)⟩,⟨Z1141,Z5069,Z1141,Z1141⟩,⟨Z2134,Z6056,Z2134,Z2134⟩,⟨(R u63 Z3024 63),Z6692,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z576,(R Z4254 u86 86),(R Z7528 u88 88),Z576⟩,⟨Z1343,Z5289,Z1343,Z1343⟩,⟨Z2329,Z6170,Z2329,Z2329⟩,⟨Z3215,Z6902,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4584 u36 36) u100 100),(R Z7750 u104 104),(R u79 Z744 79)⟩,⟨(R u32 Z1503 32),(R (R Z5471 u36 36) u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2512 49),Z6338,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3357,(R Z7039 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z173,Z3699,(R Z7204 u88 88),Z173⟩,⟨Z989,(R (R Z4867 u36 36) u100 100),Z989,Z989⟩,⟨(R u38 Z1939 38),Z5915,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2841 127),(R Z6544 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z390,Z4002,(R Z7380 u104 104),Z390⟩,⟨(R u32 Z1187 32),(R (R Z5128 u36 36) u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2166 108),Z6080,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3094 u44 44),Z6737,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4298 u86 86),(R Z7581 u104 104),(R u79 Z657 79)⟩,⟨Z1390,(R Z5340 u86 86),Z1390,Z1390⟩,⟨Z2358,Z6202,Z2358,Z2358⟩,⟨(R u63 Z3241 63),Z6934,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4672,Z7839,(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5634,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R (R u113 Z2540 113) u114 114),(R (R Z6375 u88 88) u104 104),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3456,(R Z7082 u88 88),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36151 ok36151)
