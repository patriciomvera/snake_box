import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s17915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105014500835364) (lf 57349) (lf 57349)) (node (lf 3288686605) (lf 91264834207782) (lf 3288686605) (lf 3288686605)) (lf 1810525) (lf 3473761)) (node (node (lf 11476770955) (lf 666607514057605128) (lf 11476770955) (lf 11476770955)) (node (lf 101717107859607) (lf 8707746009480191049784) (lf 101717107859607) (lf 101717107859607)) (lf 16040911015) (lf 13826023502)) (node (node (lf 963870385950048390) (lf 891789696731316236) (lf 963870385950048390) (lf 963870385950048390)) (lf 178125514752004) (lf 141303419347177) (lf 2064400)) (node (node (lf 15100813469) (lf 990873288056635412) (lf 15100813469) (lf 15100813469)) (lf 53331750412305) (lf 17248821441) (lf 123156980039726))) (node (node (node (lf 1335435) (lf 122610311200804) (lf 1335435) (lf 1335435)) (node (lf 131403384971407) (lf 1062942977795948586) (lf 131403384971407) (lf 131403384971407)) (lf 778319) (lf 3449251)) (node (node (lf 13892706443) (lf 6789149491433807593480) (lf 13892706443) (lf 13892706443)) (node (lf 3825541145) (lf 1044953867785797712) (lf 3825541145) (lf 3825541145)) (lf 16175145129) (lf 85763786211344)) (node (node (lf 14698111123) (lf 8707745985290935238668) (lf 14698111123) (lf 14698111123)) (lf 15638143175) (lf 16577781975) (lf 963883575726948376)) (node (node (lf 127005875314855) (lf 828755793682972708) (lf 127005875314855) (lf 127005875314855)) (lf 729171) (lf 3424537) (lf 131954281152576))) (node (node (node (lf 10000343173) (lf 860288695843356722) (lf 10000343173) (lf 10000343173)) (node (lf 7583703081) (lf 972878680487821360) (lf 7583703081) (lf 7583703081)) (lf 1153045214564909216) (lf 1335320)) (node (node (lf 10134659219) (lf 8117513223126915891208) (lf 10134659219) (lf 10134659219)) (lf 16980123835) (lf 9224444023324234301610) (lf 1080956277062172688)) (node (node (lf 121506840682645) (lf 990873288056274964) (lf 121506840682645) (lf 121506840682645)) (lf 15772278987) (lf 16980599021) (lf 8043708243428550230044)) (node (node (lf 57728185999399) (lf 129749620228132) (lf 57728185999399) (lf 57728185999399)) (lf 565269) (lf 3391803) (lf 105012487553032))) (node (node (node (lf 13355901063) (lf 122610311200848) (lf 13355901063) (lf 13355901063)) (node (lf 3825623077) (lf 118753162035248) (lf 3825623077) (lf 3825623077)) (lf 1990819) (lf 13087653934)) (node (node (lf 237589) (lf 972854491231846412) (lf 237589) (lf 237589)) (lf 1581121) (lf 16175194319) (lf 963883575726948368)) (node (node (lf 1564827) (lf 990873288056373268) (lf 1564827) (lf 1564827)) (lf 129755929673868) (lf 2056415) (lf 8265069178910537269288)) (node (node (lf 128105521160329) (lf 1062957271447273508) (lf 128105521160329) (lf 128105521160329)) (lf 53332287348761) (lf 3227975) (lf 860280997248581652)))) (node (node (node (node (lf 90119) (lf 14965669924) (lf 90119) (lf 90119)) (node (lf 7315218445) (lf 8560172046994641551398) (lf 7315218445) (lf 7315218445)) (lf 15101305051) (lf 3162467)) (node (node (lf 13624369291) (lf 7748299118475156291592) (lf 13624369291) (lf 13624369291)) (node (lf 7010591510958326464662) (lf 1044936275599687736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076870068535266164902) (lf 14362894422)) (node (node (lf 48932092846089) (lf 972854491231944716) (lf 48932092846089) (lf 48932092846089)) (lf 12027736550504854511682) (lf 140753663541484) (lf 10469212184)) (node (node (lf 417827) (lf 8117513229723985657876) (lf 417827) (lf 417827)) (lf 1513271052884099088) (lf 3219847) (lf 7600923349557583544374))) (node (node (node (lf 7158066364012550996100) (lf 129757338239012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 8707908131370195288106) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1827023) (lf 3383707)) (node (node (lf 927837190347636870) (lf 828737101985349640) (lf 927837190347636870) (lf 927837190347636870)) (lf 12416630952) (lf 7449960523) (lf 123151744958480)) (node (node (lf 51129237020685) (lf 8117513225325939146764) (lf 51129237020685) (lf 51129237020685)) (lf 14564237449) (lf 8255135803) (lf 1080981565829988376)) (node (node (lf 8486322024707362447522) (lf 1044928579017981988) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 6241804309) (lf 3440925) (lf 1135030265224888398))) (node (node (node (lf 13221666949) (lf 1044957721042681906) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446929) (lf 107757508788272) (lf 62126769446929) (lf 62126769446929)) (lf 1925349) (lf 1008895937198424092)) (node (node (lf 12013723795) (lf 6567707499954620760076) (lf 12013723795) (lf 12013723795)) (lf 16913006778) (lf 16175177963) (lf 963865983540641808)) (node (node (lf 121506572181645) (lf 6567788569145960087572) (lf 121506572181645) (lf 121506572181645)) (lf 14832722117) (lf 17249050845) (lf 8855446047466539712540)) (node (node (lf 57727649128485) (lf 1044932977064558628) (lf 57727649128485) (lf 57727649128485)) (lf 135804250415303) (lf 3440961) (lf 860268902083624972))) (node (node (node (lf 9740061023700435124228) (lf 1044957723190165586) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 417829) (lf 972892974139195440) (lf 417829) (lf 417829)) (lf 15638241477) (lf 12483584058)) (node (node (lf 10000416900) (lf 747674507178983436) (lf 10000416900) (lf 10000416900)) (lf 96718788228421268019740704) (lf 16040911055) (lf 13825064976)) (node (node (lf 8191210140627507527822) (lf 801722102901522452) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 44535523139655) (lf 1958111) (lf 8855446054063609479208)) (node (node (lf 1044936279962468488) (lf 972892974139195428) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1794139) (lf 3195211) (lf 1004400583371014164)))) (node (node (node (node (lf 1204357) (lf 107764957872164) (lf 1204357) (lf 1204357)) (node (lf 7315169293) (lf 828755793683021866) (lf 7315169293) (lf 7315169293)) (lf 16980386013) (lf 3228009)) (node (node (lf 1946296333) (lf 765686706262540296) (lf 1946296333) (lf 1946296333)) (node (lf 9076653868811560468630) (lf 8707908139066776682552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 197919140266024) (lf 15033983072)) (node (node (lf 3959660571) (lf 7231952416195958210572) (lf 3959660571) (lf 3959660571)) (lf 15503843527) (lf 16577880243) (lf 1080959575597105176)) (node (node (lf 335909) (lf 91262686642212) (lf 335909) (lf 335909)) (lf 133605092909203) (lf 3293449) (lf 131953610063926))) (node (node (node (lf 2483101701) (lf 860285396771553322) (lf 2483101701) (lf 2483101701)) (node (lf 4362477615) (lf 972875381952888880) (lf 4362477615) (lf 4362477615)) (lf 106390194929471084095537184) (lf 123156241842192)) (node (node (lf 44531361882121) (lf 1044909887320358920) (lf 44531361882121) (lf 44531361882121)) (lf 11585104751532957843482) (lf 16846266603) (lf 927827290380009488)) (node (node (lf 10478164982626875817996) (lf 765693303332306964) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 118760544960648) (lf 16980598971) (lf 1080987063388209176)) (node (node (lf 1384489) (lf 107756703318052) (lf 1384489) (lf 1384489)) (lf 6241853509) (lf 3424553) (lf 131955757547606))) (node (node (node (lf 4765048839) (lf 1004418178912763974) (lf 4765048839) (lf 4765048839)) (node (lf 133603213631667) (lf 1044942872669356080) (lf 133603213631667) (lf 133603213631667)) (lf 1925351) (lf 927833893154439208)) (node (node (lf 14161436819) (lf 7969660049559096819724) (lf 14161436819) (lf 14161436819)) (lf 532543) (lf 16980517101) (lf 1080963973643681808)) (node (node (lf 221199) (lf 801722100888240148) (lf 221199) (lf 221199)) (lf 14832722061) (lf 115457138689183988937637950) (lf 8855220874082240544808)) (node (node (lf 31339370061833) (lf 101160438923300) (lf 31339370061833) (lf 31339370061833)) (lf 9076798002144061571270) (lf 3547567) (lf 1004418175020449804))) (node (node (node (lf 11342520455) (lf 1044957723861254236) (lf 11342520455) (lf 11342520455)) (node (lf 466965) (lf 1062968266563715120) (lf 466965) (lf 466965)) (lf 7047274567) (lf 1008911880586788928)) (node (node (lf 3691192343) (lf 6789167508031340363788) (lf 3691192343) (lf 3691192343)) (lf 565315) (lf 1974385) (lf 1008926169741606928)) (node (node (lf 6509830173) (lf 828743700665794580) (lf 6509830173) (lf 6509830173)) (lf 131405532717199) (lf 8657969249) (lf 1135039058767904808)) (node (node (lf 102816082649227) (lf 1044953867785797668) (lf 102816082649227) (lf 102816082649227)) (lf 121510733439179) (lf 3178833) (lf 1004413777510744084)))) (node (node (node (node (lf 1204359) (lf 115461539381284) (lf 1204359) (lf 1204359)) (node (lf 91276186993368266130636814) (lf 93463857463338) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1135030266232520860) (lf 3482023)) (node (node (lf 1171471) (lf 882780298319003656) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 8117513256112264724548) (lf 3825655833) (lf 3825655833)) (lf 15638257833) (lf 138554572562544)) (node (node (lf 10537361547) (lf 7969822179145682452492) (lf 10537361547) (lf 10537361547)) (lf 8486466157489704943750) (lf 1126035163082014898) (lf 12482723864)) (node (node (lf 100617059377319) (lf 972868784883023908) (lf 100617059377319) (lf 100617059377319)) (lf 1089990970752647314) (lf 3440913) (lf 113262583201856))) (node (node (node (lf 2483200005) (lf 12818448432) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446959) (lf 891813885987192880) (lf 62126769446959) (lf 62126769446959)) (lf 1153045214564942040) (lf 105564055535640)) (node (node (lf 82209907356971112272592904) (lf 8707691939896383438856) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12550758555) (lf 16040943787) (lf 783718697226534928)) (node (node (lf 10537361549) (lf 891794094777729044) (lf 10537361549) (lf 10537361549)) (lf 1663051) (lf 16846250171) (lf 2064408)) (node (node (lf 57727112241189) (lf 115454224236580) (lf 57727112241189) (lf 57727112241189)) (lf 5973254165) (lf 3506479) (lf 131956428636256))) (node (node (node (lf 13355786375) (lf 1004421477716131914) (lf 13355786375) (lf 13355786375)) (node (lf 1089973376620322978) (lf 990900775847247920) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1990891) (lf 11275624488)) (node (node (lf 1946361877) (lf 76969035464716) (lf 1946361877) (lf 1946361877)) (lf 1581247) (lf 7584211023) (lf 1008911876090232848)) (node (node (lf 1319055) (lf 909808493555744788) (lf 1319055) (lf 1319055)) (lf 15906414733) (lf 2105567) (lf 102265856147496)) (node (node (lf 89464347826477860678565896) (lf 945863679390810148) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9076798001593970114710) (lf 3293509) (lf 105013292859412))) (node (node (node (lf 5033271307) (lf 6789032397843495747592) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407757334) (lf 828760193340211250) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16577798375) (lf 138551351337024)) (node (node (lf 14429642899) (lf 8707628891700623392780) (lf 14429642899) (lf 14429642899)) (lf 1630403) (lf 62129454063665) (lf 15033171984)) (node (node (lf 4362346513) (lf 7748515297854340235284) (lf 4362346513) (lf 4362346513)) (lf 1071978770998050958) (lf 17249050849) (lf 105564793733166)) (node (node (lf 1053937981793255562) (lf 765703199339659302) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 8191345281055680184474) (lf 3359067) (lf 1004421474092253204))))) (node (node (node (node (node (lf 90117) (lf 105014769303588) (lf 90117) (lf 90117)) (node (lf 7315267627) (lf 972868784883105830) (lf 7315267627) (lf 7315267627)) (lf 6510321755) (lf 3490145)) (node (node (lf 11476787339) (lf 666607514862911496) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669479) (lf 8707755016679445807160) (lf 135802102669479) (lf 135802102669479)) (lf 16577781959) (lf 138552290861134)) (node (node (lf 31337759285257) (lf 909804095509233676) (lf 31337759285257) (lf 31337759285257)) (lf 1876165) (lf 1153054011731837160) (lf 927827290380009496)) (node (node (lf 15101075617) (lf 1044916484390387732) (lf 15101075617) (lf 15101075617)) (lf 62127843434513) (lf 1157563658807279808) (lf 131953073193006))) (node (node (node (lf 1597579) (lf 127556167467044) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 8707746001783609655338) (lf 131403384938639) (lf 131403384938639)) (lf 1843423) (lf 3187075)) (node (node (lf 11745222791) (lf 8560036922513145774088) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719529) (lf 1062968266563715152) (lf 106115288719529) (lf 106115288719529)) (lf 1080992019110461608) (lf 92361661284368)) (node (node (lf 14698111115) (lf 972854491232206860) (lf 14698111115) (lf 14698111115)) (lf 14564253833) (lf 16577781943) (lf 13825064984)) (node (node (lf 100617059360903) (lf 882798990016725028) (lf 100617059360903) (lf 100617059360903)) (lf 5973368853) (lf 3490073) (lf 1135039060378517568))) (node (node (node (lf 13221568645) (lf 972882534818578482) (lf 13221568645) (lf 13221568645)) (node (lf 4362477585) (lf 1044936275599491120) (lf 4362477585) (lf 4362477585)) (lf 876647) (lf 1597464)) (node (node (lf 10403094675) (lf 8707836055084459556872) (lf 10403094675) (lf 10403094675)) (lf 16980074653) (lf 1941613) (lf 11274616848)) (node (node (lf 10805813389) (lf 1044916484390027284) (lf 10805813389) (lf 10805813389)) (lf 13893197963) (lf 16980599005) (lf 8265069172313467502620)) (node (node (lf 57727112241161) (lf 891810587452260388) (lf 57727112241161) (lf 57727112241161)) (lf 1761367) (lf 3350935) (lf 1004418174752014344))) (node (node (node (lf 13356032135) (lf 127558314950736) (lf 13356032135) (lf 13356032135)) (node (lf 3825623061) (lf 120952453726256) (lf 3825623061) (lf 3825623061)) (lf 1597603) (lf 12215148598)) (node (node (lf 85771907383428) (lf 990868890009763852) (lf 85771907383428) (lf 85771907383428)) (lf 11806208975238511067168) (lf 16175194287) (lf 981897974504865808)) (node (node (lf 1237135) (lf 1044916484390125588) (lf 1237135) (lf 1237135)) (lf 129757137682572) (lf 2056383) (lf 8855364989270316662824)) (node (node (lf 101166412513416) (lf 972888576092618788) (lf 101166412513416) (lf 101166412513416)) (lf 6510288921) (lf 3293511) (lf 105013292957716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105015306240036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288637453) (lf 1044926379995037734) (lf 3288637453) (lf 3288637453)) (lf 16980353243) (lf 3195235)) (node (node (lf 13624500363) (lf 8117233999950018412552) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925158) (lf 1062950674377605176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1908841) (lf 14631329882)) (node (node (lf 84626873552489231146975240) (lf 990868890009862156) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12027736546106338197510) (lf 140753663541480) (lf 1080956277062172696)) (node (node (lf 1368227) (lf 8117540251321749930004) (lf 1368227) (lf 1368227)) (lf 1513271053890756624) (lf 3227907) (lf 8855301946572114755638))) (node (node (node (lf 1089541) (lf 860285396503117862) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 828760191729549360) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1843297) (lf 3539327)) (node (node (lf 26939175854093) (lf 882780298319101960) (lf 26939175854093) (lf 26939175854093)) (lf 105565532897448) (lf 8255266891) (lf 131948911722512)) (node (node (lf 10477894764999764770828) (lf 8707836057283482812428) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 15637979273) (lf 16980599027) (lf 14362001432)) (node (node (lf 8486285992611741450374) (lf 1062942977795899428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 680005) (lf 3359007) (lf 131955220676686))) (node (node (node (lf 882786900221427845) (lf 1004418178778546244) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1466419) (lf 945863679390810160) (lf 1466419) (lf 1466419)) (lf 1990885) (lf 10940022812)) (node (node (lf 14161207443) (lf 6789068428839538032652) (lf 14161207443) (lf 14161207443)) (lf 138551351525532) (lf 16980484331) (lf 1080959575597105168)) (node (node (lf 14832345237) (lf 765693303735009300) (lf 14832345237) (lf 14832345237)) (lf 15906463941) (lf 16980484317) (lf 1135030261869445148)) (node (node (lf 31338833158153) (lf 882806686598234148) (lf 31338833158153) (lf 31338833158153)) (lf 119311441649815) (lf 3473729) (lf 1004384090159480844))) (node (node (node (lf 9740061028098481635332) (lf 1004423677678944344) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 417813) (lf 990907372917112880) (lf 417813) (lf 417813)) (lf 15906676933) (lf 927847087293972544)) (node (node (lf 85771907383428) (lf 6789149493632830849036) (lf 85771907383428) (lf 85771907383428)) (lf 12953526433) (lf 16040911023) (lf 138552290164752)) (node (node (lf 2214830105) (lf 7969795161945964691476) (lf 2214830105) (lf 2214830105)) (lf 100948774286038799349235726) (lf 1958079) (lf 123156577386536)) (node (node (lf 127555698237576) (lf 990907372917112868) (lf 127555698237576) (lf 127555698237576)) (lf 51133398278219) (lf 3244363) (lf 860288693830090772)))) (node (node (node (node (lf 1335429) (lf 108864469516324) (lf 1335429) (lf 1335429)) (node (lf 1351139265060569100) (lf 882798990016774186) (lf 1351139265060569100) (lf 1351139265060569100)) (lf 15101304989) (lf 3309929)) (node (node (lf 10537246859) (lf 74770012209160) (lf 10537246859) (lf 10537246859)) (node (lf 1515577) (lf 1044942872669454404) (lf 1515577) (lf 1515577)) (lf 197919610052648) (lf 138553498820704)) (node (node (lf 6107144219) (lf 7453313345080875483148) (lf 6107144219) (lf 6107144219)) (lf 13893165191) (lf 16846315731) (lf 11677319192)) (node (node (lf 1368103) (lf 828753594659684388) (lf 1368103) (lf 1368103)) (lf 1089990970954113218) (lf 3326217) (lf 123157785346106))) (node (node (node (lf 4630585349) (lf 1004423674591936554) (lf 4630585349) (lf 4630585349)) (node (lf 3288719377) (lf 990889780730806320) (lf 3288719377) (lf 3288719377)) (lf 106390194929471084095471648) (lf 131952334995472)) (node (node (lf 44533509398541) (lf 1062924286098276360) (lf 44533509398541) (lf 44533509398541)) (lf 12550824107) (lf 15906726091) (lf 1008892084880637968)) (node (node (lf 86322065875085) (lf 81367081975828) (lf 86322065875085) (lf 86322065875085)) (lf 127556637982856) (lf 16846315739) (lf 15033171992)) (node (node (lf 26940786663461) (lf 108856349163556) (lf 26940786663461) (lf 26940786663461)) (lf 761945) (lf 3391789) (lf 123159932829786))) (node (node (node (lf 9597689991) (lf 1004423676470984774) (lf 9597689991) (lf 9597689991)) (node (lf 133602945163411) (lf 1062957271447273520) (lf 133602945163411) (lf 133602945163411)) (lf 1990887) (lf 927848736896958504)) (node (node (lf 7748434236364146507923) (lf 8117234002149041668108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 516155) (lf 16980484325) (lf 12214255632)) (node (node (lf 86441664369572614215221262) (lf 828743699055116308) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 15906463885) (lf 2105595) (lf 95668786282536)) (node (node (lf 57728186064937) (lf 972878680487821348) (lf 57728186064937) (lf 57728186064937)) (lf 8191327264458147414166) (lf 3178821) (lf 1004421473555382284))) (node (node (node (lf 11342520453) (lf 1062972122370768988) (lf 11342520453) (lf 11342520453)) (node (lf 303125) (lf 1044956066809086000) (lf 303125) (lf 303125)) (lf 7047274535) (lf 1080969474624847936)) (node (node (lf 5838675991) (lf 7231889365801174908940) (lf 5838675991) (lf 5838675991)) (lf 581699) (lf 62129722695761) (lf 14630469648)) (node (node (lf 2214797329) (lf 8117396136133673811988) (lf 2214797329) (lf 2214797329)) (lf 131405532684431) (lf 8657969217) (lf 16912810024)) (node (node (lf 129205167055019) (lf 1062968266563715108) (lf 129205167055019) (lf 129205167055019)) (lf 138003542139091) (lf 3211601) (lf 122605479264276)))) (node (node (node (node (lf 1335431) (lf 118760074313764) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169870) (lf 972870983906361386) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 794719) (lf 3506545)) (node (node (lf 3154255887) (lf 972852292208590856) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558553) (lf 8117540277710028996676) (lf 35737953558553) (lf 35737953558553)) (lf 16175145189) (lf 138554572824688)) (node (node (lf 12550643867) (lf 8117396131735627300876) (lf 12550643867) (lf 12550643867)) (lf 14564253893) (lf 7986667575) (lf 1008911876090232856)) (node (node (lf 96218610196615) (lf 1044926379994693668) (lf 96218610196615) (lf 96218610196615)) (lf 8929206034056095482002) (lf 3457297) (lf 8855401031261475225664))) (node (node (node (lf 4630683653) (lf 122610311200816) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688721) (lf 909828284765110320) (lf 62125695688721) (lf 62125695688721)) (lf 1013431976714764448) (lf 113260637044760)) (node (node (lf 82209907429036952849072140) (lf 7748515291257270468616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16845856939) (lf 16846250187) (lf 864783491727163408)) (node (node (lf 14832345243) (lf 81369229459476) (lf 14832345243) (lf 14832345243)) (lf 12175256455500754599946) (lf 16846119099) (lf 8855193845887406506012)) (node (node (lf 31339370061863) (lf 118753161773092) (lf 31339370061863) (lf 31339370061863)) (lf 729109) (lf 3391797) (lf 1135039062526001248))) (node (node (node (lf 11208351879) (lf 1004423676739420234) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177395601554) (lf 972888576092618800) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1925315) (lf 13087604776)) (node (node (lf 1946361877) (lf 828739301008506892) (lf 1946361877) (lf 1946361877)) (lf 1564859) (lf 7584210991) (lf 1080969471201902608)) (node (node (lf 1564833) (lf 81369229557780) (lf 1564833) (lf 1564833)) (lf 15906611341) (lf 2105535) (lf 8855301938875533361192)) (node (node (lf 101716168335497) (lf 972885277557686308) (lf 101716168335497) (lf 101716168335497)) (lf 1777753) (lf 3342661) (lf 122605478903828))) (node (node (node (lf 5033517067) (lf 7231754255613330292744) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957927) (lf 7969822200036403380274) (lf 101717107957927) (lf 101717107957927)) (lf 15638257863) (lf 1008919577168183374)) (node (node (lf 12282159239) (lf 801717702841729036) (lf 12282159239) (lf 12282159239)) (lf 1663171) (lf 111225898279995991998988336) (lf 138553498271760)) (node (node (lf 6509830161) (lf 7969876226739257507860) (lf 6509830161) (lf 6509830161)) (lf 1071978770998018190) (lf 17249050817) (lf 1135012670891098158)) (node (node (lf 1053944578863022218) (lf 801731996492890150) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 9224371956933029675162) (lf 3318163) (lf 1004423673115541524))))) (node (node (node (node (node (lf 286725) (lf 122606955348004) (lf 286725) (lf 286725)) (node (lf 2885984269) (lf 1044926379994775590) (lf 2885984269) (lf 2885984269)) (lf 6241869853) (lf 3514795)) (node (node (lf 13624270987) (lf 6567707497755597504520) (lf 13624270987) (lf 13624270987)) (node (lf 100617327796375) (lf 8560199078488010473528) (lf 100617327796375) (lf 100617327796375)) (lf 16577781927) (lf 1080981569252753494)) (node (node (lf 48929945329673) (lf 76971183046668) (lf 48929945329673) (lf 48929945329673)) (lf 1613957) (lf 1153054011731837160) (lf 1008892084880637976)) (node (node (lf 123158188531868) (lf 1062930883168305172) (lf 123158188531868) (lf 123158188531868)) (lf 62128917192721) (lf 3187075) (lf 1135039059170557998))) (node (node (node (lf 1335443) (lf 127558314950692) (lf 1335443) (lf 1335443)) (node (lf 855780147877691534) (lf 1062942977796210730) (lf 855780147877691534) (lf 855780147877691534)) (lf 1827035) (lf 3219847)) (node (node (lf 13892706439) (lf 765686706665242632) (lf 13892706439) (lf 13892706439)) (node (lf 105565532897448) (lf 8117540285406610391122) (lf 105565532897448) (lf 105565532897448)) (lf 7315742795) (lf 95660598820880)) (node (node (lf 14698373275) (lf 990868890010124300) (lf 14698373275) (lf 14698373275)) (lf 15637995657) (lf 16577650871) (lf 138552290164760)) (node (node (lf 127005875364007) (lf 93463857414180) (lf 127005875364007) (lf 127005875364007)) (lf 6241804357) (lf 3375389) (lf 8265123242996786741326))) (node (node (node (lf 10000375941) (lf 1004421476105519154) (lf 10000375941) (lf 10000375941)) (node (lf 7583834161) (lf 1062950674377408560) (lf 7583834161) (lf 7583834161)) (lf 1594332549051072546) (lf 864780749122306076)) (node (node (lf 12013707411) (lf 666609713080860684) (lf 12013707411) (lf 12013707411)) (lf 16980123805) (lf 200118633341034) (lf 138549739716624)) (node (node (lf 14832378013) (lf 1062930883167944724) (lf 14832378013) (lf 14832378013)) (lf 14698504331) (lf 141304224653533) (lf 8855364982673246896156)) (node (node (lf 31339370061861) (lf 97861903990820) (lf 31339370061861) (lf 31339370061861)) (lf 119311441748167) (lf 3375425) (lf 1004423672310235144))) (node (node (node (lf 1122313) (lf 1004421478253002834) (lf 1122313) (lf 1122313)) (node (lf 466995) (lf 127550328799280) (lf 466995) (lf 466995)) (lf 8929278100447367282850) (lf 13087719478)) (node (node (lf 85771907383428) (lf 1044912086343516172) (lf 85771907383428) (lf 85771907383428)) (lf 11806492703664705568800) (lf 16040943823) (lf 1008919572671741968)) (node (node (lf 1564823) (lf 1062930883168043028) (lf 1564823) (lf 1564823)) (lf 129757137633420) (lf 2023663) (lf 113260972589096)) (node (node (lf 127555698237606) (lf 127550328799268) (lf 127555698237606) (lf 127555698237606)) (lf 15101272279) (lf 3342663) (lf 122605479002132)))) (node (node (node (node (lf 1106053) (lf 122607492284452) (lf 1106053) (lf 1106053)) (node (lf 7315267621) (lf 8560262118987189125158) (lf 7315267621) (lf 7315267621)) (lf 14832853149) (lf 3178857)) (node (node (lf 7453250302387237781643) (lf 8707529810309797806088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925142) (lf 8117513249515194957880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 197919610052710) (lf 1080987066810892384)) (node (node (lf 84628054252200188107210772) (lf 1044912086343614476) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12027736550504384708614) (lf 140753663525096) (lf 11274616856)) (node (node (lf 1400995) (lf 8707836061681529323540) (lf 1400995) (lf 1400995)) (lf 6107619411) (lf 3178761) (lf 105565330604086))) (node (node (node (lf 872488965) (lf 105014769352746) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 882803388063301680) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 53332555800657) (lf 105564055535632)) (node (node (lf 26939175854089) (lf 972852292208689160) (lf 26939175854089) (lf 26939175854089)) (lf 12886417576) (lf 7181262891) (lf 196624)) (node (node (lf 85837127537679366701088780) (lf 8707908114877520871436) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 15638143113) (lf 16980599019) (lf 14630469656)) (node (node (lf 8486322021408760414342) (lf 97859890708516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5570600981) (lf 3440927) (lf 1135039061318041678))) (node (node (node (lf 2617319431) (lf 1004423676336767044) (lf 2617319431) (lf 2617319431)) (node (lf 3959873587) (lf 972885277557686320) (lf 3959873587) (lf 3959873587)) (lf 1876163) (lf 13087506460)) (node (node (lf 12013756563) (lf 666609716033650700) (lf 12013756563) (lf 12013756563)) (lf 16912957596) (lf 139104396091621) (lf 11677319184)) (node (node (lf 14832345229) (lf 6567806583544469602324) (lf 14832345229) (lf 14832345229)) (lf 13624713357) (lf 1153060609606910172) (lf 131951865233436)) (node (node (lf 57728185999397) (lf 891813885987192868) (lf 57728185999397) (lf 57728185999397)) (lf 135804250415255) (lf 3506497) (lf 105012755988492))) (node (node (node (lf 9740061028098951421958) (lf 1044957723592818776) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3825508373) (lf 990910671452045360) (lf 3825508373) (lf 3825508373)) (lf 129757943210180) (lf 963875884313002048)) (node (node (lf 10470203524) (lf 8707610877302113878028) (lf 10470203524) (lf 10470203524)) (lf 17248559289) (lf 16040714415) (lf 1080981565829988368)) (node (node (lf 2214830097) (lf 8560090972305744085012) (lf 2214830097) (lf 2214830097)) (lf 100949364644900102929465358) (lf 9445859000902036996286) (lf 1135030262674751528)) (node (node (lf 1400875) (lf 1062964968028782628) (lf 1400875) (lf 1400875)) (lf 104576584825608357357961242) (lf 3359055) (lf 1004410478975811604)))) (node (node (node (node (lf 1597573) (lf 111063492804644) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 891806189405732906) (lf 1433647) (lf 1433647)) (lf 139103322218653) (lf 3244397)) (node (node (lf 10537246853) (lf 801715503818375176) (lf 10537246853) (lf 10537246853)) (node (lf 4362543159) (lf 1062957271447371844) (lf 4362543159) (lf 4362543159)) (lf 16175145191) (lf 16107462768)) (node (node (lf 6107389979) (lf 828739302619283468) (lf 6107389979) (lf 6107389979)) (lf 15503909063) (lf 16846315699) (lf 1080963973643681816)) (node (node (lf 88859811084653856798556166) (lf 882796790993436708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 981902380672499858) (lf 3375377) (lf 131953878499386))) (node (node (node (lf 1409392645) (lf 105015306240048) (lf 1409392645) (lf 1409392645)) (node (lf 7583703087) (lf 1062947375842476080) (lf 7583703087) (lf 7583703087)) (lf 106390194929471083827036192) (lf 1335312)) (node (node (lf 44533509398537) (lf 828737103596027912) (lf 44533509398537) (lf 44533509398537)) (lf 12550824091) (lf 15906726059) (lf 1080949679992307728)) (node (node (lf 10537361557) (lf 828743699055018004) (lf 10537361557) (lf 10537361557)) (lf 127557845958792) (lf 16846315707) (lf 138553498271768)) (node (node (lf 31338833174565) (lf 111055640854564) (lf 31338833174565) (lf 31338833174565)) (lf 6241853461) (lf 3359023) (lf 1135030266030194778))) (node (node (node (lf 10134560903) (lf 1044957722384859206) (lf 10134560903) (lf 10134560903)) (node (lf 133603213598867) (lf 108857020432432) (lf 133603213598867) (lf 133603213598867)) (lf 1892547) (lf 1008898686447255592)) (node (node (lf 1220629) (lf 8707529812508821061644) (lf 1220629) (lf 1220629)) (lf 516151) (lf 1135039063399416036) (lf 12482723856)) (node (node (lf 1319067) (lf 882786895388868628) (lf 1319067) (lf 1319067)) (lf 15906611397) (lf 2105591) (lf 100066832859176)) (node (node (lf 57727649128457) (lf 1044936275599491108) (lf 57727649128457) (lf 57727649128457)) (lf 9076798002144061571222) (lf 3195205) (lf 1004423672578670604))) (node (node (node (lf 92368171745412) (lf 1062977070374420584) (lf 92368171745412) (lf 92368171745412)) (node (lf 1387139474911428628) (lf 1062970465587003440) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 6912794663) (lf 12886237248)) (node (node (lf 5838921751) (lf 765688907835981836) (lf 5838921751) (lf 5838921751)) (lf 614467) (lf 62129722695729) (lf 138553095569424)) (node (node (lf 4362346521) (lf 8707691946493453205524) (lf 4362346521) (lf 4362346521)) (lf 1071978770998051014) (lf 8657838145) (lf 7896071250339426730030)) (node (node (lf 837765199679471754) (lf 1062970465587003428) (lf 837765199679471754) (lf 837765199679471754)) (lf 121510733373595) (lf 3244369) (lf 1004418175557320724)))) (node (node (node (node (lf 1597575) (lf 122610042732580) (lf 1597575) (lf 1597575)) (node (lf 96218744414351) (lf 990885382684278826) (lf 96218744414351) (lf 96218744414351)) (lf 778331) (lf 3539313)) (node (node (lf 5301739535) (lf 1044909887320260616) (lf 5301739535) (lf 5301739535)) (node (lf 4362543145) (lf 8707908145663846449220) (lf 4362543145) (lf 4362543145)) (lf 132506789388457) (lf 2064547)) (node (node (lf 14698127515) (lf 8560117989505461846028) (lf 14698127515) (lf 14698127515)) (lf 15637995717) (lf 16577880279) (lf 1080969471201902616)) (node (node (lf 127005338443943) (lf 1062940778772611108) (lf 127005338443943) (lf 127005338443943)) (lf 6241853523) (lf 3490065) (lf 8855446067257749012544))) (node (node (node (lf 4630814725) (lf 129755190755376) (lf 4630814725) (lf 4630814725)) (node (lf 4362477609) (lf 101160438923312) (lf 4362477609) (lf 4362477609)) (lf 9445746397716005191840) (lf 123156241842200)) (node (node (lf 82209907429036952849072136) (lf 972852292208951304) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 9224227823600260169882) (lf 16846250155) (lf 927833887449874448)) (node (node (lf 88521223348365) (lf 945837291111481364) (lf 88521223348365) (lf 88521223348365)) (lf 12175328513094792527882) (lf 9298289549712696230074) (lf 92369446043676)) (node (node (lf 26940786663433) (lf 120952453464100) (lf 26940786663433) (lf 26940786663433)) (lf 761925) (lf 3522871) (lf 16913399920))) (node (node (node (lf 13355835527) (lf 1044957722653294666) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376418857106) (lf 990902974870536240) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1925283) (lf 138551552704552)) (node (node (lf 1677893637) (lf 882782497342259212) (lf 1677893637) (lf 1677893637)) (lf 1564855) (lf 16175194347) (lf 12885426192)) (node (node (lf 1269911) (lf 945837291111579668) (lf 1269911) (lf 1269911)) (lf 129757137682628) (lf 2056439) (lf 105564391079976)) (node (node (lf 128105521160359) (lf 990899676335603748) (lf 128105521160359) (lf 128105521160359)) (lf 6510288983) (lf 3162439) (lf 860278798225293332))) (node (node (node (lf 9597722763) (lf 7969624018563054534664) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957911) (lf 7748515317645549535288) (lf 101717107957911) (lf 101717107957911)) (lf 15638257831) (lf 1080977171206242382)) (node (node (lf 14429642887) (lf 828739301008605196) (lf 14429642887) (lf 14429642887)) (lf 1728707) (lf 111225898279995991730552880) (lf 16107044880)) (node (node (lf 6510092321) (lf 8117450179329202356244) (lf 6510092321) (lf 6510092321)) (lf 8781650092016033906830) (lf 17248952545) (lf 8855364992568851546158)) (node (node (lf 8633913991695749628042) (lf 828753594659766310) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 9224371956933029609626) (lf 3408225) (lf 1044957719029415956))))) (node (node (node (node (node (lf 548869) (lf 12818186276) (lf 548869) (lf 548869)) (node (lf 7315218469) (lf 8560118003799113007142) (lf 7315218469) (lf 7315218469)) (lf 6510321693) (lf 3539297)) (node (node (lf 11476885643) (lf 7231790284410349322248) (lf 11476885643) (lf 11476885643)) (node (lf 135801968320663) (lf 8707773031077955321912) (lf 135801968320663) (lf 135801968320663)) (lf 15503777959) (lf 14362632278)) (node (node (lf 48932092846101) (lf 945832893065068556) (lf 48932092846101) (lf 48932092846101)) (lf 1630279) (lf 132507124990184) (lf 1080949679992307736)) (node (node (lf 319523) (lf 7969939277134040809492) (lf 319523) (lf 319523)) (lf 1513271053890756686) (lf 3195139) (lf 16912859182))) (node (node (node (lf 1597587) (lf 129755190755364) (lf 1597587) (lf 1597587)) (node (lf 1071961176664260774) (lf 8707836073776157229098) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1827031) (lf 3416479)) (node (node (lf 13892968591) (lf 801715503818473480) (lf 13892968591) (lf 13892968591)) (node (lf 12886417590) (lf 8707908156658962727000) (lf 12886417590) (lf 12886417590)) (lf 7315742763) (lf 105557411430416)) (node (node (lf 1286173) (lf 1062926485121794060) (lf 1286173) (lf 1286173)) (lf 15638143173) (lf 1112522164304265398) (lf 1008923970718318616)) (node (node (lf 6715398561535624495238) (lf 972870983906312228) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 761939) (lf 3391773) (lf 123159127523406))) (node (node (node (lf 13221601413) (lf 1004423675128807474) (lf 13221601413) (lf 13221601413)) (node (lf 7583703057) (lf 891820483057057840) (lf 7583703057) (lf 7583703057)) (lf 1892581) (lf 927831143905607708)) (node (node (lf 14161191059) (lf 666609713886167052) (lf 14161191059) (lf 14161191059)) (lf 12886425756) (lf 139104396091627) (lf 864786790262095888)) (node (node (lf 10537312397) (lf 747678905225494548) (lf 10537312397) (lf 10537312397)) (lf 8634058124478159274122) (lf 17249050861) (lf 1135026963334512668)) (node (node (lf 26940786647049) (lf 972875381952888868) (lf 26940786647049) (lf 26940786647049)) (lf 135804250415315) (lf 3408193) (lf 1044957718224109576))) (node (node (node (lf 22541666230281) (lf 1004423677276291154) (lf 22541666230281) (lf 22541666230281)) (node (lf 3422855189) (lf 129749620490288) (lf 3422855189) (lf 3422855189)) (lf 15906709733) (lf 927843788759089210)) (node (node (lf 10470203538) (lf 1062926485121433612) (lf 10470203538) (lf 10470203538)) (lf 11806492703664705503264) (lf 16040943791) (lf 1080977167783411728)) (node (node (lf 1564815) (lf 7305712375291212873748) (lf 1564815) (lf 1564815)) (lf 1695823) (lf 2023615) (lf 117659019165736)) (node (node (lf 127554691580040) (lf 129749620490276) (lf 127554691580040) (lf 127554691580040)) (lf 15034163414) (lf 3162443) (lf 860285395295158292)))) (node (node (node (node (lf 1138821) (lf 105015708942372) (lf 1138821) (lf 1138821)) (node (lf 7315267597) (lf 801734195516145706) (lf 7315267597) (lf 7315267597)) (lf 139103053766813) (lf 3211625)) (node (node (lf 1155085) (lf 747672307484622856) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651826838) (lf 8707836081472738623544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1621357445551800360) (lf 15033720928)) (node (node (lf 84628054252200188107210760) (lf 1062926485121531916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 14430101703) (lf 16577880275) (lf 864786790262095896)) (node (node (lf 1466531) (lf 8707908119275567382548) (lf 1466531) (lf 1466531)) (lf 133605361377491) (lf 3211529) (lf 113261912113206))) (node (node (node (lf 1409359877) (lf 122606955397162) (lf 1409359877) (lf 1409359877)) (node (lf 3288719401) (lf 97861903990832) (lf 3288719401) (lf 3288719401)) (lf 106389051217826615441096736) (lf 113260637044752)) (node (node (lf 26939175837705) (lf 990866690986606600) (lf 26939175837705) (lf 26939175837705)) (lf 11585104751532957909018) (lf 16040960235) (lf 16911630352)) (node (node (lf 10478164982626875818004) (lf 747678904554389524) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 127557845958852) (lf 16980599003) (lf 138553095569432)) (node (node (lf 8486322024707295297670) (lf 101158828245028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 679957) (lf 3162407) (lf 123159664394326))) (node (node (node (lf 4764803079) (lf 1044957722250641476) (lf 4764803079) (lf 4764803079)) (node (lf 102816619585683) (lf 990899676335603760) (lf 102816619585683) (lf 102816619585683)) (lf 1876131) (lf 138551552606236)) (node (node (lf 14161240211) (lf 7748299120674179547148) (lf 14161240211) (lf 14161240211)) (lf 16913006748) (lf 16175177957) (lf 138550142418960)) (node (node (lf 8117288054694580748428) (lf 8707628896098669903892) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 15906611403) (lf 1056891) (lf 7084333443002902364200)) (node (node (lf 57727112224777) (lf 909828284765110308) (lf 57727112224777) (lf 57727112224777)) (lf 135804116164807) (lf 3522881) (lf 105012756086796))) (node (node (node (lf 9740061028098951421956) (lf 1062972122102333528) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 466981) (lf 1044953867785797680) (lf 466981) (lf 466981)) (lf 1892455) (lf 981890282822516800)) (node (node (lf 1237015) (lf 765688905688498188) (lf 1237015) (lf 1237015)) (lf 1153027620231119008) (lf 8855513644349823500462) (lf 14362001424)) (node (node (lf 4362346525) (lf 7231952420594004721684) (lf 4362346525) (lf 4362346525)) (lf 131405532717255) (lf 2105473) (lf 131952670539816)) (node (node (lf 3959808043) (lf 990910671452045348) (lf 3959808043) (lf 3959808043)) (lf 104576584825608357357895706) (lf 3490127) (lf 1004411578487455764)))) (node (node (node (node (lf 1138823) (lf 12818448420) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 909820588183650346) (lf 26941189349415) (lf 26941189349415)) (lf 16980353181) (lf 3457393)) (node (node (lf 85771370446980) (lf 828737101985251336) (lf 85771370446980) (lf 85771370446980)) (node (lf 3825655849) (lf 7969939303522319876164) (lf 3825655849) (lf 3825655849)) (lf 132506789404841) (lf 16107724912)) (node (node (lf 10537361555) (lf 7748461250260765179916) (lf 10537361555) (lf 10537361555)) (lf 14430036103) (lf 16309182643) (lf 12214255640)) (node (node (lf 88859811120682653817520134) (lf 91264834125860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1089988771729391762) (lf 3408145) (lf 8855365002464456196160))) (node (node (node (lf 4630618117) (lf 105015708942384) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622097) (lf 882806686598234160) (lf 35737416622097) (lf 35737416622097)) (lf 123709890961569) (lf 1597456)) (node (node (lf 82208726765350394861289480) (lf 8560117987306438590472) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 16845856947) (lf 16040943819) (lf 10469212176)) (node (node (lf 121506572230805) (lf 882786895388770324) (lf 121506572230805) (lf 121506572230805)) (lf 127557845942408) (lf 16846250203) (lf 16107044888)) (node (node (lf 22542605918217) (lf 5369102372) (lf 22542605918217) (lf 22542605918217)) (lf 729157) (lf 3408175) (lf 131956025983066))) (node (node (node (lf 11208302727) (lf 1004418179181199434) (lf 11208302727) (lf 11208302727)) (node (lf 837769598262853778) (lf 972886377069330480) (lf 837769598262853778) (lf 837769598262853778)) (lf 1892515) (lf 1008913530189774888)) (node (node (lf 1677893651) (lf 765688905285795852) (lf 1677893651) (lf 1677893651)) (lf 516143) (lf 1957999) (lf 963875879145439248)) (node (node (lf 1319063) (lf 891794094777827348) (lf 1319063) (lf 1319063)) (lf 14832672909) (lf 2105583) (lf 8855274917277769089064)) (node (node (lf 57728185999369) (lf 1062950674377408548) (lf 57728185999369) (lf 57728185999369)) (lf 9076798002144061472918) (lf 3227973) (lf 1044957718492545036))) (node (node (node (lf 2885787659) (lf 630578717843881992) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 1062977062656868400) (lf 1499191) (lf 1499191)) (lf 16040927463) (lf 13087801408)) (node (node (lf 12282159251) (lf 7969759128750899150860) (lf 12282159251) (lf 12282159251)) (lf 1614019) (lf 62129722499121) (lf 1080987063388209168)) (node (node (lf 6509830169) (lf 7305793440084505690132) (lf 6509830169) (lf 6509830169)) (lf 999912930287337614) (lf 17249050865) (lf 8855301942174068244526)) (node (node (lf 1053944579064422562) (lf 1062977062656868388) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9224371956933029675210) (lf 3293521) (lf 972882532805312532)))) (node (node (node (node (lf 1204363) (lf 120959097602084) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 1044928579018031146) (lf 131403384971431) (lf 131403384971431)) (lf 778327) (lf 3252619)) (node (node (lf 11745222795) (lf 747672308155727880) (lf 11745222795) (lf 11745222795)) (node (lf 4362543129) (lf 990907372917112912) (lf 4362543129) (lf 4362543129)) (lf 15638241449) (lf 2064579)) (node (node (lf 12550627475) (lf 8707691942095406694412) (lf 12550627475) (lf 12550627475)) (lf 13356277897) (lf 16577880247) (lf 12885426200)) (node (node (lf 100616656707719) (lf 93461709930532) (lf 100616656707719) (lf 100616656707719)) (lf 5973368901) (lf 3408153) (lf 123158187999296))) (node (node (node (lf 9463472261) (lf 129757338239024) (lf 9463472261) (lf 9463472261)) (node (lf 3288670225) (lf 945857082320945200) (lf 3288670225) (lf 3288670225)) (lf 1153045214564941984) (lf 131952334995480)) (node (node (lf 1204243) (lf 990866690986868744) (lf 1204243) (lf 1204243)) (lf 12953542813) (lf 15772246187) (lf 1008898681950502928)) (node (node (lf 10805813397) (lf 972858889278357524) (lf 10805813397) (lf 10805813397)) (lf 14698537163) (lf 139105067180253) (lf 1134999475543408668)) (node (node (lf 57727649128487) (lf 127550328537124) (lf 57727649128487) (lf 57727649128487)) (lf 761877) (lf 3359035) (lf 1004384089891045384))) (node (node (node (lf 11208417415) (lf 122609640030288) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 115454224498736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1990851) (lf 11678277678)) (node (node (lf 204821) (lf 76971182948364) (lf 204821) (lf 204821)) (lf 1564847) (lf 16175194343) (lf 138551350525968)) (node (node (lf 1269903) (lf 972858889278455828) (lf 1269903) (lf 1269903)) (lf 120959836651660) (lf 2056431) (lf 1135012670488444968)) (node (node (lf 128104447402121) (lf 1044942872669356068) (lf 128104447402121) (lf 128104447402121)) (lf 5973401625) (lf 3211591) (lf 1004393986301149204))) (node (node (node (lf 10403029131) (lf 8117197971152999383048) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669491) (lf 8117450199120411656248) (lf 135802102669491) (lf 135802102669491)) (lf 16040911047) (lf 13825761358)) (node (node (lf 14429905047) (lf 882782497342357516) (lf 14429905047) (lf 14429905047)) (lf 1613893) (lf 132507192107241) (lf 138554572144656)) (node (node (lf 12953329821) (lf 945837291111841812) (lf 12953329821) (lf 12953329821)) (lf 62128917192783) (lf 17248952513) (lf 8855401021365870575662)) (node (node (lf 3288686629) (lf 882796790993518630) (lf 3288686629) (lf 3288686629)) (lf 9224371956382669815962) (lf 3440993) (lf 1062972117538930708))))))
set_option maxRecDepth 524288 in
private def p17915 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6045834b59824a14ec1fe4b578aca0f5a5aac16f16a715cc1734b518b3a17325a5c57505cd04c65868aff02612d162688ad4965f15d41738af90865187629783fc8c37173c30e46038b4e167a2d1c5a30b9917b6301861a8b2b17b42ca4b1d89c608a2589c4ed04512c460e189be85df0b641774b07882610fa579c17f15f50156029805502d12b8e23384a295c313841bd4add802e01d2569c467167518ae18783d68c531384285462787562552312c4e3044d188e068861f8a2e097230cc00d003203aa111c2df0445185e0228ae084a70b74129460f808a2b8a305c2df163918260c58b2e8c0b08f45a2452d8a5a2bca2fdc423162117be0c58b128ba30bc4583441d8afe14221f7c41d07dd056e0ad8ad285d30bcc30742d7807e2b72168c2d105d1086e16b821a8867106c219430985e60c22186c2f3061909e616a8278832f061c0cb4195830e065210cc2d704310cf617a833c85cb0b4417242e385a20b8a185c2f306150db6210836c8b9f17442e745bd8ba216f22e1c6050bdd1676302859c8b4718142d145938b86164a2fbc5fb0bed17e630c86168b83189c2e045bb8c4e16ea2d9c6270b65162e314858a8beb18a42fc45ed8c5217b22dfc6290b7d17ce30f85f48bd7187c2f545ad8c4a17ca2d5c6230b5515463158550888b182c22245ab8c1211120a9c5ad02a5162e2d581528017162c00545878b0e002a158c2d305610fb620e83ec86d710841b5433b85ea0cea218c41b086110be20d842e968f05f45a340ed884a03b2220c42308810bbe0c182ee9657062c5954b3385fa2cca581c48716052c360bd8b0c8737145c1cd42af85a60aba577c2f315dd2b4616f8ad0844f0b7c113422d85be08b21bec42906f907d60c681f483f306340fc41f7831a07da1fbc42507ed0d1e17d834686ef10a41bb437588520dd21bdc42906f50a2e16e828a851f0b74147429185ba0a421c9c2fd07250af616d82bc835b062c0d641a9831606a20d7c18b035d07ee0c681fa84af063c12b425b831e096a1cac2fd0729069e0c581a687b3109c1ec43d7884e0f5a1eac42707a90a2616e8288851b0b74146425f831e097a12cc18f04b109760c7825c83fb06340fe431985f20c621ccc2fd07310f4621383d087a7109c1e9443d884610f21ffc42507fd0fee21283fa87f310941fc43fd884a0ff221dc423087510e62118438887f108c21f4b2985f22d2a58fc2fd1651118e0c68b1e803b118c00e4ad7884e2b5a578c18f15e12b6616e8ad88a1b062c2864b4f89c6142a310c10d0bfe168631085a08b6318842d84b4d89c61412111c56d044605a25a5c063090e0c625a4c0a3013e00a25a3c41b0aea10c25a2c23f04821b6a5a1cb4307420eec1db897896872d0c1d783ab12f52d0e4c383c1152d0e5e17e839696830ebc54c4435883610d259fc4df09ba119259ec41b02e2101c2184b3b88fa128a59cc057166f010403a44558aaa15742a643978a2e03441cb40678cb6190c0338636803b115400e81ac966b015c03a4b33818e0e62598c015003a01d2597cb27165527a600c807493b327641d2839d13b527664f483b113b12cb6213842307cd2cae02b81ac965310942138392964f1214240856c964b0bf4063839695e715dc5794b2385fa0e5a035c06b0c2616462fd85909643062c23e81a8963f12fc04581fa84570b7c1154b1d844e2c6e27584e708c911062be844085df16041774b19963222a405888fc963302cc05a88788bb317ec2ec4b17858a0ab2460c3bf075e230229ec449089614f255ac48715692c56070812e9627119c23e852a9623160421f4b0f89b60b5c11d809b04352c3620d8571070a10ca180c2f106012c2e17c8429084e0c62584c5810846060c220439b81a20e6a2c7c58f0ba92c1e0198300960b0be402e80a706312c0e13d8ab484a700a455c825305192c0621380fd0052045c0b445b58c5216d257fc5fd0b4f189c2d3452b8a5a14ac2324afd896e13ba0d5c18b03552ad60c58ab495f70b6417743ef82260fba1bcc429014e0de257cc5cd0c0718143014af7808a2b2401442af8a5204541574af585b614e4579c4dd0ad92bc628b80d104b52bbe23a80510619163e312858e95db138c2844aeb818a2ba60228ae7828e038a572c5770a992b8e0a3809695c3025c099813d02d12b7e15c81688c2b187c30a4add8286025a56dc26913a52b6629280ff0519179e2f386230ba52b5e29280ff07a92b56270850895a705640ab822b0aca0a3a568c4e3045503b629783fa81cf03b400880e6959f020404b4acd88461102286c47d03ba0a0402f81ac8a0f141c2ab850c959704243564ac9818603040b4437989da0de2114c2df04512b1e21483788bc717ec2f145dd8c46179a2c2c5850bb92b16002800108e60652561c5dd0c461832560c5df0bd12afe00380010c1f11c418545898b12183a2efc5890bbd089616f82248b5f188c2d74abd818e03aa55dc6010b3718642cd40fd81f203f40144ab981f603dc0144ab78a12119c2854ab580c606b2173c2d105cd1e363c68295053a1d523c6c78d052e1d72559cab30f1a0a6438f4ab3852a0a7c38b4a2191f223bc1088a2091f3083410581ff11f12ac646c89c10412267a557c9f31376083c470472b87c60f743954a9189f213dc5484aad84f60a9a555c05b00be05a2554c04501d5) (ReplayFast.packedGroup 6 0x1f340b3820f100d000e00185db000209843ee8ba11046204c5df88110fd62d94401400382ce176c00182610fba2e8416e82df034e015c0d881af1046204c237800710220d3440b8815094a0da441c833d0bd61842003c7dd034e201c0b38261104613d416e82df00ae06bc23784531742204c0d885db000e0004002803b0fb2123c30685890b0a0c341e18b2510320e94222881f094a0d4440a41678bb609843ee8ba11046204c413847102ce2eec1a98bbf102a205c0d383690362201c55f84f90b0a183424741678bb6209c3ee8ba110260984411856b02ce156c3e68037108220422edc5db15821df45ddc81106b2209a3bec8070ad6156c13084c30a0a2b042ed87dd1742059c16f82d91046204c40884f5069a0dec40b881506d21df411887968eef08cc12187769073123c27a84f310712ee6238848e95832b043e68827177208244014bb996ca1f72560c5db04c21f745d0856b02ce156c411881310221f34420c34b06f6205c40a8369100e1b9e28584f901661b9a3f5c34d06b2205c40a8827094a0da403d82e90f832b0419e45db84c21f742ed8823060217542c48bba8e1f08ec124870e8bb709843ee8ba11046204c40387c1009e07542e885db0b2601a405a881684c31f7416e82df164207745dc8261101e2ef43ec426197721f7416e82df164207745da82610fd6099c420426184da09825dcc2dd0fba0b7c23e8bb8977f00f401987c084c309845da87e6977b098c5da880a96cb0b6c16e82df03ee2d940fa4bbb9742204c23881a70362201c24784f9102d20d65da82dd05b220d44058265054e203a5dcc1af176f003400c80e8906b2ed4134883503fe20044184bb585b60b7416f825904ae114c00c81ae83fb02040fe44c18ac60b6c2b582dd05be2ed422884c1035e005c0fa4bb585b60b7c106820703ee20b25d8c2db05be2eae25f808b03f91bbe256833c87c31bbc35683e10df12e8616e82df170b121c03181ae96cb114400b81ae84bf0b6c16e80d10a2e097a5a8c2db05be2d42400c2db05be2dfa3eec7dd100120ae0a382c68fbb1f74134882a95530b7416c82a6829305245544b51810207d25a5c471009e0c3257bc0c701d11f7616d82dd173e09cc3ee41a785ba0b7c02b81a6955f136c5d04a778ae605e41248b5094e306340c5822693eb0e441ec45118a2a14424b8c97104e62742496c55507ad247e0ac8ac6810b021403e836091cb049429d83fa8f6f15e45b245fb830617ea13cc17b07022e1207ac51b01ea09e23d9c1cb137d1e9e3d387b313aa071c52147b383aa073c4d747a7915222dc0e488968f2702040c68af68f031e04108820f137d1e06486820d11c916fe2df88fd041a236a2dfc211041e26ba2dec91f0416275a2dbc9f714ee082c4964529955e14a4108820d121114a6538820b12550ac607f83d88197033c0658168855f083c4fa421b8afe2bb20a9c2db023605a208ac5530a6a14e455b846481331e9c08a8385082a2d7437480990586162c3798153058a1b720a9c6d50ae209140be82e70562171436685bf09da0de415784630da606641164115858610543d386f90b7a10545ae86e90b161ecc3c981150f4e054c37c40998f4e10545ae86e90b16029c3c0823509b602641618bb0813302643798bab03de14a408a85b704351e9e5ae84150dd21bf42c587b7169610543dc817b0f0608cc161879505620b143d046e98dd21ee437e83810f551ba6374838507061e9a374c6f906fe1ba25d9c4ed014e0dea5d8c3850f261ecc08a8152975f08144034b5b823202845ad4bad863e0c740f34bab85861b525d4c09306860d7a5afc31f063a07aa5a5c2c3172d170609f8ac8856307bc294811516960ac42e085c6961f020455d47818f020e143664abb896a07e22d4c17d1695162e2058b5e85a70a54369416d8226101458a41538f261e042948b0e81772aec05d40ad807e025a055c11105a605b4056812b015602bc0a985a1021502b62d485a50b42162c056810a973b13b45ce4ba7844a2e960b18290974712f40fd412f81b205ac0974ba1847613ea157c24d055d2e7e0628256973703fc1eb45bd870a2e6a2a8c5bd0aa1068e115819b03460aa25cec0a704552e6e1c18b970f4d2c3e0f78b0f0b6f16dc1584b99832226ba5cbc37908c62c4a1a2c34502460ff2301c60302552e561518afb0aaa155c5c845b78b8216da5c9c045012d0fb608983ec971f066411382250aca2e3a5c8c19904562e3e0b1828e9627029c5894b8d8b1217525c0c18117012e2e02a807497130cfc1af431386260dda597c17d165d2e1e231835c970b027405d4117822e04640144b838a3a15b2288c5110ad92e062be843e96ff12d40fb48f5841623d25bec57d160d2dee2bf850a96f30664147816315a12d162bb8b44882b15e420a4b77882606042fd4b5f8a5e04745af44e7844a08ac27381fa96bb13445b642e5882215e45ae410f85ca168c0874b7595720a3a5b9c53b07fd2dc627181518942142a098c171070a091c0488b0d026218040a8859b01752dbe46f88f503fe24125a8c2e716a202ea12ac535023e095415e4b6d8942141a314c4a10c512dae47b8211144d2da602b81aa96cf11f40d544158302105421f4b65882210fa5b1c11d07f92d86045835e96bf0cfc1fe413182e204c25aec183087d2d6e1a1808c960f)) (q (ReplayFast.packedGroup 6 0x17fe2b884350bfe1684417458d8b1a01a2424c4f5152920264248808871b03641c648298abe155c414484d954213d4551484989f213dc4c74809930a13d44c141d783ae2022423c9f1037e2662420c50d02d1140e0068502907f09944e2483984d6271241ac139012d0a0614081ac9047208c27b88349047208c4fb483589ea2792418c02f1131139e15c808709cd20be06f810c90570b0412e482988221532413c01f012d163e019858e904b090c11f875a8b1f01a42c785d0904713e44f3481f843e13ba2ecc473091e183430985af0bb22b1418047e18fc20c0240cc473091d20160df899688bf091c35d41158abe04520d1c0a30345094e22f82528fd714744024781806e0c022dbc7810b6d18260d3860888ef11dc3f540bb82f602ea40bc57f15f5067e07d819e902b14744fa4813831e0634408c2c9101b0b3c08d82bc90131e9c0e281d311392016230845f01fa00a418b83d690070d0c05083768fff14945cd47fd88ee11e42b647fb810201f411447f5830210ea3f9c5650abe146459f47f182ba055c0a747ef896e0d1a3f5c4af08ce11923f4c40d07311ece02e8168833f067c14741d780ca1e9c0e8c1d103ae1eca1b5c09d07020daa3efc7df0fcb1f9405880b512111f9643e80b311591f7e53088bd015e248a3edc0e9029d1f5e139826912d11f4e134827312cd1f46134827312d91f36288825c8f9705d408647af83160be4243852a871b0e3420289888e571cac399872b07be1eba3e3c4e508c902ee11d809b070a02ec58647c5848a2d523e1c1830b0210f23dfc08103f51cd62ab855f0a991cbe139826b10191c0e02080e88dcf1f4c108886e8dcb09a4423461f8bae185426245e5896a0acc0fb4593810207e21cdc7d1165a0e6a222c5930bc90e6e1ce87d2801702fc00587cb07361f6c30f87ff06b21fb401e83010baa16243f987e50392111230fc7db041a1f921eec2c5012d02fe05f861f07ba201410088088dc7007c07546e1868e177e00f800f01d10f7610580bf0c3e081441740dd89a20b3a05fc3dd041602fc06e83dd0922084441f4587818a038a1eec3dd0b0e20a22edc32906c1161e05f80dd0923108c21287ea87d70da406b43dd841e20221d4c04113d203a217ac4b503f50b460be857505a22be45a340dd8fe203743f983690fe6002c2b4855908521b9c3f240dd8fe202fc00587ef01ba1fb417a83550ffd0bd6214842716521f7c18f87bf0386061c17a839b094a16ac30685db0fe503763f7800b006e0c042ea85890852109c59487df073612440df87e4817f03743fd87f1017e0ef43f642ff85fe1fa21cdc427085211cc23887df16521fba17fc2690fb502fe00580bf03130ecc3fc40bf817e1fd41f587f3084a10a418d83290fde1c0c3df40bf85ee01e417a8427084a0e6c3f48b1f072a062422980bf00320ca458587bf0fde1fcc0168369009e161c2ef87cc81bb108c212842901ba0f7440782ff07520c6c19486e110be21443e1836901621b9420186e28dc30e9c06e43a9901e0ecc1d3886485ff108c21382ff07ce216217fc80f07b60ea206ec80f10ce216c17f884d10c20e8443583290636037217fc08f05fe0d7a357c4b509a90f76047835e8753215c42c839d10b503763e280dd10a50bce062825c81bb02c41b486e081af014423a830a80170f7442782f70752109c212872f0ffa03741d783bb077e035c434886d10e20e6c357884906ae0c6c194887503120d243eb886310aa1f1c42e82f3009e01e41b4800b0e6317ac3e4472f901e21a41d383a110e221b41ab831b06521f5c43188550f8e02c4370836906922172370c427084a10a4370838d0dc51c960a580e687bb0f041d583dd0ff91c0e05883690dc51abe1e08355109d187e21284290bdb022c25f83468a07005c04b43dd901e21a21d4c6af075215a42ac84290e4a1ff430f841710c6140c1e0884f069221741ee80e10e050f76211836910aa0f7439883830d510f762f683dd063621b2392c5ed084a203c4348725071a1cba392c3a9082e039a357c3a90a96187e431842308521c9439a83810d5d0ea64388423084a0ea439784030e690ea6412861f0ffa21c4133884910060ea44344803884e1094401461f8c3e039a393c2b3058d187e412861f04d2212230fc2c3018a187c3934729809203a2393c871074e21a2390c0c501d117b640888630846109c21487210e4e0dfc39444fd8bda13f2408c5690ab2142a407c427084a202e063839490070bf41cd47eb8a96052c20c47e7831607923f0cb8d091d065602881948fbb1f74134826b11011f76442827311291f6625a82b303f51f2603c87c88f9b11c4027830a8f93129419e416788e2059a3bec27b03590ac613d825a84bf149415841fd84be07f413482730fcd130601e830084bf07f412f8aa9101d0c360a380e684bf1f3412f87d904c70b6c16c882a84c30cb40f2425f84c6202a0fec1fd04be0b6c16e8b9f103220441d687d883fb09840fe82730f9107f613982db05ba09643f1845903fa07fc3f0426185b60b745cf41fd85b60b7c0fe40038fba2d94130877d0982000c0ff830c898313045d8826100061f74103877d976a20c2260c4c3000613043ee4167809e059a308c4710bb713cc247444589f2123a186c7dd106a20f2130c2690005059e1b4830a800f0d6419940038006) (ReplayFast.packedGroup 6 0xf9a402c9eb075e25020eac1d5100a218244fc1cb113d263e1ab854c917712040d548879176221c1d5888891770f041d788ba9307081c4a5496d8782257a493ca4d07762552458c96d1162249c449496d92da2c444c8496d839e06dc502496991620734449494f875e0f045254927839e06e444f45e78bce0cf248ac20716d5235610f86cc916b24fc08189d2912b0dbc57e47758a2e1dd2447c039110d21ae435820d124e082c435484d936e08444824839937609bc52048299426081c4d845698ad615a406583948f8726241d5897c8f7324244dd820514351e8e2b984fa8c4f189c4ae479b818e14623bdc47f12d91c3e3bd82490e1d1e1620883648eff245405788b4832f188c12f405180a2065a3bdc70f046e1e1211cc2390dbd1dd606883988e231b7414f86ac8e1f1e8c11d877a85a70b4c36e42398d9e08e437f46d783022b32364c70f0dae1b22387c70f047608dc3cd470f8eea09243bf46d78dae08e437646a58e221c3c35382390d491c4638e86ab046e1c423d0cafb02ae0a3a12ec56b0ad21594148816904ba15ac2b480c912d11e5614681db05211e4623f83188f0f213427c84f7154d1d3655681e68c4318840f34705833e094a37ec9c7133518862b5855f0ad2155c310407d80fe01f40b446f98ad615a410f822113051b562b5856902d6228c56f46d3819a0ad412b46cd897207e2310cb27035d180e25081ea8b7b2df416645bb82be0fea2cfc0e10e09074e07f89c5052102ae0e980ab04661c02055c0ab03a61e1a210c4d1105108c611886cd04861de2118c23304621b720e9c0ab03a61e0c5ae822e85ab055c14642759262080c4a241d381560b520b5c4b903ed02ae271816b01561e820b5c1d3015702ac27187370156043612386ac8157138c086898f09c602ac08687b905de13b43d584210e9a0a4c37e8a9502b61e443de80f101b2265a086c10d058a091c380410d848e02ac27186f910721adc177815b05261b4c38082c10daa044412685bd01b203c40b5810d0c06167c10585bb04e917fe106820b11a916f61ed84110f85106e2df85bc848308340ff894e8157138c2ab85ff04821e8442c8afb02b605fc3a686fd0e6e1e4407887a10836227405542418bfe138c2ab8241048e074c4478afb02b605fc35b86ad0da603c42b888950c4117fe20d84e305262aa42ff87a10dfa1e4439b80f1131e1d34055c0d901561e5416087bc8bff2aa4149842b09c613b412386e90d5a1b4c1f180f102ee17fa554caa909c6056c44c4abf8d5608fc3854aa989c62a52551c3e7066109161228633048619ca122c245048e18b2550c18d0316063c5d34a95907221624d0c9a10482091c3624a9186b20cda544c18b03c5289620b84d10e692836146828b01f606aa4fac55f0aca09444fa82909417044458a49f582ba0af24f8c4af09a9279e0c5818f0515164e25c85928f8f13a43e349e581fe097c28b82909393094414849c785fa0be41e849c5831e0bf428b846482b70a8c5ca819902b51f5e3eb87dc938709ac4e3462187c605dc06d86211679217618c80610521211e42e8846933703f41eb485d8392217247cc13501cd21760d98a0c909f2174427475388160ff2117c753047e08bc36647538ea608cc361487187ae21c41e848a3810607e242ec20d1145215642a885c914728940ff89e690ab07fc1068a26900b07240d988a28e9f1d3c4f281b314151d3e0e4880483ab07540de81c713351b1e47c88548b2b047420683fc881f103c5b140b98b2a02e235dc01f003202a235cc74f0d7208f411786c68d731d3c35c82310d751d3e11f824304661d3a4d5c0ff052126863b8823f0dfd265e16080ab0f29232646282691191263e16287bc930b0b543c148398482223a3ebc1d50a351f4622284f90a37146c3e844458fae20e449d4069809e2d2c222806891b7261446d81ff11e1261610582011341154602c83768a3709ac13989c885ab08d412386cc81eb0b5428d855101e9250e1f287fe90e303e41cc47db803e04643ed47cb87fa0fdc0908b228c0703c406c86028b47168c3e547d18fa2250a3e9c7d310e1180e0b586030219260e273816892db0c3c2774969819a05a20cac60d0b5e06524b3c0ff051d25262ea8589092524e60f38199054e07aa0cac4750329248e134894891cf033412e48d78ea20ff245ec20d041616dc27c8926916f2ca45828224913b2254123888491331e840e9c245048e1b720ddc1d30376266a3c1c78304661bf244ac6d305321ab2447c6c3048e1dba442c79105321cda43ec27112751af636086bd10eb0dfc35f47778eee091412382350d8d13d65488a8b09ea2a2242dc85b116e06fc450485b83aa06f4503485590aa216a087c175021d21c649c826b138521a643489e090df1e1411986fe906b01fc41a486d8f7e0afc56747a18dfa090c3d048258c460a42365c70b07c61da2302c6cb048e08d412086b888bf2094302824508bd21ae4f3820f11bd21a610189a290cf049415e486380c606aa430c88f037e2272140c05f050121764f98203134d216e4d5820111cd216637e823f0edd2156107820311ad214e0cc82a6909f279c10189a4905f1ee41f1873689cf057c27382248ea3049408e82cc8d971d44360822f0d951d46119823f0ea1097615a825c8eef1ddc36d82310d95209641286050d81))) (q (q (ReplayFast.packedGroup 6 0x13de08684f7064a141c19180591092080c008801f0f06208c3c38247117a0b5c3bb80ad05b22c241f082f9061e02a45804783864a141c3c1488582ea05dc0b986f716121b6a434c71901a22b5a424c1db10c50436192810d0a0e226227bc18b004a080a27ac4f709f22122086c325064613d4086882289ef2a4c27b8a9c821b043418688bc89eb13d41918b09064a141c434878302b62e5c44286e911bb27441068a8a90d30b0419285070f791c563fd80ac89eb0c942838995007e13d455f876f0542106a27ac041064a208c27a826d10110a5638a8299052a1c72086c787101213d4083810c8f17149415447158e2a0a7c3c54855876625f2002c203037e0c7c1918855000a21a43c0400590aa2524180803b11ba00144f98945073e031c4f64005800a0edc178899911c211cc247860d0b5612941a889e291bb237449f89ef018e276246ec39f076227ac063894090ab27844ed820f11ba21544ee83b513b2031c49b4869841e17544ce85891031215600f814d0159080e43483b7064a0c8c3c3820310d2277c4f9820b125626a442a49df837e0c8c106820f133223842ec82171352269a434c31f10d2277c51189a91242082c4f049df863e21a40ff89e090d30c7c106820f10d20c7c46e89a9831a016417c803f16a5080e19285b7064a080c02c82f9007e277c014818d1351277e04089a9841a07fc5144203864a27dc02c82f9040616dc4d4803f01020634014499580b201d2421c14d159d06fe18f8323064a211c1db81be839312d442141bf839226540df89de839307240d98a0881f30be418a80f907aa0e442324a77806e282e23987e0940f26ac4c981bf13a9274e2bb850a9357072450349198aaa1594285484385ea07dc041822a9043246410589d2903713843c847f7896a1efa396c4d10aee2d3238cc5251355186e1f887748a7314e415e45cd90422ca22e1c1ad1642016c1144573833208aa0fac1f501422c7a26bc81b05b60b7413982690fee2e7c4214433884e2e0a1b6c57709a22bb2124c2490e3e090c35642498d5a091c11f87370e1a09244cd42e781ce289a124c73908661ccc12482e50e3d0926219873309c61cdc276872309ae15cc3568249070605e404e8a7705ce186c04785cd0986170c1b6833906c6104439c461b84920e0c30d44338e7210cc38480ab08560b14396871e8867101c0b884e30e6e13b4391837f0ae210cc2fe86070b4e173c3e2871f0582282c38c472d8e6613b439184e30e6e0dfc2d48b2f0b9a170c399840109da1c8c271873706fe157c26b840708061c243968b6306720db404e86ac976303fc2928ad9052206641564bab959203a25a5c041169529de04e8a76974f147c147c2ad051d2e8e0c88892913f111c5714151815605420dac1b5036e22a227ec89f13f908ee11d84db0ae207341c284fc87e70fcc1c94b9b8eea097a479c565129e0a3a439c35f159a0d9241dc4510892128a419c3690bcd115e22b844f094508b60c6822c90432b5c55a47d591e6288c4f0820512411aa60ba81790d511b9641086e5106607fc41d45e78bce1302372c873096a20ec10587d50dca1efa439c873041a20ea372c2b30dc90fb620283ec89d70b7c275856c82472cfc2854121824604825cac30f172918ae2ab85550c5504860908028972b0f4c1e881630aca0dea5c6c579082210e25b9c12516e514de20583f68a6714cc29b846496d7004c01280e48dc7003c371447988f214742324b5d8b5a17a25aac3e50fe92d4e04080289697031c0144b478afa10e2415c82b0156144258fc16b17562b1a555c55706f52aa655581ae910f15fc27188870a15211e4238aa8962b14841eb4b1185762e8a53dc4e315a229ec1134887910e2c22586c51104b12bf62258526910f17ec271857f0a120d5426484e30afe17ec2848ab7065a152c538842305b21254392869f08ca144457c8627110e111405a8700908321045684af98a26143c2b64adf8a3a15b428983d895b715fc5a74a7b813e07ea2f9c47d0359175e2f985d6934714c415e499b89422dea315c30f0c56058c1bd44358afa142a0e6c5710399084e1878bb2839b05ec1c2843480df2b6c53d406d8322084a000c06f000201b20e0c99b134607340e08990959b12cc1a34ac5890615b2560ca7100522d2402b822a940f06cc0e28a06845b062c11642e782f20b9a4cbc2fb05ee116c22684d506b925b620987f4924f265c4b68926944f289c52783c112c1111e223845109a929de1c18a769337290c4cd89ae956312c426a4a218abe154c282452b892a126c295482581fe1ffc56b8863104912762af85530a11125e24b849d0a55281610f894e921f24341028a1e8d8f1b1c487481f8972207a4f2c52513c9103e297840e92cf14944b34863890e218a40ac0f91029268e50281b5137d266e0dc89fc921f2ac44cd8a21040a243a4cbc3b7124d23ce47982110412268a479c8f3040e23720e9c1d315ad1d3e3a78996955326ec53781b914052a9e4dd8a6584e6257a4a7c0571175189e4a78626944f0efc1de8954932f26dc53281b91401245648a8996916312040d441d583aa22c240fc481103d284e4548a43038627f24cdcab1040e288248ac915134e08244704997944e24ac10289f28f470f14069461b96a6186c3d146ef80f61bba4c4c3bb07660e844c4486181fe) (ReplayFast.packedGroup 6 0x8b40c680270c8d193611682330c691916119822c8c87063c012801301d2111231cc46709a918de03087b28c67045c0a744bf811612fc0fc4631814a00a22d1c38310e903ce06f829f07be03cc2d182e28bb3012457b447f88fe2b1200ac0150bb118be00a8b4a8a6700542994479802a11e2090c0150241048e00a81228c5b00545604117802a045a24bc015092d187e00a8b748a570054295460b802a1f1a303c0150fe511de00a84768c0300543c94115802a04522fec015167d17e600a860a8bdf00542f745f5802a2ae207ec01501f900a600a802888cb005423245eb8bd607fc47a45eb934a080446f45cf81d224ca2d2c26b1359144e0c7818b124624ba27dc2ab0f1a0f4a217c42f06c10fee1fd8872836b157c28540bb876602ea0d9c1b30369107e37c84fa84a7118420f41cd88c2094a08fc11f03990fce28983f28ae7138c2b9454f8a5e1d4a0bec17d0d5114de0408b1089fb005410a822d169113ee25c86d4883f147c38240f5883e03d2129c51f04a5116e268878482db05bc0b64457962622da217c365081a0d1a1f7c18f032226b41f7814704d624ca1f7c18d09a21b1a11dc22d0d1e18d411d869487db19c431683810cd50e362f586ee85f7115c0ea42f7881217ea126c55702b22bea116c65f05ee093417d822d07020e34319424d8c6a197c53885651542198c32f818f14e2157c0c6818b044a057c15e8625031e1a54334824d048e28ba116c22d03160634312867c85ef0bdc347438d8316063431242fd93460b1a17dc2f70cbe08b417e82fb0c610bf617b865f045a0e141c1867a85f70dfc31742f996d611840128b230c8a18e4336838d0cdd08b605384ed04590bde32f8a710aae2c1c32f818b031a189411281590042004c3db8097089e117426a818d0d8d07be2d385c705c5073612782bc838311f40ef8b2a825b110c30f412792be0ecc4b0411392b609cc4db40bb876e0e8454c4067880a101c3da4027812207bc4774023836a13f200ec3cd0a4d005600a869105ee0bec01186970fd2009c3458403024e18042fc812d003a198431b80bb00ce2aba00ec0230d2e049c30385cf003a1a7c08987c50c99044e20b8112825b008c34b80150d220e1431b4127802a1a44011869705fa049a089c0150d22008c34b82fd0226049e0e686368227049c30085f90986008c34b81c1002a1fa43488637070a091c27d406789861e0a011c023004f14dc34f40238d3e116c345869f082e193408980150d2205c420180670d020bf401380e1004616942d385f50bfa2cf4217854f07da0fbc1b482f88047134417b82fb0f0604b200ac01500461d8a17cc2f705f20eac4bb4015802a008e208869e802b0bdc17d835f132e008c00a8415012d136e49884d984d225321e9c8db07a510f650889af040e29121e9ca11135e081447e42fd8c860f6c17c82fd09b60f4c0ab84d9138e155421e869089b7136c344464387c6190a26cc69f09b2190a26dc3df0c8513661f184110d210df61be88f70416286a1bec1ff040a2422013c027002a03aa0e0c4db09b21a041be866080a311d402841bb8376070222dc4d1024f0bdc17d835c80cf0be417d86f6803b19dc38e812700ce007422d84170c6e1a6c17b82fd048e052c313445b8046116c00a864f0582152c0fd80970d8d007613b864d0afe138c22d817f057e205c53d801d03ba142a033c0670ced113614181ac80cf019c0ad866480cf18dc59880670cb608fc5d141278cee1f440938023002a025c31b837d089a221c41586530f0e195a329c1270046005404b865d0f0e194a32ec0910702197411f890490571134411c57f16e111360938023002a025c226845b09aa0bdc17d83608fa319dc38e81270046005404b802308b60b042a581fb0d8d1c7633b87d10e391fa634885710d2d1f46162869e8f3b28cc13489bc8f2f23ec13488d88f0f08fc048819111b11e0e04783608ec72df438ec02305ee005417d809706bd14de17d82fd0a5e14da1bec4ed05f20bec053837c8e0f2a941d58a9a8def13841ba46db8fd2053a2ebc5d7071113d657c8398837f02241a341bb935606ec503410d895e12c42b64005800a04340df83250ede1b0c0558b7b09e9001627886050db6043400286f70156089c16081c88def04340df87728db713c422f44f7862a074e29281d2821b0c9443184f70e5a043422f436b86d62b5a086c32510c613dc396805900ea00fc0088b39090e2c2c5d0832316120b1436d87d102191b6e2bd882a89ef0c944d084f109ed1b4649f826912d5176658d8465096a08a22bac0db0e7913de431830715b62162183c30709eb08fc121875c86d727145d843078dba08f4361410d905e2ce4191810d0407037c0708706821b2344105893e81730de42e640ad96220bb42b64005864a141c0028a94813b1d8c1c08768800b13dc086831f03b6080c04e8005003e076c056814d0f060d7204ec32506460c7c08684f703b6080c27a8b9d0526141c183809d000b0c94191831f021a13dc0ed820309ea06c410a85b7000a082c10689210bb223b204ec01f00ca023c05682d7029a10ec1ae8339013a1bdc35586db0aea1e1c08780f301e21bb443486d0813b090c38e87970f3a221404e838101720daa3c3c6f707c61aaa27ac01f10461e1c27a88bd015a051c1dc88088f070afc0558463044d)) (q (ReplayFast.packedGroup 6 0x87458285b107ca1ba229ec33305be08a426d8b2906f22e5c04582c1015a2bf435744db86660bac2eb83c909b5136617d813f026a18ea1fcc2b9010e0bd2143c2b902d107fe10a822d05be151c26584d307da11920cdc15f02c613f43d18b0481d70d640f3819d03d624e417682eb06b60c340cd8353015608a40af8b13042a08b416f8333066e10fc59483c9078a04340e883f90c6e150429e80eb056e191c14381ff0dd224ea143c4d9050d191e070824704050a1e49889a5112202d4070419b81561fec175819b05be12d410e87f710da02b415c801102d20a1c19b46458a82151c0e84643810602a2320c4bf06c118fe4ba88b9020a2a3a2ebc33307960cda03fc07f012d1136242844c8ba30424081898c8033006431643cd8bae1742143c3cd050e040231ec3c307cd0be60ee8b3a80bf020402f8b9285c30c8428084a107da173202fc08105c204f402f82f88c7704040b4463789aa1ebc232857b086518d635c84a10eed185e13d8b84835f092c0d746158dc62e4a304c0c50051169613985a48aa3014c2a840e181be038435046078a661662300c86b0bdf213453342af91c60abc4de45eb8a820e6a2e7c51f021d0fde29983f68b9315542b2850885371e6414d878e8ac7158c1fe45c795760f4a2dfc41b0b7e29122e0c6150bc1168636385a108c5052626e81488b67181c28445b196de023c2f589b7040a28622d0c8e50bd9096e17f825a8b3312ec1a3456d9376257c2b0c2671461156613986d08a5b10ec21c81571259144e15986228a23017c02d81688563034428b82b08a1f1f0c1d383bd12f113d62708ac706f2228a275c0a715c1136e056808702d1124623385ef1561122e24584910212041449a4491912e041c440448b916a226a075c2bf0a7a2ac2005c00b01d511fe005863681e3002c078445d801611fa227c00b16190436005810c8887002c27a40ad801602b2214c00b1755109e00584ea884b002c56f442380161f321f7c00b108101f6005807c87db002c57c43dd80162aa21cdc00b0ff90bfe005851085f7002c2e041538016054a17cc00b0c01032e00580ca80ab002c02a42238016088a170c00b0c2d09ae005852c8497002c5934245801618220f7c00b15e9075e0058ac883a3002c2b64169801605a20b7c29303a2075c4b4416d82de07bc0b6423b88a6143c148879516d108de221833c84670e143b041d995860faa0bcc3eb06d21cc42f0414989921422005cb2d03b205e400586e5108a207411987f9018a12440a486e6846709cc40e4217818a1ca20bcc24b02f2002c39286e483a711ec18c418989420aa205fc49908c9002e05f84010ac215642138425085215340058acd0696007c1ca83a703a502fe05f8423084a019c0c484030e950626212842300ce1d1a005c0bf042e06240058233080a08da0c4c3a7031108de211842508521d0420387a480170da41d3800a8313062442b400b87660ef4005880f10ca214418d884a8467108c21284290e86100c3a04217874e217c0c4c80f00170efc00540bf877e02fc005c18900160ef419387ec83b3109c211872a817f203c0a380d503b202fc1cd41d9874e203c0ec83b310c90766407832703a70ef442541798e5e0bfa087c4c9099e1192085c00f15b903c601f8b8a81df1dac1f1870c81d70b642bf8af8804f074c010c8630ffd006e010801b002601d432681790cb207640c78025002606dc11b402181d6009c01080ef01e20a9a077c657004103ae07580270042063c0c587190216128431481e70ade15542be80650f2a1cac0778675021e1902085c021004e03c62bf862881d700841498656804318d40c5818f0042198c38c80eb01e20a8c17787e70e56122c11d40f18036062c009865900ea0bea075c18b031e008433187190d0e19040b9864501e619d205bc719054d0086116823300420a64320402184ee03ac154824505da08b404d844f08ba062c0c6821703ce019417c8021058a1354363808f160e09ac05b85990b420b8407880df02150b8631f83850c7909ae0bd81730c790086010801304d6025c170426b8122192a10bc277055207840bc818f004a063400982f901620b8410b89ad04d62b9c49942f9831e0b8e5178269136d091613b824515660a9c07542e1831e1e5a0ecc18f0316076211bc9ad04d6173a10bc26904e6283c4a880e3028e081447d4179831e085a075c18f00db26bc1348a2a804f190c31a8027070201b432980eb02f21a3a10bc89304d2229a0ecc9fb04d22642013c63b00da190c11686350ca603ac0bc83ed031e00940c6801301d2037c26d8513042e1a0c16082c507ba009a0bccb7d0afa118401281790bf610fc21c815507ca0be459180ed0cf105e6208869c81d719f433983810d1a07642fd406d8c6a194c321822d02f208dc036867d070203ac34641d988221a62075c63f01e61a141f28b8d0d3101b631a822d046e05e4170864301d62df43248647053a0fbc17188130b92171c2a9855f0b6216cc28585090916130c036819101620762324c0eb0c8618d404c8b7d0d060e0434946478caa0e0432840eb85c218d4321818f0042063400982cf058e025c4d1815501d6191c1c087b70c9103ae0c78025002603ac04880e11191009e01386668caf12843f343dd8042004c1ee46538c8618d41c1867e8c9f25441348932804f) (q (ReplayFast.packedGroup 6 0xb7c291849505ae189458e80a30b9e17ca16bc4b50a6e119421983e68463001c1838231013e1284190849506b617ec27f850108362bec16b800b07ce097c154441b85b2006c0ab810f079f10941f34307861a0c1a078c03f15ba03c2183c09f06b208f404f800709fe0b5c0058b4285af001c24a809f0573006c087423d8a460c1a083c1630a1a08aa04fc09f152a156404f810708be138c2848577013e08f2083c09f0c0a156435c40f185ae03c204fc09f0a46192c0c187b7050d027e00385230c92041c0ee8b9d013e1ba4435420d8566096422c87be813f19240558007020e0774115809f0c1e2e7416f85230c96056c17682b9089e083215cc64905be192c003810701560774113822b013e02b415c849f003607cc23c83e68573192408380ab000e0774113864b0572011c56782c50a460a1a15cc649000e041c0ee80ab0456192c16f815b013e183c24c849f0572089c05687bf08b2149c0f08331079e2d0a15cc64905be041c055800703ba089c115809f015a148c00d81f3057e11e439586470bfd09d60f982b3049301a41484107820e192420d864b02b6148c44e420d8dd21112083c64b01561924003810703be0cac38a8275044e0afc5c341078c92192c0ad85230362001c44e820d020e0c8419388dd057218fc05a804f0b1d041e32480ab0ff6183c08382488c97148c44c46498a462612106c897041a22e231fca81041a272a31dc17f102d15262a481e28b33227c2a3845f05b2166231bc7ff0e5516662cc889e8c5b13542a385988bd71fac07c88148b3317ac5714559815610722a4c47d07b9041e245820d020e18fa2a1c47b1629148616d81d103de148229ac56702ca0f5a291c4a1000d141630781fc89f3043426a44c78a76219a11ac5770a09001e11a8507000d08d611a84d1000f001c4c240f1807e20d40784235898e001c11a44cd89a6132c03444c7898e02ac5bd44c7800e08c2123c343158d06d62a981b4846b21bc12382350d9d11465c281e686bb079c5c28332848b092c1ee423f8a860d7200ecb6502b20072116c7cb07250076451845107b9001e00e8007047e13e427186250a6a09145bd822c848b15dc2638541048908b600e84f9047e2c740b18625042a08b426681a50ab11336266801d047e13ea266c23f09f22c740ac815f000e007416f80f0800f152429185070a46001c2cc84c789c6085411682df098e15dc26685410ba301a40e84599803a148c11f8b1d02c6001c31281a5042a08b42acc2ad059215642ae82b70519156608782c904a22032003c0070a9302ac5bd84f8800f08fc00e845f0c4a2ad4155878d07a6007422f80070a0d006600b8018847f08fc29ac50709f3007454a424389f202d4360423d847a090a11fc23f0a82151c25a801d09a614d416082f5002e027c0558485842a08b416f81d1045601a424281ac8a6b08fc2688523803a117a12ac3e7072108fe12a8adb047d095600e89a0847f095411ec23d047e1b7a12ac01d04871d7c12186c4819727444e68369139d007600e84e316f60074283801d01961344164419d8782143a065c01d0a0e007427180cb127218940ce8b1d013e085411680730c5a095408744b18962148629a84648197007439680ca8033003400c451f8866148423240cb803a2b6c06543918da215644e140cb803a141c2a481e5043a06640ce851f003a138c03982c903e218b415d82b3059e10d410a822d05be043c5a785551566146406583910a46050c39588208a93147c00e82c90566076c5688163169e15543ca82a68a470e441f3451f803a138c5bd893889b72e5c594446d88061bd222ec1770d4d10de16f845d1609041e2e8888d020e230a1fec3f10bd90d762a481d086a3051421b818484eb053438a4241877e0f0453f40eb877a25ca053c3c1077e2a6a034c5230a3e119200ec01d014e01a420d889902b62272034c01d03d6090444c401d913203ac0538899003a01a4120c0ab01d61c5200ec89901d6029c034889901d602ac3fd801d012e011c19b401d913203ac053801d00d1083e299810182420ff2034c64701ce083a00ec1e7033a226405582eb05da056c05381b1061a1fec0808139057e053400e824105be02ac2278275063610fc42783e707861f7428d87d3005e02d4034427596260b7c0558215045a09d40e8833307922ca213ac46d0a6616641ae401d85d60b7c10e80ad0f7e05a422c801c8203226405587fb061a079c0d180a70202191c120c24104e9040604b80470022067417582ed02b60b7c29b821d015a04041a8833306f2136c594410188da115408082cc897712ec0e845ff931a083449f437d97620f9a15cca83041a2732080c215045a0b7c0f982b908ca05a42198100841f17fc462820f128907fe0e48226814f07fc05381e503322264105c89d050e0b1432380e7126a082c465420186fa238410089a6814f02ac05381db044e072444c82c1050d14f62a582ce83ff029c03980ab0ff6025c44c80eb858a0a1a053c0a703ce06640ce81eb05be02ac14385410a8e152c0ff822911320b04162844f01ce03aa0ffc46b042a08b416f84b508ca0d2c1bc843316520cd415385fb07cd03ae0b1815f03fe0c1406984fc814f0cdc0f5893901d6079c0cc819d014d0a1e38082470f7907ee10a822d05be07ec07e8286814f02ac199853d014e) (ReplayFast.packedGroup 6 0x1ae41558106804f0014312809f03e21344267801b021e15fc5bd812313ea009c19789e5059712c4166402789c2137c02c8323004e1e42087c005013e07c426884cf0036043c21a8b7d0bfa27d41654213821601041568522821f001431286b903e21324267809f003613c410985fd174e03fc1f3810e8427027c48c80050c4a1ae40f884c9099e13c4087832309120ae40d2c9e507cd043e0a480f5871e1caa002c09f03e2042c59c841b05c210d455d82f5043a03d4570831104262ad4002832305721cac128856c81eb07c407a834f00ae01d4021809f0836042c1708abb05ea2dec21a8b39159a043c472832f034e0694155878d000e07064d78953056615620d3cacd060e0ae207ac05700ea010c04f81b5034e246420d81d10ade042c0f882e11576087417a8b7b086a064c26484cf09e20d7c563840103820cbc1ed837d035a0aac3c6846f000e26bc51e88fd146e28ec51c84c100f20da42e985d50bce16142d684a909560c241c380f505a21e221bec1a5057209441be405f96ca017a00ac01b0029029e1dd80a6803b087400e445b803617e215bc515056d0e460398071003600a20bac19302e902b616c80ac871f13dc3ff41c186460702170c09f08362dec59c800705c10dae4a98273135d0c1e1c783e685c307cc156827107a5043e00d8487165214dc1c7810e845f0de443141f39266252c10288c68383121c594836b1569052653789bb149a0c1c50141078f1a0fd204fc32b03e6027c1928495065a07c427f85010216006c0878149055a2c2408381f9014618dc154410785b20bfc192832d08ce006c0838019087a01d4020872b0721027e19581f306560c9424a81f109fe119c280810b00360b8416c8afb02aa055c0ac8ae1021e052400582ff013e070456881f908b6001c2e385b104de08ba22dc34f0c0e0fea170c32b065a07c428082e10dae116c16742e186560c9424a832d03e213fc23385010216006c0878149090a12f40fc863505c21e3403b44bd85be00641f682ff00ea01041c884bd0e551216280846709fe006c24a810f09d6042c1a78acd0c0e12140fc84fa890b0b7c00c848507da16ea275c325092a006c57084eb114613ee17084fa8b1f17f4244407b94ae286c5308a5b00f6280a117c9b31322163c4da41b984e606e44b14077935e23f451b8a39147a284451d8077045d07c60f885070656042c0f985770a122b541b0836508161fba2ffc9b114a6084447f4505800e24cc4b2842f8422231a0f8c507065607c40f9c03f00ea005c047850501e107c6363850706561904283832b064a086c27582c9059e07cc0f8842e8b9f173c1dd88548b9f2a6c1df897a8b3326cc4da8991136e163e03d899e8ac725544d88267145915661338a2a8a7726c41398954840308044b841ef83de0d82097c111025d0b5e14689e70be90a2616b818b051114de19185cc8a47279c30f451f87da0f5225ec51d07a10336066816887ef216c50941c787da0fda07cc02501f106760ce8b410a1d06f628f81d08047008c4d78897037a264a0e2c2dd0a021324087806905fe0a420d9c4e31161008e01181b3038e071445042b7856e09621ccc511035506e60dc894685fb126c232423b8eea08ec1cc424b85fa0b3a0bac00304950086010871881e705d4079420f862a0c5c107416182c2158a258cb7d07cd12b60ae808d0be910ce29d84328883101c39f416f82de1e9a21ec425162a119214ec2a1053a1c7a21bc0fd0dfa2c5428e810e88672c8c1ff441b89c6253a201cb7b059d0fd647e8a43146e06ec53b89fc87df26c41348a2c879f284451e89fd147601ec51c434788061d1a183c03d08e606e43f041ef868e0fd41b2407b895a01ec1b487c107d5009e292802703de2092170c2dd08ca01a417f8a0c850f12f40e8425586d21f245ae8388847b001c3e7883d0422201a0adc80102b508c60038828845f12b4419420b800e10f20adc007105a2ebc3e740a3800e1ee204fc28d05ae15542b28ab6800f001c04f80a302b61662100c26f10f9062603e860e82b7028c003809f08ce02ac0c4820102b6077411381ff05821aba0adc1890402056c05180ab041608a40ac8afb0af60a1a105c0a3000e027c23386af05821fdc1054201814626120c4c8990147062411e82d9013e001c27f850108ce006c2918255092a08041908307110e2c743128107014611341e74201800e125411e82eb03120b64118809f09fe1404233801b08820804395822f16262c7431281070146113408683d705c2119212ac523031208f4003809f0a022bec0ac8b1d045d062604f800709fe08f400d846705b2095418383f905d60fbc04182f5020e087413a818884ab0c1c04f84b5047a0b6400384ff0a02119c00d881702ae0564568847d08ca0bfc12a82d780d20a3212ac23d060e205c003801b013e0564568847d02ae119c25a84650a46221c28084ff05b20b5c212872b05fe05fc2f9861904a90c1e00384a1045d0b5e2338495096a119425082df09fe140416b8063043a0b8424282bb172d0b5e16f81ff15a212c421984368463027c00384670a0213fc118852305ae1fec1ad8b81087e025c0ac84c9001a2c7429b848485af0c1c003823105be0c8424a809f09fe1404233801b05ae2c740b1841b079f04341e784648837006c118809f000e119c28084ff060e))))) (q (q (q (ReplayFast.packedGroup 6 0x170a117c8b31126084443b403f807e0cd20e5c4db10c503be1178b2881b3036400380ef0396036419d40ef81b203bc19d86a3000e26ec53087e504da0c344af40d981de0c94386819101b21ab439982010afe001c4db842d07021c8c2708509112626f4058835b11b103be077820105421dcc16280e704de122a077c33b064a0a840774325864a03ba06cc0d907d20ea4150873687d303641d482a10e6608041f482c50e121ab4203813087d303641d482a10e710ea619280d98e1a0ea4077877304020b1439e80d904de039c49f43a981de0cea015c02b0e190dae0038a44868f09a44e841cb915a072c4dd433f8a222d9a19dc00714810c960038b9884cb09944d64037854200da184c60b06e90a660338346852f0edc2e7410b821609de13b86fb07061ea213bc37f070a1baa138c3df0f6109362768790828b0de4594413b828a04ec0b4423b95e20fd20a1c00707e903d641d84670c5903c627989648173050c09c8168807f02e44314005807e0b64002403f807e080407a82a9106e00160788004833b2e6c1f3410b8dfe1eec1c087ac81eb001416e80f0819b03f41ea832307b1032606480cc80eb2b5c191825e80a70b743c68836807f001401f807500ae014c22f8ad10d7101460ce83bf0a1d00de14b871680570a8414c875480330acc3634005800e00644828005006e299a002c005069600aa002c007003200140858a3c800b006400285ee806f08444db4005803229244828037000a0cb40284005803200ac259823b000a2c24126846714c20aa459d80f4849b00644db832f00b201d4020839a8477001c11d801904de26da11dc019055a28f200cc00700320ea406b41b9840216fa087ca41146e0ee44a940d781ae0daa04fc4b7097500660038019064a0cb415487ff055a0cb41d48b090801006600c8323021e2ecc156802b013e08ec2fd409f813e043c00c8323055200ac19f83e701fe14940dc410f80320c8c19482a907fa250c15685fb0e4a00ac04f810f0c4d0066156802b16120064138824d16120164187872b00ea26ec0208a6484e32c24002809c849b03bc13b832e80330ab458482a9003209c41568b0900b20c3c03a80410e560932138c271055909de1a5852884e32c241fe424d908e26ec4af8b030ac10066197804300322cd4423423b869e0b420dccbb304760f62087c3f1072900d601a803b006e231a015c10f065a001c015410b936e09b41d4895a805700ac087832906be1c9406bc27104de24ca03bc377049a0dd2015c02b147a043c1948a49120a00dc028c3010ba616bc1918a55055226dc13b807714021d3c0284077967209ec4ad8267145d00ae087832906c2043c1918329005623f451d8a39146e1e041b485d30b0a035c4fe8b3906d500ae03b81b9005617ec2a587728057042c08783290646001404e855106ea2ecc03a894f075200ac55d85990a760c042e9858504e610da0dcc09f021e0ea40dc832906be0f9420483950c4d06e608783a905520c8c00283e70dd20dd45d9894f0e3217940dc4077800e043c19680770bb6043a03bc10f065201da14ec43d137d08ce392835e834b11640d241bb884e0a04111407783760ab410089af146e28f426085d30bba161447e8a3b00f220dc087809f064628e403b836907d60cec4fe83e91672281414e8579088608ca14ec2ad040228f451b8a43135e13042e98585147211c451d83690c7a0c22100c29d0e1a0a7c3ae41f184e6254a0ddc2ad021e042c19181f103760ddc1ba8bb302c623cc3c68abb00ed07c61af8413059d06ee15680050dd226dc1378a3c822726ec1348a30821f001c00281130656010c03a80570aa2043c1d48b09055a06ec361876f0eca0e0c100410f8226010c03a855100ae0cac00281f10656006408741b983721662089c361090a0cbc089800509132e3444f448580b201d40208926873709cc4ad411382260cbc002839a88df09cc2cc443792ae25641f5894687370d7c44f8ae30a7e15140ad839a8227016403a8041086e044a21ec27312c510de02c807500820ff418784018e562a9a1fec0050dd10fd62d2864e875b2d5c21e438785ba17421bec8710e550c1e1f38ad90c36097a170c5650abe146430542d1897e1b1a147c36107fa0d92119ca3712a60eb451f4213842629341de8a6c84270edc1d98a4e83e3211c04e8a60834f0eec09341a5889613520a4c7450d6a0e043a4409d8d7a027435e85a3046500d647f803512a9048e1d589b8820f2b5c3ba8020813f00444f4402790c6121c22b4019863e18da002c10b09e207c404f8919000a00641a580271576138c5688b7b02c60a3c1834027800a18940f8801906960d3c04f81b509a2042c2788027065e048c08385fb16f6137c2708acd0ea20d2c1a781a707f5048e04f81f100320d2c013832f069e0014267801b029215fc2fd81a50245052604f800503e200641a7891909a2084c14787f1059d009e04f8005000e07c400c834b069e132426784f106460b440a4838f05c10066002809f123207c408584f1004e2aec2718ad100322dec0b18075051e010c183c2ab0f1a001c1fa4027800a07c4085801b000e009c18f804306520d5403d843705c32d1c3954027800a027c2788027000e0b442cc82a904de0fd2168c09f09e200143128107000e0c8c5848149021f0aa40dd80ee820f) (ReplayFast.packedGroup 6 0x14c39280e70bf60afc1f380dd061e001c08582e280a7002c15682eb05da0b6444f8333088e0a1c05d806907ce10fc20480530c4d02ee15682ed05b20aa430280bb034e0f2413d81d103fe0aec11340bb8c0a068c239877d034d02e619983e700d30f143134061915602c447f400b89a2002a02ec81b0a15002e002801b00ba119c24a850109fe0aa4005806101fe0712005c2ad05b20aa402e84ff0a021254233801b0172132415c806900160bfc0778331097612241a780ba81df006c02e84ff08ce140424a82a9099201a429082ca81730aa427f8501092a119c1418521059a072c5be8aa280c3119c0c9828100c2000c232810f06421092030c193000612d4086828304d901761998337055a0b642bf80ef02fe24640da8b7b021a1384003805d10360f143138725061a04d42ef83fa80bb018402e847f027602e408e81bf06bd03be07382ad066e0ccc07785fb07ce0f1402840ef855a0b6415483370666006c1ad804b0992133c1a7806902420f9c0778183059a0ffc18a419b833604ea18ac47f0a3504861f28315062e0f14090415d82ba147c199444188821db20d3c1a707e914ce27188ba8a5f1f7c2368a6c8a47077419a44bb95ae217223cc81b16f502be05788cc816711e405984ba8a3f115c1ae445196f6138c228451b886a0f9440d451781d22bdc25340cd8bbe2bdc0664515875629aa090c1210831143e10e864283a7074c198444b8666218c01140d3822e034a0f9c00703e510ce00385fe852f0f6c14b4313814a0c4a11ec09316b5056e0ad823c803b057c00e42218972088213ac18f0c11071600d81c483f7112c2f541f983f607e20c6c18d04e90496092843285330a643a540bf88ce02fa24cc5df05e90bc65ac852f068a0bd20aec4990666121c0f3414986be0c6c1ba40fd82ba058c07e414182920bc41c2814902820bc21d7c8d3075e24a200ac447034a0052130c26103c513ee1af84e9896618e2059c0b5016621fa253c0c107b10ff6191832103d50a361fe828c8443088445142a18aaa0a82229c32f066e016459b4311800a05ba12bc0c904ad071e1ba83770aae129a08cc31109d20dd2046c119011905862298161038d13ae16e827f0219034628b80d109f511161df83a712fd090e2758908834f1f74242851b04861112093c1a7024e0efc53644fb86fe182c56344f7955a0fd2275c10510ed136e4a382731321130645288ef0162286225eca9f075e260225dc8af0162242a25bca6b075e2582256c98b075e2a92236c46d0df512ae53183a714bd015609f813500a90b6e020870315ee031428c4197854e02dc0cb83e683d30b6c12b4121824207a2123c02906fe091a254c2ed0b0508e63878238870f0e1c15344a782b210fa24bc0b5016621ea247c3e713ca0a9a245c2130e4a249a244c2dd05fe2e94563433f8a1a088c19f44858fae0fd223dc81504ad1146151845088f3298c49280af117d11d6151862088e72c14115423b8476189a22fca4b074e293a0a2c145066510f6019803b110110de1e28b28816f02dc1f344278332079a211c39d149510060f382ac87ff057415a8290844b089c22d82250aca157c27e80c50f3508a627e822887ef26f453981cf115d0fae2ef80e90bea031414843cf879e07421bfc0a10c6105061bf86b0826f050409b816887d302c407043cf82ea13ba143c287066d0dbe18783e681fb023407e428795c611ec19840bb81760ecc1de828686a715541a940bb81761c1a1a9c55d0aca06f2180c35f06de21ca178c1490d660e0c3a142a18aba15942b381bc850f0e9c54b41e98a660ffa0e4c14b08a901ae16c82df0d7220da026c04d08e601aa0c3c011104d0376062842281b3131c25f8b72804703740f481c90046037406c4023804615f40c3835b08722df428180dd07ca0ccc40d8434830f141c06ec023030e0bbc5be80dc830f12840c381c983920802120c49715c907261778022822b001c0e4402b91262294102887680470454011802b03d20802015c1150afe07a401189190f4200aa105c8c70162256a0e4c9651296082446341158942011c011802b12ce0f9a011c4f100460fdc0038a37115227f452189af0062282a06cc3f709e20fa400382f08047061c25080d9064204540e482a100461b0a0e4c353000e0f3a08ac18709fe1404250849501b2133c264801b0392200408a81bd07cd03ae12080eb12dd061e0c385be83832d4414387be830f061c1808577000e082c040860f03820b22180c50915da164c10542f1946e27f453b8a42830f141c25080470afe2bec0ac8ad1000e28dc45489fd0066061c52282f1064228f451c830108ea174c2c285ab07d6129c51d84bf14210fa61f4891c87fb058c25643e990f2244401988eb08e624743f0891087531ccc14f879e825b14c41634037860204b43f0402b806e00aa035c06b091d043e2a1846508f2147a029c3ed0725011e0298047021e0364177833707d203d610083d280a7011c00380d905de014c07a857d0dae14f45a3410f81b22a441d48488808f011c06c82ef0371011e06c82ef008e08041054047800e020406c810f008e210c3fa8096821f020406c82ef0c1e080408743e987d20fc62bc854b08710fa623586af06aa2d1a1ccc17507310ea61ad8b46868f0d1c53c432586f602945b342a196321dfc51e426d88fa)) (q (ReplayFast.packedGroup 6 0xc26c424580060912148c0030a210a36001844e821b000c086428b8006110a03ec00300f90a2600183ec850f000c1ee426380060bfa127c00305f5075e00181d682d3000c0b441fd839a11920eac5f30045019e03382988153000c5db80a908510046008824f05ad06f60d8800503a9069e5d984bf037905962708bb30649056e18f800a811f01242c3406b85361c8a001c1a702b6098c0478003032605942b382df05b201ac0f38bad06520f5c35284d707be1b220adc28704c5023e0ad808f03f90a1e16f82d90c69098e13187e304e6201a131c26302b507f613181fc84d70dec0a0423986fe0dda0e1c1c3141507ee1df8238809f0b74292826a805b013c01640ab88b207ea04bc4a1012d01a62b28068806b00d421580aa8507016c287427f83ba0cfa13ec3db06f909b64f3828c8027004c1f542678a6a0eb20fdc46103f5063e20582f081a3063c068418984c60622126c4110bf6105412682c684bb0ebc1d383bf119d096e1d3888884b320141d383bf1279093620a80e70566050a11dc4af09dd025e193809684730eec256402d80f200b405882210b19066e0cd8160846f11c42c4848c810317b4040835e8467057c0ac814e844f247c31942218bba16140278369046e0c2a10fc4cf0b1e0ae20f4cb29051507860f08a8d075629fa0f0c3bd074e29f20e9c1d3084629320e9c3a5076229a20d3c56b0ab6069c28541d186b2002a0e5c007055e242c1088a74838b15f45a741bf84ce23ea0dec37504420dda013c0c3004d06be4ea84f313a104862ae855502ea0482034c55504fe01a20b0c4a1012f001c0a28097063a0cac24a81a70a0213fc233801b09a213241aa834b06b20ae45a3816107da06bc25581bd08da1cac3f241bd94da02cc1f041af86a60f420d4ca69074e29b20d3c4a100d70b7416c82a505b20b743c6806a834715fc156419b864e025a0cbc779053e1c4a0c1c289035a008a0bec45f077a14520bdc1b1062105ce166863b0591057627189f0828b0014023413b8ed615c43b7402583a60cda009c013004a03a2096c1db0009017e10e805e82430a0c0d4411d91b221dc0e7890c81f7074414181ae8003124c30985910bee00041f1838a81ef0d644c740e38a8e150408e40dd888a12f2069c2b304ad033649380bf86ae049a05dc54903d502e60c58063005102de096854c815705f406e403582fa00d40b986d8809714ac510403582fa037438d400b817200d41f2804b0646001c005807303b602ac0cb80b7054e123c15a872100ea093c513854b06b60d4436d82ce81570a8c11d87210e4a0fbc1de879c812f002c02581e1000e00d400d891900e6033449381e109e20f0c0ed81b10646025c26d80bb0c1a161457783c112ad025e52389ff15de178c3098bb914a1014648789be806b012c01a8323015a012c01a8323001601cc395800700a100d6005804b03c20cbc1f38035082a152c00382e6806b002c02581e1065e00d41f381db034a001c04b85fb0e4a104c1ad834f059a0fd4159846f03e5025e039807103b6006c16782a705922c1c20981810aaa0fac05f863301260e442fa824f012d00d6268800b0096078419783e7086a137c05581b5123215f427881db03622c1c15c82db059e17ec1ad80350a76136c505829c817f0e5c59180f70f2902ee26d8819053901464dd811304e61c844af404b80960144056c3f100a72c244b682ce80a3012c069800b00360f9402982a700a210542bc854b058e10fc0ab80ad01ce001c27b81e6815b077426584cd139202fa028c04b01a6002c1f28053059e2c1c2a982c9023606042098447054e02b424f86390d5e12cc29c80bb072e0142056c2c9059e046c16e833308fe0c645d480ad15761d3440640ad83322e72029c5fb0b02152c056404b8096014c06cc54b000e084a029c0530096002c00d82a705ba0f9c292864501b20c840ee848f08ed0366069804b0a8e014c15383e70a4a0b74086864500160ccc213877a80a7012c00582a3058a0b041f380e700a6001c1fa847b04b1014e1e280528097012c05cc0070915012e02582c901a6160c00583e7054e03ec22484670666079c21383c5061e2ab411c80d901721b8405d404b81a6002c16c83e70952012c071849f0c7213e425983c701760142071c04b01a60f9c19983c5061e001c08584aa8097002c06982d9054612a417583e70e4a012c24f84f9078e014a025c3330bae0d740f383c900960adc3698222815b111c0d282d90546149c27c846703ce0574199835d01c6087c0568343165103ee06986af09aa2ac407d411d899606f2087c633059d03ee15384eb102103be187830880970b7c223835b01de012c0cd40ef869e0b3420c84c716e612d41e286390665038e1ae814503cd03760bd845c81a7002c25081e700161284199848705720cdc031851b08a206d448c836f06660cdc21b80dc812f006c01480d3012d0376556851880d307a412d4053800e189a013c13501c5002e002800700160ab42a582c505cd002e0298007095e157c2ab85650016227c1998287004e1dec1f2806903aa1dca034c2ad05d606ec47c80b8804f002c15682eb0552014c2b2889f06660694223802700d20a4407d824d112a069c05dc30d046501a62b5827d11ce097423f83730f21009e140841f004d014e005889f06660a1c15682d905da) (q (ReplayFast.packedGroup 6 0x7a6001877283bb15d438641db920621dc4868901023a2ee4561816683a70f9405641d18592000c163409589c218a404a8ad48377074c5358a6d073e293a0c2c355002901b6036826f04c905a6392836482bb0d94183836082b70c0c1974117892a0bf207ec26f068d03e600d823881130d7c1b0854b08310216042808902d103a651383f30c4d02a612584da810f05645554083800e003a02ec00301cd003e4db839b05c62bac15b800f0e4100fe240823a802b002c0248721007e002c235834b003601740d28309156227c435781d10092039c2ef8bb7010604fc40880a90bf60bb422d801507cd020e00d800b009200fc02e846b15622edc07381170696177c0d283090d5e04fc40880a905da116c041812d0a4501760058049007e025c043805d0e42246400d812d043e06d457b851880bb012402e40879702068202ec3351232145c1f3403f80160c6c056815b03a211ac1a5803f034a2ac402e87cb000e1cac297405d80160c6c1a5801b08d600fc357804903a203f40d2820f16660f542aa831713e20c740ad878b03ce005600a85b0807f002c18e831b009211ac2648919007e2edc23c80f901d100fe264800b06360c740ad804908d60d2c01f81e700c6021c594805d06f213d430b81ba810f006c0f3848708ca24642ef80aa807f002c18d80ad063a056c024846b0696006c0ed848710c600fc031828102ba031c01484fd0452021c0b4813f0309076e003800b063a06d4264831b015a056c0e8846b06960b3c5b1852f0e560e3c15241c981ce05aa069c269146903260ab816303920a14286824d01922ba406983d283931434003806c83730cac1938046807700f421e4039807600e441841b3842226d20c5c2ef059d03ee23381ea802b062c00581a515620d541a580ef01f600540ac843f021506860058355032f17ec1674175800e22a20b6c4a1028905ae00389528287059c1b4838d0bc1025604a850a826b142c0cd8508806b0a4c31d8003006a0b2205ec3c114a1026e56c8319090607a201ac143026a0a4c0898507036a07940d081930c76001c388891916f2065c04d811b16fa132401a83a90572094415e81ed097e086427a85b90b6a16742e281eb0b52019405e83810f31050e149863b156504d6149863b0401044e149863b0942080204ac16103360552049c09501260044014410d83662dec15540b58036091a018c031111d02be10580b5015d03de003822e81eb2ab420040e386820c2205dc01b0bf9029600787da81332e5c0fa408382da0aba040c72b0a5101be0b586c6802712840f34003882e020c2688013000601bc16280808107004c037800301ea006c16284550e6a0294040c77701ad004e009806f028e044a02ac27505ad004e037800301ea006c04082c316fe151c09a813f0a82004c0f281eb048a0a440ba804104b60434269823d03f9004e233813f026a01bc1618b7f0102000c07a801b082a004c2b2858b047a020c02a819f0175020e04185d9009209d41704083827e051c09a835f06020dc41278169072202ec4308330802701bc16280130eee0a6c07a8541027e04d42a3806f0006006c266824501760984041408180de0b140098777000603d400d808103c6079419680838656084a040c4cb0a8e04d409f8541056a1334122406f882e000c07a806f0e6a13b41618083171e066423182f5081e07940f1832b0101020e0018007058a2acc07a8099147901be0378417000603d45c8819908aa0b0c0ff406f80de0b145598083028e000c2df408380060932037c2c51566000c1618547051a006c20a84d301c60f9c395806e8007050c07b8083000603d416284170e6a06e40ac8853045506e60a7885309cd050e07b8083082e044e168836281ef001c001854b00160d2c20783f50eea03da009c4d1002603d400d8a25014b08fc12082348107001c1618083029a000c31180f68107000c0a14013882e1152001c003082e051c1b28003082e0b1415380830e6a072407a84150092176456b872b0026076c0ee82a7046a079c49c877704f6044a041c2c5082a0a9c04185d907ce0c6c12f40838006105c0a383648007002c0418049027e000a041c00b08d6012407a801b058a132c16185470a82020c0dc823d014a0dfc13a80c705c20e1a0dcc08308d601240ac85df0152214c112408381060bd207ac1b9162e096416282c3028e126407a422384460aba12dc01b099906e616282ad04b2051c16281b884b3001c58b80d6849b001c06b424b87ea09ec06b41fb852206b2053c2970b9e029c1de898a8377154c2bb881082db11340dd41658ad21aec1ca415586420c9c0b2832d004503de25b82bb074e257206ec4110af20b2c06e40ed931207ea06ec41508220b942bc87b7087205541f280dd072e093412540dd882a039c2088259082a039c20880dd0f6e0554076857908720ca412d841501ce0b6c20882e50af222640b682c7016214c407b825c82db09bc35b86f302da1b7216dc42113a50b6613989c085970c9c21c425b9182096c44541fb83f612b41d3898685770efc25b42b78b621f643004003800610a202ac00300a9038e00180e281f7000c07d40d38006034a05dc0030175095e001825684ff000c13f42b580060f3a09bc003026d0abe00183988193000c064409f8006027a14dc0030c8908fe001823e8533) (ReplayFast.packedGroup 6 0xd4129801f016a1c8404d40358992133c00d848708ca009c2688b8509c6015c167813f0069015e243805f0ff601d422b4035804e002c264805709a20b3c01a83d3043a052c14c8b6103f1018e047805708a602440058057000a112c0e280628123015c199832f003a023e005824c80af0d2c02b808280c71324267801b0016008c243846500c613441f383cb00ce060c0d6825102e5019e00583fc80af015c01f8329012e002c301816f01e5015e005803f012e015c0f280c080af00fc182801b06aa025c02b81b5020202840338090807f00fc024c00b014d00fe182835506b2023c02485fb0302028401f408f86aa065c024c34b08d60d54047835913e2042c5638233009202863908090811f0244047830506b20d5423589f10696042c0a480d101d90246005808d800e01b2043c0e5157a129c1f3405780ae018c19a407b88fa05b4251407983d603ca030c439010e10ea028c4390876155416a403d81ae2bac036403981be167a015c459068203ba014c9831265005e28280f7020a14a200ac039126d004e08980c88017004c015800b06b2005c00a800306aa0614119808d0fe200a425081b500a20a8c2bf817f02a200f41fa4051854e0744408811f072203d2015c34b0015005e00b8015099207dc5878013099e000c005818506aa0afc2f287f100360a9c1248193000e02a200bc00b08d600542718029002e0a9c2b9819902c607fc0c68624802f00544118028802700a400a84a109e2002c1ac8051069601e42bf899b15b606140a8800f004e0ca418d81db0026018400b88d503e60fa40154079859e014626880158106002c1a5846b00a200541aa8079034a2ac40c2822d01d901e6005835501420056028801507cd0146005834b002a1ba4016c30f00f5005600580dd06aa17ec1ac8015005a060401fc14f02360b22016c00b01ba0682014c02900160d542fd82ac8053020c005800700520c9c0cd889f06aa000c0594029800e002c014803f09e20d2c1ac835509a206143f882ad05d62dec0138005083e0c6c01681da807f00a4005846b00360d2c00189f1030a0c141ac835502160c4c113402980160d54003802909a2061401f844103ba258201fc02900a2002c1a58359000e06f4431803f083622ec08e80170d9a00b201fc02909a2100a014c051005202740de8121007e0a6c085402980160d540038029063602ca028c07900a2002c00d872d06b20614182835501222c74312815900b6043a048c0790e5a002c1ac8355030a01441fc82cf000e053c0ac8ad10496043203cc00500160d2c1bc809d037a0d541828359000e04741fb8079000605042038405012204a43788541031e153c1a2802d03e6030c05c407986f2042a028c007001611ac56d835906960de404e8355004e06f4194831b023a0fdc01686af0506207c001818f04d6101c20280910de100b6003802b00a200b44da89b30286267a016c00700560814260800b000e003c10283550696287450b80790146287c18e8a1506d2088401685f1036e0e244fc84f115a5028e10281cf005a285418d80a3015a10b435f40b381ce049a013c0270166002c1aa80a18006039c05040b3804e002c1aa81850143001c09340678eea03b2013c24d01662bec2bf80a7034a111c2aa8b09028a0c340338073004e039c0a582bf05e603641a5832b08d60794357826d014103660a2807300e203640ef814501b2111c19780a105ae2ea404d40a1850e2e5c05040d989f60792059c24d02fe039a053c00301ce0932033c06701660cdc0b084e901b20d7c18680a681b3019c07e40b381b2019e07d8a891612019c265857b15f62d7c0ab82670e56001c41c406786b20d541a580fb1612078c30181eb16be12440d286af11ae019c579855504fa028a033c0e700ce02cc070816b11162b2c4c540fd8e4a001c49340db8ee2000c073870b0e76036c07e875b053e0ab40b540fd8ee2000c39d812b0ed2101c365870b05821d5c09d80fc825f12840aa81a315a9046625082ac80d70b4c14a838300d503f60bb843115fe04ba050c10b068e03f441f408980f612cc0148639065e0ccc00e80290016093203dc02900160dd4272807b0c720cbc199801d049901ee014800b0006001c1bb81590a96071c0af861d02c602240c480d68053006c235834b062604641bc837706ea069c184815f02b202842b285570abe001c1828355005204c440a843f06960f9c395807b025a09fc19a413180360c4c014881506ee05640af81a7038e0734143872b07ce01ea05ec0bd12c503060de80f2807b054c12b4033806600f444940b589c202d2055c033038501d628e80aa806300f40184011803e0042030c47503d5014600380508083125c030401d81ce0cb42ef860f000a010409881e500ae05c4001801b00ae010401480c3018209d41918af702620ca40a581af07ce01d41ec801d0aaa15745798810835f000c1778b070592154c40681a707f505c600d802903ae04fc07341318652002a088c1af13ad03ce088876b01e604ae172877281e7001c079873d0e1a036c10082ad039103ce088876b0e1a1d7410082ad01be03cc0b587670e4a2d52088c77303d21cf420381110ede07a439e81310d85044636181e90e7a02440038b450eca09e42cd85cb0b2e169c0b885a90eba0b043ac811103ba04aa04ac57f0129)))) (q (q (ReplayFast.packedGroup 6 0x3c18d804b004a23644df80b10076017401e404b803e012c46c8273118d012e009800f0162012c49989bf136600ec12a89b5077e01ca025c2110025003600682f8808f003406d4045801a080a021c00d0d5500fe00686ec807b003437f402f801a1ef2015c909048624341dc88ff005e00ac022402f921a0ee447f8877005e06f4474803f009900ae1d18907056206fc46c401f801200ac00f89bf006b009414e401f86ae002400f8893115e00941df8882803f007c00780090016004c1ab834d063600f401a89b314b200941df8956807b26d452e8025077e256201ac4f3094a059c2e084c480570ca400fc357061a049a004c03d0012035406b400980aa011c00f8013006a0c7c0ad805706c605ec0798071085e003400780650012010c01586e9161225b4035858700a100ae021802b06860184025808d0e5606a202bc047003e14140068055008e003c021806500120c7c0ad834900ae1ba44b680e680af02442a8880300ee073455940558652011e01a804504de290a022c00d02de07ac06d803f801e00ee01f84f3002500d600789bf007e004c27980470652003c4df803f002613cc023804313760c7c01a83b3137900d600689b3001e00d41d089b90692031c4da80f906d21eaa01ac3bb126500c60b78078805b002c06b4021800e0c34008801306420c9c01088d90412267c4d881a7051e048a008c3270022001c1908031008a000c2a5802c804b002c1868021802608443cb87250396085c1de88fe80370c340b4401380261c9453a801b077a294a00dc0131382085c069401385b22592006c06300ae017c24d803b004a15fc00d8055006a016405d80130552003458482cd04a214a4010872a8037017c00d805b0372018a02dc06300be006c18e832716fa00d402a82a90ffe020200dcb7d006a015400d805f06c20d9420685ed0026018c006805b00760aa4083872b1229016e03180578232004a02ac05700aa051c01a8063001a001c0a6812680af00d40318055001a001c07380cc8027004c0314055800e00f2025c09700dd00260ba8329010605d4002817500aa0024195805700b6084448980630656007c025833b063e1cdc1ab882f0a5a09c202dc17500aa0d3402b833b069201c4108891b040e23c404583b5073a05ac046891680af00244e7834d003e16fa004c32b003e129402b811113aa0c7c19c80cb139a11c411b848d0bd2183419e858500120ba202bc01f0b7e001c18681f080ab05d400f836a808f07ac0b7804680931f541e08114808b00d4044402b889200aa01dc0350435007e00f8329015900c60e9801e805711640504011809200d400880830016062c3744011809200d40d28083007e009c005810b07ca2ddc2098b0703020b242aa8553023600ac55982010022067c0498b23014a0fea015c0eb164a0782013c0ad003f001c0078027009200d400f832101121ba200fc049000e00ac018805700760c3c01a81a5003e2c940be834f001601b40a580c505e6049420c401f800e0124015803100ae00ec1878035034a289c31380e9069e0e5c591839306f2007c067859515760af4166403b8062001401a800b02de0272018c027000e00ac00580310666007406b403180ce009a016c17d144e202c30a8b88804f001c013800f007e084c01a854b0215009e007803f0426009c007803f006a152c1a781a5005a2c944934027804e003c01f80310a96249c0a582ce8063003c01f81ba805700fc0074023901200ac4b1401382da00d4009824c8037018c250801b012a0ab200dc03509c210740188023168e126c270803b0e562e5431582890036028a01dc0310942080419d402380460c741a486f68047126c2508031000a128403d8022806300d40978062801b126c24a803b09420ab42bf813509ba271456a849d0b920bac10d82a9064e011438c80ff055e2d9c0188139001a01fa022c3e705ee059201dc32109420aa412f83e709420ab4154857f0936026c09a80bb04a2128415680250b79004e250807d055a0cb41938023008a00ec2e4801280770c9c02284a1065a008c190849509620f9402a805b00760d92022c4a1065a0c9c0118495008a15f430c8aed03550116193804509420cb40118321092a186402ac32702ba06b2022c4a1065a0c9c0118495008a02142aa85570c3206ac0d687fb00a90216250832d064e008c576861916cd01f6193872506ca1c942fd8321028e01142e480868027011423e84a1027a04cc00981fb00fa0a4402a403b802604da018c361013e021404781ef044500ae078800e802b00ec01880148037006c01540a38036045a050c01b01c5026e00d85b28127006c049409780360a82048c01b0611023e00d8606811b006c317406f80361bf2027c7bf09720702025ca8509e62a1a023c06301b500961b682c10aee009401a806f0a110096031804b0006102c1ab8411030e140c250849b000a0094190804705520752023c3e70aee006c12f80ff009e067414585330491009600184a1000a012c20583570a0615dc02382a9055a00d410d8ad5020e0092025c0350036012c5724075800e28da039c349137900fe01a803e80c700d4283405f806a2db202cc0350a11015e0028332806b002c01a85010992006c08b84ff04c6023201ac4c9099e006c0058091011e018c30181e507fa01cc02c848708ca) (ReplayFast.packedGroup 4 0x3c001800d0b6e005400e84f30a52000418780170162010c1ef803e802f1b1c00080990032001c3cb40018012001c00280130006003400a8529001e16dc27980f7002e06c400080b10056141439283630bb2168200bc007001e004c0048005000600342db84f3003a005407b85cd008e047405880430bb2005a006c4690019000e0018007000a003c00486c70036069c00e8327005e001c007805304ed007600a83348037001c009831d175a16dc0de84f3008d0016004800700260014195831f025a06c42db800f003600741688215005a08444d98025132100b648088e9004b0654308401d800e06cc481401b800e003c00d8211120223a40ec86108037003c46c89b302f22642004c5bf000e000c004832b064e03dc29481090e71004600e80110035000e003802501aa00b40128003008a0384003800f070a00e41728579082202da012c00301ce09340018007001601740098025030e24cc1fa820700d2252c39382b30af6013a012c00b0a09006e0058030802b002c009800f007600f400a8893136226fc01984f30156264401281b11606006c2424025937e002c0098037136100560058013001e00d4279803b004a00540c8804703ce012c2b18433046209ec106404b8016004c01bc4f3006d00f6199803b8016007c117800b003e)) (q (ReplayFast.packedGroup 2 0x1c0144005898610cc00283bd0e4a130c0e54005800e130c49386270092001400683c11106130c147800f004602bc1b383cc801b130c00386270092249c00280bd12aa22ac0078015008201d427981030085002628283c10865001619181a7051d000e013800108660edc29440018012001407b80070026) (q (ReplayFast.packedGroup 1 0x6000800700260c34001862707ea14ec28983c10019000e000830d000e02fc1ed8001000e007c1938aa6800300040018007002600240108004801b) (ReplayFast.packedGroup 0 0x70002002c013801101ad))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17915 : (runProg 6 (evenMask 217) (s17915,get4 s17915 0) p17915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h22 h26 h42 h58 h72 h76 h82 h86 h88 h90 h94 h100 h102 h104 h106 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u57 := (R u58 (R u42 (R u26 Z2975 26) 42) 58)
  have u60 := (R u58 (R u42 (R u26 Z2981 26) 42) 58)
  have u62 := (R u58 (R u42 (R u26 Z2984 26) 42) 58)
  have u50 := (R u58 (R u42 (R u26 Z2985 26) 42) 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6170 u82 82),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1079 22),(R (R Z7313 u88 88) u104 104),(R u22 Z1079 22),(R u22 Z1079 22)⟩,Z2348,Z3761⟩,⟨⟨(R u65 Z226 65),(R Z6731 u82 82),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1375,Z7650,Z1375,Z1375⟩,(R u113 Z2633 113),(R (R Z4644 u60 60) u124 124)⟩,⟨⟨(R Z562 u76 76),(R Z6950 u88 88),(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R (R Z1735 u36 36) u38 38) u50 50),Z2896,(R (R (R (R Z4903 u60 60) u62 62) u72 72) u124 124)⟩,⟨⟨(R u79 Z788 79),(R Z7154 u104 104),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2039,(R u127 Z3300 127),(R (R Z5504 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6220 u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1171,(R Z7409 u88 88),Z1171,Z1171⟩,(R u63 (R u15 Z2421 15) 63),Z3861⟩,⟨⟨(R u79 Z341 79),Z6767,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1408 26),(R Z7824 u104 104),(R u26 Z1408 26),(R u26 Z1408 26)⟩,(R u100 Z2692 100),(R (R Z4733 u72 72) u76 76)⟩,⟨⟨(R u79 Z657 79),Z6999,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u100 Z1852 100),(R u127 Z3061 127),(R Z5030 u76 76)⟩,⟨⟨Z952,(R Z7190 u82 82),Z952,Z952⟩,(R u58 (R u42 Z2139 42) 58),Z3434,(R (R Z5750 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6402,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1195 22),(R Z7507 u88 88),(R u22 Z1195 22),(R u22 Z1195 22)⟩,(R Z2505 u104 104),(R (R (R Z4114 u60 60) u76 76) u124 124)⟩,⟨⟨(R u65 Z434 65),Z6870,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u94 Z1530 94),Z2750,(R Z4781 u72 72)⟩,⟨⟨Z710,(R Z7049 u82 82),Z710,Z710⟩,(R u102 Z1900 102),(R u94 Z3212 94),Z5167⟩,⟨⟨Z979,(R (R Z7213 u82 82) u88 88),Z979,Z979⟩,(R u58 (R u42 Z2156 42) 58),Z3591,(R Z5962 u82 82)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6640 u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1290 26),(R (R Z7547 u88 88) u104 104),(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u113 Z2538 113),(R (R Z4364 u60 60) u124 124)⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R Z6912 u82 82),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,Z1606,(R u127 Z2840 127),(R Z4877 u72 72)⟩,⟨⟨(R u79 Z749 79),(R Z7091 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R u102 Z1973 102) u104 104),(R u127 Z3255 127),Z5288⟩,⟨⟨Z1016,(R Z7255 u82 82),Z1016,Z1016⟩,Z2249,Z3645,Z6110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6180 u82 82) u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u22 Z1086 22),Z7359,(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u102 Z2376 102),Z3765⟩,⟨⟨(R u65 Z238 65),Z6742,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1388,(R Z7670 u104 104),Z1388,Z1388⟩,Z2645,(R (R Z4688 u60 60) u124 124)⟩,⟨⟨Z585,(R Z6954 u88 88),Z585,Z585⟩,(R Z1786 u36 36),(R (R Z2909 u88 88) u104 104),(R (R (R Z4919 u60 60) u76 76) u124 124)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7159,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R (R Z2053 u36 36) u38 38),Z3320,Z5600⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6228 u82 82),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1179 u88 88),Z7486,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3881⟩,⟨⟨(R Z349 u72 72),(R Z6794 u88 88),(R Z349 u72 72),(R Z349 u72 72)⟩,(R (R (R Z1444 u76 76) u90 90) u124 124),(R u49 Z2712 49),(R (R Z4747 u72 72) u76 76)⟩,⟨⟨Z689,Z7023,Z689,Z689⟩,(R u100 Z1859 100),(R u63 Z3140 63),(R Z5044 u76 76)⟩,⟨⟨Z965,(R Z7199 u82 82),Z965,Z965⟩,(R u42 Z2143 42),Z3454,(R Z5834 u62 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6440,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1202,(R (R Z7524 u88 88) u104 104),Z1202,Z1202⟩,(R u113 Z2526 113),Z4174⟩,⟨⟨(R u65 Z446 65),Z6888,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u102 Z2782 102),(R Z4807 u72 72)⟩,⟨⟨Z715,Z7055,Z715,Z715⟩,(R u102 Z1955 102),(R u94 Z3219 94),Z5187⟩,⟨⟨Z983,(R Z7224 u82 82),Z983,Z983⟩,Z2223,Z3616,Z6030⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6664,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R Z7552 u88 88),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,(R u113 Z2570 113),(R (R Z4506 u60 60) u124 124)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z6918 u88 88),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,Z1631,(R u127 Z2849 127),(R (R (R Z4881 u60 60) u72 72) u124 124)⟩,⟨⟨(R u79 Z757 79),(R Z7100 u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,Z1978,(R u127 Z3260 127),Z5307⟩,⟨⟨(R Z1021 u88 88),(R Z7278 u82 82),(R Z1021 u88 88),(R Z1021 u88 88)⟩,Z2295,Z3663,Z6120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6194 u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1095 22),(R Z7399 u88 88),(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u102 Z2388 102),Z3795⟩,⟨⟨(R u22 Z261 22),(R Z6749 u82 82),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1393,Z7685,Z1393,Z1393⟩,(R (R (R Z2671 u36 36) u50 50) u60 60),(R (R Z4716 u60 60) u124 124)⟩,⟨⟨(R u15 Z621 15),Z6972,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u100 Z1797 100),(R u113 Z2953 113),(R Z4963 u76 76)⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R (R Z7174 u82 82) u88 88),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,Z2125,Z3357,(R (R Z5650 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6298,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1184 22),(R Z7496 u88 88),(R u22 Z1184 22),(R u22 Z1184 22)⟩,Z2477,(R Z4034 u72 72)⟩,⟨⟨Z366,(R Z6803 u88 88),Z366,Z366⟩,(R Z1471 u30 30),(R u113 Z2731 113),(R Z4760 u72 72)⟩,⟨⟨(R Z695 u30 30),(R Z7038 u82 82),(R Z695 u30 30),(R Z695 u30 30)⟩,(R (R u100 Z1866 100) u104 104),(R u127 Z3154 127),(R Z5051 u76 76)⟩,⟨⟨Z970,(R (R Z7205 u82 82) u88 88),Z970,Z970⟩,(R u42 Z2147 42),Z3510,(R (R Z5860 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6580,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1274,(R Z7528 u88 88),Z1274,Z1274⟩,(R u113 Z2530 113),Z4222⟩,⟨⟨(R u65 Z452 65),Z6896,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u63 (R u15 Z1563 15) 63),(R u102 Z2793 102),(R Z4835 u72 72)⟩,⟨⟨(R u15 Z732 15),(R Z7082 u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u102 Z1959 102),(R u63 Z3247 63),Z5219⟩,⟨⟨Z987,(R (R Z7231 u82 82) u104 104),Z987,Z987⟩,Z2236,Z3620,Z6080⟩⟩,⟨⟨⟨(R u100 Z177 100),Z6692,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R Z7559 u88 88),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,(R u49 Z2597 49),Z4538⟩,⟨⟨(R u15 Z518 15),Z6934,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u49 (R u1 Z1669 1) 49),Z2859,(R Z4894 u72 72)⟩,⟨⟨(R u15 Z762 15),(R Z7111 u104 104),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2019,(R u63 Z3272 63),(R Z5311 u62 62)⟩,⟨⟨Z1063,(R Z7284 u82 82),Z1063,Z1063⟩,Z2326,Z3689,Z6140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6210 u82 82),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1150,(R (R Z7404 u88 88) u104 104),Z1150,Z1150⟩,(R Z2397 u106 106),Z3830⟩,⟨⟨Z300,(R Z6754 u82 82),Z300,Z300⟩,⟨(R u26 Z1397 26),Z7755,(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u100 Z2683 100),(R Z4726 u62 62)⟩,⟨⟨(R u79 Z646 79),Z6977,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1817,(R Z2961 u122 122),(R (R (R Z5000 u60 60) u76 76) u124 124)⟩,⟨⟨Z948,(R Z7183 u82 82),Z948,Z948⟩,(R Z2134 u106 106),Z3394,(R (R Z5730 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6374 u88 88) u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1191,(R Z7503 u88 88),Z1191,Z1191⟩,(R Z2501 u104 104),(R Z4078 u76 76)⟩,⟨⟨Z375,Z6827,Z375,Z375⟩,(R u94 Z1481 94),(R u113 Z2739 113),(R Z4769 u72 72)⟩,⟨⟨(R u94 Z705 94),(R Z7044 u82 82),(R u94 Z705 94),(R u94 Z705 94)⟩,Z1871,(R u127 Z3165 127),(R (R (R (R Z5056 u60 60) u62 62) u76 76) u124 124)⟩,⟨⟨Z974,(R (R Z7209 u82 82) u88 88),Z974,Z974⟩,(R u42 Z2151 42),Z3542,(R (R Z5869 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6612,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1283 u90 90),(R Z7535 u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2534 113),(R (R Z4246 u60 60) u124 124)⟩,⟨⟨(R u26 Z471 26),(R (R Z6903 u82 82) u88 88),(R u26 Z471 26),(R u26 Z471 26)⟩,(R u127 (R u79 Z1589 79) 127),(R u63 Z2814 63),(R Z4855 u72 72)⟩,⟨⟨(R u79 Z744 79),(R Z7087 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u102 Z1969 102),(R u127 Z3251 127),(R (R Z5256 u60 60) u124 124)⟩,⟨⟨Z996,(R Z7251 u82 82),Z996,Z996⟩,Z2241,Z3639,(R Z6102 u82 82)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6719,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1366,(R Z7571 u104 104),Z1366,Z1366⟩,(R u113 Z2622 113),(R Z4550 u62 62)⟩,⟨⟨(R u79 Z551 79),Z6944,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u113 (R u65 Z1701 65) 113),Z2878,(R (R (R Z4899 u60 60) u72 72) u124 124)⟩,⟨⟨(R u15 Z766 15),Z7131,(R u15 Z766 15),(R u15 Z766 15)⟩,(R Z2027 u104 104),(R u127 Z3293 127),(R (R Z5462 u60 60) u124 124)⟩,⟨⟨(R Z1072 u86 86),(R Z7293 u88 88),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2343,Z3733,Z6152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6174 u82 82),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1080 22),(R Z7315 u88 88),(R u22 Z1080 22),(R u22 Z1080 22)⟩,(R u42 Z2349 42),Z3762⟩,⟨⟨(R u65 Z232 65),(R Z6734 u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1376,Z7658,Z1376,Z1376⟩,(R u113 Z2634 113),(R Z4646 u62 62)⟩,⟨⟨Z579,(R Z6951 u88 88),Z579,Z579⟩,(R u102 (R u100 Z1750 100) 102),(R Z2906 u104 104),(R Z4913 u76 76)⟩,⟨⟨(R u79 Z794 79),(R Z7155 u104 104),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2040,(R Z3316 u124 124),(R (R Z5506 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6222 u82 82),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1174,Z7451,Z1174,Z1174⟩,(R u127 (R u79 Z2437 79) 127),Z3866⟩,⟨⟨(R u79 Z343 79),Z6776,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1425,(R Z7825 u104 104),Z1425,Z1425⟩,(R Z2695 u124 124),(R (R Z4734 u72 72) u76 76)⟩,⟨⟨(R u79 Z659 79),(R Z7017 u104 104),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u100 Z1853 100),(R u127 Z3062 127),(R (R (R Z5034 u60 60) u76 76) u124 124)⟩,⟨⟨Z960,(R Z7192 u82 82),Z960,Z960⟩,(R u42 Z2140 42),Z3437,(R Z5751 u62 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6430,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1196 22),(R Z7509 u88 88),(R u22 Z1196 22),(R u22 Z1196 22)⟩,(R u49 Z2514 49),(R (R (R Z4116 u60 60) u76 76) u124 124)⟩,⟨⟨(R u65 Z437 65),Z6876,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 Z1536 94),Z2753,(R (R (R Z4782 u60 60) u72 72) u124 124)⟩,⟨⟨(R u94 Z711 94),(R Z7050 u82 82),(R u94 Z711 94),(R u94 Z711 94)⟩,(R u102 Z1901 102),(R u94 Z3213 94),Z5168⟩,⟨⟨Z980,(R Z7218 u82 82),Z980,Z980⟩,Z2189,Z3613,Z6008⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6644 u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1291 26),(R (R Z7548 u88 88) u104 104),(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R u113 Z2539 113),(R (R Z4462 u60 60) u124 124)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6913 u82 82),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R Z1627 u30 30),(R u127 Z2841 127),(R Z4878 u72 72)⟩,⟨⟨(R u79 Z751 79),(R Z7092 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R u102 Z1974 102) u104 104),(R u127 Z3256 127),Z5289⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z7267 u82 82),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,(R u42 Z2255 42),Z3649,(R Z6114 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6182 u82 82),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1088 22),(R Z7380 u104 104),(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R u102 Z2382 102),Z3767⟩,⟨⟨(R u65 Z239 65),Z6744,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1389,(R Z7671 u104 104),Z1389,Z1389⟩,Z2647,(R (R Z4704 u60 60) u124 124)⟩,⟨⟨Z586,(R Z6955 u88 88),Z586,Z586⟩,(R Z1788 u36 36),(R (R Z2910 u88 88) u104 104),(R Z4934 u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7163,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R (R Z2056 u36 36) u38 38),Z3321,Z5605⟩⟩,⟨⟨⟨Z35,Z6242,Z35,Z35⟩,⟨(R Z1180 u88 88),(R Z7489 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2454,Z3886⟩,⟨⟨Z356,(R Z6796 u88 88),Z356,Z356⟩,(R (R Z1445 u76 76) u124 124),(R u49 Z2717 49),(R (R Z4748 u72 72) u76 76)⟩,⟨⟨(R Z692 u30 30),Z7029,(R Z692 u30 30),(R Z692 u30 30)⟩,(R u100 Z1860 100),(R u127 Z3151 127),(R (R (R Z5045 u60 60) u76 76) u124 124)⟩,⟨⟨Z966,(R Z7200 u82 82),Z966,Z966⟩,(R u58 (R u42 Z2144 42) 58),Z3460,(R (R Z5835 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z6548,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1235,(R Z7525 u88 88),Z1235,Z1235⟩,(R u113 Z2527 113),(R (R Z4182 u60 60) u124 124)⟩,⟨⟨(R u65 Z447 65),Z6889,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u94 (R Z1550 u86 86) 94),(R u102 Z2787 102),(R Z4810 u72 72)⟩,⟨⟨(R u94 Z716 94),(R Z7068 u88 88),(R u94 Z716 94),(R u94 Z716 94)⟩,(R u102 Z1956 102),(R u94 Z3223 94),(R Z5189 u62 62)⟩,⟨⟨Z984,(R Z7228 u82 82),Z984,Z984⟩,Z2224,Z3617,Z6032⟩⟩,⟨⟨⟨(R Z165 u36 36),Z6676,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u58 (R u26 Z1298 26) 58),(R Z7553 u88 88),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,(R u113 Z2573 113),Z4522⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z6920,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,(R u94 Z1644 94),(R u127 Z2850 127),(R (R Z4882 u62 62) u72 72)⟩,⟨⟨(R u15 Z759 15),Z7102,(R u15 Z759 15),(R u15 Z759 15)⟩,Z1999,(R u127 Z3261 127),(R (R Z5308 u60 60) u124 124)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z7279 u82 82),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,Z2300,Z3665,Z6122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6198 u82 82),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z7401 u88 88),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,(R u102 Z2389 102),Z3799⟩,⟨⟨(R u102 Z282 102),(R (R Z6750 u82 82) u88 88),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1394,(R Z7751 u104 104),Z1394,Z1394⟩,(R (R (R Z2673 u36 36) u50 50) u60 60),(R Z4718 u62 62)⟩,⟨⟨(R u15 Z622 15),Z6974,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u100 Z1798 100),(R u113 Z2955 113),(R (R (R Z4964 u60 60) u76 76) u124 124)⟩,⟨⟨Z917,(R Z7176 u82 82),Z917,Z917⟩,(R Z2130 u106 106),Z3359,(R (R Z5703 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6336,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1185 22),(R Z7497 u88 88),(R u22 Z1185 22),(R u22 Z1185 22)⟩,Z2478,(R Z4038 u72 72)⟩,⟨⟨Z369,(R Z6804 u88 88),Z369,Z369⟩,(R u94 Z1478 94),(R u113 Z2732 113),(R Z4764 u72 72)⟩,⟨⟨Z702,(R (R Z7039 u82 82) u88 88),Z702,Z702⟩,(R (R u100 Z1867 100) u104 104),(R u127 Z3162 127),(R (R (R Z5052 u60 60) u76 76) u124 124)⟩,⟨⟨Z971,(R (R Z7206 u82 82) u88 88),Z971,Z971⟩,(R u58 (R u42 Z2148 42) 58),Z3528,(R (R Z5864 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6588,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1277,(R Z7529 u88 88),Z1277,Z1277⟩,(R u113 Z2531 113),Z4224⟩,⟨⟨Z455,Z6897,Z455,Z455⟩,(R u63 (R u15 Z1569 15) 63),(R u102 Z2796 102),(R (R (R Z4836 u60 60) u72 72) u124 124)⟩,⟨⟨(R u15 Z741 15),(R Z7083 u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u102 Z1960 102),(R u127 Z3248 127),(R (R Z5220 u60 60) u124 124)⟩,⟨⟨Z988,(R Z7233 u82 82),Z988,Z988⟩,Z2237,Z3632,Z6084⟩⟩,⟨⟨⟨(R u100 Z183 100),Z6696,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u58 (R u26 Z1308 26) 58),(R Z7561 u88 88),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,(R u49 Z2598 49),Z4542⟩,⟨⟨(R u15 Z519 15),Z6936,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u49 (R u1 Z1675 1) 49),Z2871,(R (R (R Z4896 u60 60) u72 72) u124 124)⟩,⟨⟨(R u15 Z763 15),Z7114,(R u15 Z763 15),(R u15 Z763 15)⟩,Z2022,(R u63 Z3273 63),(R (R (R Z5312 u60 60) u62 62) u124 124)⟩,⟨⟨Z1064,(R Z7285 u82 82),Z1064,Z1064⟩,Z2327,Z3690,(R Z6144 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6214 u82 82),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1153,(R Z7406 u88 88),Z1153,Z1153⟩,(R u63 (R u15 Z2411 15) 63),Z3831⟩,⟨⟨(R u15 Z308 15),(R Z6759 u82 82),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1400,Z7759,Z1400,Z1400⟩,(R u100 Z2685 100),(R Z4728 u62 62)⟩,⟨⟨(R u79 Z647 79),Z6978,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u100 Z1846 100),(R u63 Z3037 63),(R Z5008 u76 76)⟩,⟨⟨Z949,(R Z7185 u82 82),Z949,Z949⟩,Z2135,Z3395,Z5740⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6388 u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1192,(R Z7504 u88 88),Z1192,Z1192⟩,(R Z2502 u104 104),(R Z4090 u76 76)⟩,⟨⟨Z377,Z6842,Z377,Z377⟩,(R u94 Z1482 94),(R u113 Z2743 113),(R Z4773 u72 72)⟩,⟨⟨(R u94 Z707 94),(R (R Z7046 u82 82) u104 104),(R u94 Z707 94),(R u94 Z707 94)⟩,(R Z1893 u38 38),(R u127 Z3166 127),Z5070⟩,⟨⟨Z975,(R (R Z7210 u82 82) u88 88),Z975,Z975⟩,(R u58 (R u42 Z2152 42) 58),Z3564,(R Z5870 u62 62)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1285 u90 90),(R Z7541 u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2535 113),(R (R Z4248 u60 60) u124 124)⟩,⟨⟨(R u42 Z472 42),(R Z6905 u82 82),(R u42 Z472 42),(R u42 Z472 42)⟩,(R u127 (R u79 Z1595 79) 127),(R u63 Z2815 63),(R Z4856 u72 72)⟩,⟨⟨(R u79 Z745 79),(R (R Z7088 u88 88) u104 104),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u102 Z1970 102),(R u127 Z3252 127),Z5265⟩,⟨⟨Z1004,(R Z7252 u82 82),Z1004,Z1004⟩,Z2242,Z3641,(R Z6104 u82 82)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6721,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1369,Z7573,Z1369,Z1369⟩,(R u113 Z2623 113),Z4634⟩,⟨⟨(R u79 Z555 79),(R Z6946 u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u113 (R u65 Z1704 65) 113),Z2883,(R (R Z4900 u62 62) u72 72)⟩,⟨⟨(R u15 Z767 15),Z7132,(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2028 u104 104),(R u127 Z3294 127),(R Z5463 u62 62)⟩,⟨⟨(R Z1074 u86 86),(R Z7307 u88 88),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2344,Z3756,Z6156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6176 u82 82),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u22 Z1082 22),(R Z7317 u88 88),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u42 Z2355 42),Z3763⟩,⟨⟨(R u65 Z233 65),Z6735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1381,Z7664,Z1381,Z1381⟩,(R u113 Z2635 113),Z4682⟩,⟨⟨Z580,(R (R Z6952 u88 88) u104 104),Z580,Z580⟩,(R u102 (R u100 Z1751 100) 102),(R Z2907 u88 88),(R Z4917 u76 76)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z7156 u104 104),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,Z2050,Z3318,(R Z5507 u62 62)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6224 u82 82),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1176 u88 88),(R Z7472 u104 104),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3868⟩,⟨⟨(R u79 Z344 79),(R Z6779 u88 88),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1442 u90 90) u124 124),Z7833,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,(R u49 Z2706 49),(R (R Z4736 u72 72) u76 76)⟩,⟨⟨(R u79 Z660 79),(R Z7018 u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u100 Z1854 100),(R u127 Z3063 127),(R (R Z5035 u62 62) u76 76)⟩,⟨⟨Z961,(R (R Z7195 u82 82) u104 104),Z961,Z961⟩,(R u42 Z2141 42),Z3451,Z5828⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6432,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1197 22),(R Z7510 u88 88),(R u22 Z1197 22),(R u22 Z1197 22)⟩,(R (R (R u49 Z2524 49) u50 50) u57 57),Z4146⟩,⟨⟨(R u65 Z440 65),(R Z6884 u82 82),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 Z1542 94),(R (R (R Z2774 u38 38) u50 50) u62 62),(R (R Z4783 u62 62) u72 72)⟩,⟨⟨(R u94 Z713 94),(R Z7051 u82 82),(R u94 Z713 94),(R u94 Z713 94)⟩,(R u102 Z1906 102),Z3217,Z5169⟩,⟨⟨Z981,(R (R Z7220 u82 82) u104 104),Z981,Z981⟩,Z2217,Z3614,Z6016⟩⟩,⟨⟨⟨Z141,Z6656,Z141,Z141⟩,⟨(R u58 (R u26 Z1292 26) 58),(R (R Z7549 u88 88) u104 104),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,(R u113 Z2540 113),(R (R Z4464 u60 60) u124 124)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6914 u82 82),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R Z1629 u30 30),(R u127 Z2846 127),(R Z4879 u72 72)⟩,⟨⟨(R u79 Z752 79),(R Z7093 u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,(R (R u102 Z1976 102) u104 104),(R u127 Z3257 127),(R (R Z5290 u60 60) u124 124)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z7275 u82 82) u104 104),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,(R u100 Z2273 100),Z3651,(R Z6116 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6184 u82 82),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1089 22),Z7389,(R u22 Z1089 22),(R u22 Z1089 22)⟩,(R u102 Z2383 102),Z3793⟩,⟨⟨Z244,Z6746,Z244,Z244⟩,⟨Z1390,Z7674,Z1390,Z1390⟩,(R (R (R Z2668 u36 36) u50 50) u60 60),Z4710⟩,⟨⟨Z588,(R Z6956 u88 88),Z588,Z588⟩,(R Z1789 u36 36),(R (R Z2911 u88 88) u104 104),(R (R (R Z4935 u60 60) u76 76) u124 124)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7165,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u42 Z2084 42),Z3351,(R (R Z5606 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6294 u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,(R Z7491 u88 88),Z1181,Z1181⟩,Z2465,(R Z4006 u72 72)⟩,⟨⟨Z359,(R Z6801 u88 88),Z359,Z359⟩,(R (R (R Z1446 u76 76) u90 90) u124 124),(R u49 Z2719 49),(R (R (R (R Z4749 u60 60) u72 72) u76 76) u124 124)⟩,⟨⟨Z693,Z7034,Z693,Z693⟩,(R u100 Z1864 100),(R u127 Z3152 127),(R (R (R Z5049 u60 60) u76 76) u124 124)⟩,⟨⟨Z967,(R (R Z7202 u82 82) u88 88),Z967,Z967⟩,(R u42 Z2145 42),Z3463,(R Z5836 u62 62)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6556,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1236 26),(R Z7526 u88 88),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u113 Z2528 113),(R (R Z4184 u60 60) u124 124)⟩,⟨⟨(R u65 Z449 65),(R Z6894 u104 104),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u94 (R (R Z1551 u86 86) u90 90) 94),Z2790,(R (R (R Z4811 u60 60) u72 72) u124 124)⟩,⟨⟨(R u94 Z717 94),Z7069,(R u94 Z717 94),(R u94 Z717 94)⟩,(R u102 Z1957 102),(R Z3224 u122 122),(R (R Z5190 u60 60) u124 124)⟩,⟨⟨Z985,(R Z7229 u82 82),Z985,Z985⟩,Z2225,Z3618,(R Z6034 u82 82)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z6680,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u26 Z1302 26),(R Z7557 u88 88),(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R (R Z2593 u82 82) u122 122),Z4530⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z6930,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,(R u94 Z1645 94),(R u127 Z2852 127),(R Z4891 u72 72)⟩,⟨⟨(R u15 Z760 15),Z7104,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2001,(R u127 Z3263 127),(R Z5309 u62 62)⟩,⟨⟨Z1023,(R Z7281 u82 82),Z1023,Z1023⟩,Z2318,Z3680,Z6132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6202 u82 82),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R Z7402 u88 88),Z1129,Z1129⟩,Z2390,Z3813⟩,⟨⟨(R u102 Z291 102),(R Z6751 u82 82),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1395 26),(R Z7752 u104 104),(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u100 Z2679 100),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R u15 Z634 15),(R Z6975 u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u100 Z1799 100),(R u113 Z2956 113),(R Z4988 u76 76)⟩,⟨⟨Z940,(R Z7178 u82 82),Z940,Z940⟩,(R Z2131 u106 106),Z3392,(R (R Z5705 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6350 u88 88),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1186 22),(R Z7499 u88 88),(R u22 Z1186 22),(R u22 Z1186 22)⟩,Z2479,(R (R (R Z4042 u60 60) u72 72) u124 124)⟩,⟨⟨Z372,(R Z6822 u104 104),Z372,Z372⟩,(R u94 Z1479 94),(R u113 Z2733 113),(R Z4765 u72 72)⟩,⟨⟨(R u94 Z703 94),(R Z7041 u82 82),(R u94 Z703 94),(R u94 Z703 94)⟩,(R (R u100 Z1869 100) u104 104),(R u127 Z3163 127),(R (R Z5053 u62 62) u76 76)⟩,⟨⟨Z972,(R (R Z7207 u82 82) u88 88),Z972,Z972⟩,(R u42 Z2149 42),Z3536,(R Z5865 u62 62)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6592,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1280,(R (R Z7532 u88 88) u104 104),Z1280,Z1280⟩,(R u113 Z2532 113),Z4238⟩,⟨⟨Z459,Z6899,Z459,Z459⟩,(R u63 (R u15 Z1572 15) 63),(R Z2801 u86 86),(R (R (R Z4847 u60 60) u72 72) u124 124)⟩,⟨⟨(R u79 Z742 79),(R Z7085 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u102 Z1967 102),(R u127 Z3249 127),(R (R Z5245 u60 60) u124 124)⟩,⟨⟨Z989,(R Z7235 u82 82),Z989,Z989⟩,Z2238,Z3633,Z6088⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z6704,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R u26 Z1309 26) u30 30),(R Z7562 u88 88),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,(R u49 Z2610 49),(R (R Z4546 u60 60) u124 124)⟩,⟨⟨(R u15 Z531 15),(R Z6939 u104 104),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u49 (R u1 Z1678 1) 49),Z2872,(R (R Z4897 u62 62) u72 72)⟩,⟨⟨(R u15 Z764 15),Z7116,(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2024 u104 104),(R u63 Z3274 63),Z5458⟩,⟨⟨(R Z1070 u86 86),(R Z7288 u82 82),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2330,Z3691,Z6148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6216 u82 82),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R Z7407 u88 88),Z1167,Z1167⟩,(R u63 (R u15 Z2417 15) 63),Z3832⟩,⟨⟨(R u15 Z309 15),(R Z6761 u82 82),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1405 26),Z7766,(R u26 Z1405 26),(R u26 Z1405 26)⟩,Z2686,(R (R (R Z4730 u60 60) u62 62) u124 124)⟩,⟨⟨(R u79 Z648 79),Z6979,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u100 Z1847 100),(R u127 Z3056 127),(R Z5009 u76 76)⟩,⟨⟨Z950,(R Z7186 u82 82),Z950,Z950⟩,(R u42 Z2137 42),Z3397,Z5747⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6394 u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1193 22),(R (R Z7505 u88 88) u104 104),(R u22 Z1193 22),(R u22 Z1193 22)⟩,Z2503,(R Z4106 u76 76)⟩,⟨⟨Z378,(R Z6864 u104 104),Z378,Z378⟩,Z1499,(R u113 Z2744 113),(R Z4776 u72 72)⟩,⟨⟨Z708,(R Z7047 u82 82),Z708,Z708⟩,(R Z1894 u38 38),Z3175,(R (R Z5071 u60 60) u124 124)⟩,⟨⟨Z976,(R (R Z7211 u82 82) u88 88),Z976,Z976⟩,(R u58 (R u42 Z2153 42) 58),Z3579,(R (R (R Z5872 u60 60) u62 62) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1286 u90 90),(R Z7542 u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2536 113),(R Z4252 u62 62)⟩,⟨⟨(R u42 Z474 42),(R Z6907 u82 82),(R u42 Z474 42),(R u42 Z474 42)⟩,(R u127 (R u79 Z1598 79) 127),(R u127 Z2834 127),(R (R (R Z4857 u60 60) u72 72) u124 124)⟩,⟨⟨(R u79 Z747 79),(R Z7089 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R u102 Z1971 102) u104 104),(R u127 Z3253 127),(R (R Z5266 u60 60) u124 124)⟩,⟨⟨Z1005,(R Z7253 u82 82),Z1005,Z1005⟩,(R u42 Z2243 42),Z3642,Z6106⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6726,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,Z7646,Z1370,Z1370⟩,(R u113 Z2624 113),Z4638⟩,⟨⟨(R u79 Z556 79),(R Z6947 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u113 (R u65 Z1705 65) 113),Z2884,(R (R (R Z4901 u60 60) u72 72) u124 124)⟩,⟨⟨(R u15 Z768 15),Z7133,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2029,(R u127 Z3298 127),Z5485⟩,⟨⟨Z1075,(R Z7308 u88 88),Z1075,Z1075⟩,Z2345,Z3759,Z6160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6178 u82 82) u88 88),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1083 22),Z7340,(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R u42 Z2361 42),Z3764⟩,⟨⟨(R u65 Z237 65),Z6738,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1387,Z7665,Z1387,Z1387⟩,(R u113 Z2636 113),(R (R Z4686 u60 60) u124 124)⟩,⟨⟨Z581,(R Z6953 u88 88),Z581,Z581⟩,Z1765,(R (R Z2908 u88 88) u104 104),(R Z4918 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7158,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R Z2051 u36 36) u38 38),Z3319,(R (R (R Z5508 u60 60) u62 62) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6226 u82 82),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1177 u88 88),Z7481,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3875⟩,⟨⟨(R u79 Z346 79),(R Z6793 u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z7846,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,(R u49 Z2707 49),(R (R Z4740 u72 72) u76 76)⟩,⟨⟨Z671,(R Z7020 u104 104),Z671,Z671⟩,(R u100 Z1858 100),(R Z3068 u124 124),(R Z5043 u76 76)⟩,⟨⟨Z964,(R Z7197 u82 82),Z964,Z964⟩,(R u58 (R u42 Z2142 42) 58),Z3452,(R (R Z5833 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6436,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1198 22),(R Z7522 u88 88),(R u22 Z1198 22),(R u22 Z1198 22)⟩,(R u113 Z2525 113),Z4158⟩,⟨⟨(R u65 Z441 65),(R Z6887 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u94 (R (R Z1547 u86 86) u90 90) 94),Z2781,(R Z4802 u72 72)⟩,⟨⟨(R u94 Z714 94),(R Z7054 u88 88),(R u94 Z714 94),(R u94 Z714 94)⟩,Z1923,(R u94 Z3218 94),(R Z5186 u62 62)⟩,⟨⟨Z982,(R Z7222 u82 82),Z982,Z982⟩,Z2218,Z3615,Z6020⟩⟩,⟨⟨⟨Z158,Z6660,Z158,Z158⟩,⟨(R u26 Z1296 26),(R (R Z7550 u88 88) u104 104),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u113 Z2568 113),Z4482⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z6915 u82 82),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,(R Z1630 u30 30),(R u127 Z2847 127),(R Z4880 u72 72)⟩,⟨⟨(R u79 Z754 79),Z7098,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1977,(R u127 Z3259 127),(R (R Z5301 u60 60) u124 124)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z7276 u82 82) u104 104),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R (R (R Z2291 u76 76) u106 106) u124 124),Z3661,Z6118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6186 u82 82),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1092 22),(R Z7398 u88 88),(R u22 Z1092 22),(R u22 Z1092 22)⟩,Z2384,Z3794⟩,⟨⟨Z247,(R Z6748 u82 82),Z247,Z247⟩,⟨Z1392,Z7680,Z1392,Z1392⟩,(R (R Z2670 u36 36) u50 50),(R (R Z4714 u60 60) u124 124)⟩,⟨⟨Z590,(R Z6957 u88 88),Z590,Z590⟩,(R u100 Z1796 100),(R u113 Z2952 113),(R Z4955 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7170,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2121,Z3352,(R (R Z5630 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6296 u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1183 22),(R (R Z7494 u88 88) u104 104),(R u22 Z1183 22),(R u22 Z1183 22)⟩,Z2476,(R Z4018 u72 72)⟩,⟨⟨Z365,(R Z6802 u88 88),Z365,Z365⟩,(R Z1470 u30 30),(R u113 Z2727 113),(R (R (R Z4750 u62 62) u72 72) u76 76)⟩,⟨⟨(R Z694 u30 30),(R Z7037 u82 82),(R Z694 u30 30),(R Z694 u30 30)⟩,(R (R u100 Z1865 100) u104 104),(R u127 Z3153 127),(R (R Z5050 u62 62) u76 76)⟩,⟨⟨Z969,(R (R Z7203 u82 82) u88 88),Z969,Z969⟩,(R u58 (R u42 Z2146 42) 58),Z3498,(R (R Z5858 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6560,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1273,(R Z7527 u88 88),Z1273,Z1273⟩,(R u113 Z2529 113),(R Z4188 u62 62)⟩,⟨⟨(R u65 Z450 65),Z6895,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u102 Z2791 102),(R (R Z4812 u62 62) u72 72)⟩,⟨⟨Z719,Z7080,Z719,Z719⟩,(R u102 Z1958 102),(R u63 Z3232 63),Z5211⟩,⟨⟨Z986,(R Z7230 u82 82),Z986,Z986⟩,Z2229,Z3619,(R Z6046 u88 88)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z6684,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R Z7558 u88 88),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,Z2594,Z4534⟩,⟨⟨Z512,(R Z6932 u88 88),Z512,Z512⟩,(R Z1657 u88 88),Z2855,(R (R (R Z4892 u60 60) u72 72) u124 124)⟩,⟨⟨(R u15 Z761 15),Z7108,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2015,Z3264,(R (R Z5310 u60 60) u124 124)⟩,⟨⟨(R u22 Z1025 22),(R Z7283 u82 82),(R u22 Z1025 22),(R u22 Z1025 22)⟩,Z2319,Z3686,Z6136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6206 u82 82) u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1130,(R Z7403 u88 88),Z1130,Z1130⟩,(R u102 Z2394 102),Z3829⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z6752 u82 82),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u26 Z1396 26),Z7754,(R u26 Z1396 26),(R u26 Z1396 26)⟩,Z2680,(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R u79 Z645 79),Z6976,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u100 Z1800 100),(R u113 Z2958 113),(R (R (R Z4989 u60 60) u76 76) u124 124)⟩,⟨⟨Z941,(R (R Z7181 u82 82) u104 104),Z941,Z941⟩,(R Z2133 u106 106),Z3393,Z5729⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6354 u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1190,(R Z7502 u88 88),Z1190,Z1190⟩,Z2493,(R (R (R Z4044 u60 60) u72 72) u124 124)⟩,⟨⟨Z374,Z6826,Z374,Z374⟩,(R u94 Z1480 94),(R u113 Z2738 113),(R (R (R Z4766 u60 60) u72 72) u124 124)⟩,⟨⟨Z704,(R Z7043 u82 82),Z704,Z704⟩,(R (R u100 Z1870 100) u104 104),(R u127 Z3164 127),(R (R (R Z5054 u60 60) u76 76) u124 124)⟩,⟨⟨Z973,(R (R (R Z7208 u82 82) u88 88) u104 104),Z973,Z973⟩,(R u58 (R u42 Z2150 42) 58),Z3538,(R (R Z5866 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6608,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1282 u90 90),(R Z7534 u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 Z2533 113),Z4240⟩,⟨⟨(R u42 Z463 42),(R Z6902 u82 82),(R u42 Z463 42),(R u42 Z463 42)⟩,(R u63 (R u15 Z1573 15) 63),Z2806,(R Z4853 u72 72)⟩,⟨⟨(R u79 Z743 79),(R Z7086 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u102 Z1968 102),(R u127 Z3250 127),Z5255⟩,⟨⟨Z990,(R Z7236 u82 82),Z990,Z990⟩,Z2240,Z3635,Z6092⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6717 u88 88),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R Z7564 u88 88),Z1341,Z1341⟩,(R u113 Z2621 113),(R (R Z4548 u60 60) u124 124)⟩,⟨⟨(R u79 Z550 79),Z6941,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u113 (R u65 Z1695 65) 113),Z2875,(R Z4898 u72 72)⟩,⟨⟨(R u15 Z765 15),Z7128,(R u15 Z765 15),(R u15 Z765 15)⟩,(R Z2025 u104 104),(R u127 Z3292 127),Z5461⟩,⟨⟨(R Z1071 u86 86),(R Z7290 u82 82),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2342,Z3694,Z6150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6218 u82 82),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1168,(R Z7408 u88 88),Z1168,Z1168⟩,(R u63 (R u15 Z2420 15) 63),Z3854⟩,⟨⟨(R u79 Z340 79),(R Z6765 u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1406 26),(R Z7819 u104 104),(R u26 Z1406 26),(R u26 Z1406 26)⟩,(R u100 Z2689 100),(R (R (R Z4732 u60 60) u62 62) u124 124)⟩,⟨⟨(R u79 Z656 79),Z6980,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u100 Z1848 100),(R u127 Z3057 127),(R (R (R Z5010 u60 60) u76 76) u124 124)⟩,⟨⟨Z951,(R (R Z7188 u82 82) u88 88),Z951,Z951⟩,(R u42 Z2138 42),Z3433,(R (R Z5748 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6396 u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1194 22),(R Z7506 u88 88),(R u22 Z1194 22),(R u22 Z1194 22)⟩,(R Z2504 u104 104),(R Z4110 u76 76)⟩,⟨⟨Z406,(R Z6865 u104 104),Z406,Z406⟩,(R u94 Z1529 94),(R u113 Z2745 113),(R Z4780 u72 72)⟩,⟨⟨(R u94 Z709 94),(R Z7048 u82 82),(R u94 Z709 94),(R u94 Z709 94)⟩,(R u102 Z1899 102),Z3211,(R Z5072 u62 62)⟩,⟨⟨Z977,(R (R Z7212 u82 82) u88 88),Z977,Z977⟩,(R u58 (R u42 Z2155 42) 58),Z3589,Z5960⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6632 u104 104),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1287,(R (R Z7546 u88 88) u104 104),Z1287,Z1287⟩,(R u113 Z2537 113),(R (R Z4362 u60 60) u124 124)⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R (R Z6910 u82 82) u104 104),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,(R u127 (R u79 Z1599 79) 127),(R u127 Z2837 127),(R (R Z4858 u62 62) u72 72)⟩,⟨⟨(R u79 Z748 79),(R Z7090 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R u102 Z1972 102) u104 104),(R u127 Z3254 127),(R Z5267 u62 62)⟩,⟨⟨Z1006,(R Z7254 u82 82),Z1006,Z1006⟩,(R u42 Z2246 42),Z3644,Z6108⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6727,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,Z7648,Z1371,Z1371⟩,(R u113 Z2632 113),(R (R Z4642 u60 60) u124 124)⟩,⟨⟨(R u79 Z557 79),(R Z6949 u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1712,Z2886,(R (R Z4902 u62 62) u72 72)⟩,⟨⟨(R u79 Z787 79),(R Z7152 u104 104),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2038,(R u127 Z3299 127),Z5496⟩,⟨⟨(R u22 Z1077 22),(R Z7310 u88 88),(R u22 Z1077 22),(R u22 Z1077 22)⟩,Z2347,Z3760,Z6164⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17915 ok17915)
