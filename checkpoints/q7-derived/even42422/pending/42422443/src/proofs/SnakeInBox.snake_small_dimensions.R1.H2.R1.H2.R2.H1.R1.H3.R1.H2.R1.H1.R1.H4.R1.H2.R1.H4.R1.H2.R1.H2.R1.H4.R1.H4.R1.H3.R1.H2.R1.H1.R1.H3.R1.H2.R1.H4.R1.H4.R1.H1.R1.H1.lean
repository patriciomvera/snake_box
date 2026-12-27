import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s35316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 990902974870536248) (lf 57349)) (node (lf 1319067) (lf 8855121781696298680336) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 9150593961442522431532) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 882782497342423052) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10268778631) (lf 3473785) (lf 8707854110164899299410) (lf 10268778631)) (node (lf 90068884532266470469812234) (lf 8265123208911926280208) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9003002017000365523092) (lf 954865381221662778) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982863588) (lf 7231925398996240449556) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10035244958226898321416) (lf 1135014318682636312) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133603213631667) (lf 9150512885654113337368) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709890977949) (lf 11140849702) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599029) (lf 945846087204667428) (lf 16980599029) (lf 16980599029))) (node (node (lf 10330428896601853558792) (lf 927848737836482614) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516151) (lf 9150512887853136592924) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 882780298319167496) (lf 15906676901) (lf 15906676901)) (node (lf 3440913) (lf 1062947375842476080) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335435) (lf 3227987) (lf 108864805060676) (lf 1335435)) (node (lf 10805813401) (lf 6715389541134645952528) (lf 10805813401) (lf 10805813401)) (node (lf 102158438020456222141603906) (lf 8043618181331607306286) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040714415) (lf 8117459182130410602508) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416811) (lf 7895909108658213191704) (lf 59926672416811) (lf 59926672416811)) (node (lf 16711868569) (lf 9298276008120105762874) (lf 16711868569) (lf 16711868569)) (node (lf 16577781943) (lf 8560172037099036901396) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 1008913529384468508) (lf 12013707411) (lf 12013707411)) (node (lf 7852204053) (lf 9298239960631389061144) (lf 7852204053) (lf 7852204053)) (node (lf 778319) (lf 630578718380752904) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 115459727441956) (lf 1056863) (lf 1056863))) (node (node (lf 3959644179) (lf 1135014320964337722) (lf 3959644179) (lf 3959644179)) (node (lf 5704818693) (lf 9150666010240467468316) (lf 5704818693) (lf 5704818693)) (node (lf 16577781927) (lf 120955406614536) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 990900775847247920) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 8707854102468317904964) (lf 10000343173)) (node (lf 1466531) (lf 8855220860888101011472) (lf 1466531) (lf 1466531)) (node (lf 8929206034056095482002) (lf 8265105211006091182126) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753663541484) (lf 9003001976861882023948) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95117487743115) (lf 927848735286345744) (lf 95117487743115) (lf 95117487743115)) (node (lf 15906218149) (lf 9150359763266782461976) (lf 15906218149) (lf 15906218149)) (node (lf 104576584825608357357961242) (lf 9298167932724164952142) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018101) (lf 8560280123490093989908) (lf 17249018101) (lf 17249018101))) (node (node (lf 86321931657363) (lf 981891932693938220) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 783712101901647900) (lf 135801968320663) (lf 135801968320663)) (node (lf 106994141370981130044981282) (lf 81372987424776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 8117450189224807006246) (lf 2105473) (lf 2105473))) (node (node (lf 85837127537679366701088780) (lf 1135020368882270286) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393151111) (lf 8043600165833586163756) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712081641) (lf 9002677717688710758412) (lf 16712081641) (lf 16712081641)) (node (lf 3195179) (lf 11945836594) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 134153975529546) (lf 13355786375)) (node (lf 100617059360903) (lf 9297996761853464100880) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295916693) (lf 1008906378532159542) (lf 14295916693) (lf 14295916693)) (node (lf 2007157) (lf 8560036929110215540756) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 878297595049787416) (lf 9731956875) (lf 9731956875)) (node (lf 130853629116558) (lf 8855256894083166552088) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725718605909) (lf 738665112055087112) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315707) (lf 882795691481890852) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175955) (lf 107214061240366) (lf 3691175955) (lf 3691175955)) (node (lf 12550824091) (lf 9150404801462079504412) (lf 12550824091) (lf 12550824091)) (node (lf 1876069) (lf 7305676339897124077576) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 1098971775351849002) (lf 3162371) (lf 3162371))) (node (node (lf 14832378013) (lf 1080987068958376032) (lf 14832378013) (lf 14832378013)) (node (lf 1053962173398212802) (lf 1135001672419442732) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 8707628891700623392780) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 9003001997752602951730) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 14764703800) (lf 155659)) (node (lf 1269911) (lf 6420169578360718196752) (lf 1269911) (lf 1269911)) (node (lf 131405532717255) (lf 9298276000423524368428) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 990868890009927692) (lf 1957999) (lf 1957999))) (node (node (lf 10268844169) (lf 3219847) (lf 9003056064037875679324) (lf 10268844169)) (node (lf 102815948431499) (lf 9150593946049359642640) (lf 102815948431499) (lf 102815948431499)) (node (lf 12618104422856248573974) (lf 1116994970222919738) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982748884) (lf 8707664924895688933396) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 79724190736521) (lf 878296495806578716) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089973376620322978) (lf 8855392002071987912728) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 139103322218709) (lf 778296) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 1098968476816965668) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268893333) (lf 1008913531129298998) (lf 10268893333) (lf 10268893333)) (node (lf 1597507) (lf 9150539909450900865052) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 1044909887320424456) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375385) (lf 120952453529648) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 8117477227315245695044) (lf 7158066364012550996100)) (node (lf 10805780625) (lf 7822194185559232315408) (lf 10805780625) (lf 10805780625)) (node (lf 102158438020456222074355730) (lf 9297996778346138517550) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926084186161) (lf 111060070252556) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13624500363) (lf 136352529055779) (lf 13624500363) (lf 13624500363)) (node (lf 26941055082509) (lf 9150287705672744402968) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711950489) (lf 1117009263874179144) (lf 16711950489) (lf 16711950489)) (node (lf 66528440295481) (lf 9002902902068126203924) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013756563) (lf 783720904101576748) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460663029780) (lf 6862963500321660567580) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1827023) (lf 8117197971152999383048) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 134151425392676) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 117660831105096) (lf 10537361547) (lf 10537361547)) (node (lf 116561454579844) (lf 6862972516317008347180) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454243913) (lf 9002956938666584981512) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522847) (lf 1062960569982206000) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 9003074065242245660740) (lf 11074117765)) (node (lf 15369347237) (lf 819734301850910736) (lf 15369347237) (lf 15369347237)) (node (lf 51132995624981) (lf 9150566940944269787182) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 6272631656766815633428) (lf 7852679251) (lf 7852679251))) (node (node (lf 6346382602072256233604) (lf 1008895936393117712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 783709902878392344) (lf 1433647) (lf 1433647)) (node (lf 121510733373595) (lf 9298239993616737894484) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 9003056024455457079316) (lf 2056315) (lf 2056315))) (node (node (lf 117108525703317) (lf 1008913530458210348) (lf 117108525703317) (lf 117108525703317)) (node (lf 135252212498582) (lf 8043564128240474112028) (lf 135252212498582) (lf 135252212498582)) (node (lf 1876163) (lf 8707529810309797806088) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 9003001991155533185062) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164982626875768844) (lf 1080980471888609364) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1035945575395639430) (lf 9297978762848117375020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 738667308461096972) (lf 7315742763) (lf 7315742763)) (node (lf 3457325) (lf 1098976173398360114) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355901063) (lf 3441009) (lf 9003002010946742485066) (lf 13355901063)) (node (lf 15637733513) (lf 1116971880478736400) (lf 15637733513) (lf 15637733513)) (node (lf 117112149942421) (lf 8265069186607118663734) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131109) (lf 93468420816916) (lf 8121131109) (lf 8121131109))) (node (node (lf 11745222795) (lf 927848735823216664) (lf 11745222795) (lf 11745222795)) (node (lf 62125695672337) (lf 7600896311467144855576) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510321749) (lf 9127583752) (lf 6510321749) (lf 6510321749)) (node (lf 9298289549712696230074) (lf 1062939679261065252) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282175639) (lf 963877534318641198) (lf 12282175639) (lf 12282175639)) (node (lf 1126002723126591642) (lf 8855274910680699322396) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047258149) (lf 9002776794681489833992) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 108863060230186) (lf 3260675) (lf 3260675))) (node (node (lf 14832345229) (lf 1135039060579942512) (lf 14832345229) (lf 14832345229)) (node (lf 6241738821) (lf 8265096202707324796972) (lf 6241738821) (lf 6241738821)) (node (lf 7584194605) (lf 909804095509233676) (lf 7584194605) (lf 7584194605)) (node (lf 3522871) (lf 909834881834975288) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1098993765584617528) (lf 1204357)) (node (lf 999887088542466190) (lf 7600761199080276983824) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1071978770998051014) (lf 7896026214343152943150) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194347) (lf 7305793435686459179020) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 3441021) (lf 5033271307) (lf 5033271307)) (node (lf 6862972516324592599178) (lf 9298275985030361579536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430036119) (lf 9298113878533520130106) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 945837291111645204) (lf 7986667575) (lf 7986667575))) (node (node (lf 87970662170760) (lf 878304192388087836) (lf 87970662170760) (lf 87970662170760)) (node (lf 3825623077) (lf 8265123213309972791320) (lf 3825623077) (lf 3825623077)) (node (lf 1135030266232520916) (lf 14093639762) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104664527069) (lf 8707745998485074772004) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10268876937) (lf 107214866546746) (lf 10268876937) (lf 10268876937)) (node (lf 680003) (lf 9150548916650155622428) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 107761266884616) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 909834881834975280) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 120959433146436) (lf 2483101701)) (node (lf 1843361) (lf 8855211853688846254096) (lf 1843361) (lf 1843361)) (node (lf 133605361361107) (lf 1116988373153153070) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577312605488510992432) (lf 115458116829196) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1946263563) (lf 878287698908119056) (lf 1946263563) (lf 1946263563)) (node (lf 11068532859376786292772) (lf 6862963498122637312024) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 136353804877976) (lf 1117015860944044104) (lf 136353804877976) (lf 136353804877976)) (node (lf 13872528070710259515448) (lf 9002920916466635718676) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220629) (lf 94568939323436) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 7895981168451274506268) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 6051198663690790535176) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 9003001990056021557284) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 136352529055816) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 8264925065921484406828) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 6051198665889813790732) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 15570108464) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 129755660517446) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 8855256889685120040976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 64327672045637) (lf 9150666020136072118318) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 7305649324896429572116) (lf 16443662547) (lf 16443662547))) (node (node (lf 774704907278172292) (lf 1134996725959720976) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91277957943850287122169870) (lf 8264925054926368129048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956933029609626) (lf 9150593986731289870426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 765702100364902436) (lf 8389615675) (lf 8389615675))) (node (node (lf 7822122132367603810436) (lf 1080971124496269356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524279136281) (lf 9297942725255005323292) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 738665109437841416) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 1062942977795948586) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361549) (lf 1008923977362178134) (lf 10537361549) (lf 10537361549)) (node (lf 57729259986953) (lf 8855274919476792344620) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 8707601870102859120652) (lf 16846266603) (lf 16846266603)) (node (lf 3178801) (lf 9002893911361545863218) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 129756465823826) (lf 13745036271623)) (node (lf 127554490237064) (lf 9298086833846011674640) (lf 127554490237064) (lf 127554490237064)) (node (lf 14832803989) (lf 8855401025763917086774) (lf 14832803989) (lf 14832803989)) (node (lf 139104933028083) (lf 801722100888240148) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 963877532842246168) (lf 13892968591) (lf 13892968591)) (node (lf 1369155862660481040) (lf 8855274908481676066840) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 6510321693) (lf 9396019212) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658419804) (lf 7305712384087305895972) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 1080959579020197934) (lf 12282159239) (lf 12282159239)) (node (lf 12550774941) (lf 954848888547246108) (lf 12550774941) (lf 12550774941)) (node (lf 7852564517) (lf 990866690986606600) (lf 7852564517) (lf 7852564517)) (node (lf 3383707) (lf 8117477213021594533930) (lf 3383707) (lf 3383707))) (node (node (lf 270351) (lf 6420151563962208682000) (lf 270351) (lf 270351)) (node (lf 6241738765) (lf 8265105209906579554348) (lf 6241738765) (lf 6241738765)) (node (lf 132507057873069) (lf 1062926485121531916) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506491) (lf 1044942872669356088) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1062977062656868408) (lf 1204359)) (node (lf 6509830173) (lf 8855139796094808195088) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 9150404811357684154414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 8560172032700990390284) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 6862891440528599253016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16711868629) (lf 9150593969139103825978) (lf 16711868629) (lf 16711868629)) (node (lf 16712130743) (lf 7305793440084505690132) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 5570207763) (lf 5570207763)) (node (lf 7852154917) (lf 8855446045267516456984) (lf 7852154917) (lf 7852154917)) (node (lf 1135030266232471708) (lf 16375513183) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872513900345131228) (lf 8707755005684329529380) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1946378259) (lf 981891933633462330) (lf 1946378259) (lf 1946378259)) (node (lf 1728707) (lf 9298140883638609985564) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 108860778528776) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 1044942872669356080) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 8117513256112264724548) (lf 2483200005)) (node (lf 417827) (lf 6862972500923845558288) (lf 417827) (lf 417827)) (node (lf 8929206034056162730178) (lf 8265096203806836424750) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192107241) (lf 134149814779916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3020038157) (lf 878297594512916496) (lf 3020038157) (lf 3020038157)) (node (lf 11611234445) (lf 7895981166252251250712) (lf 11611234445) (lf 11611234445)) (node (lf 51133398278219) (lf 1135043453861691464) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 129752305074196) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677893637) (lf 954857689941966892) (lf 1677893637) (lf 1677893637)) (node (lf 93696104730989123407757334) (lf 9150359765465805717532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304993) (lf 666607515399782408) (lf 15101304993) (lf 15101304993)) (node (lf 2056431) (lf 11140464678) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 981897981551394894) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 819749695013699628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145191) (lf 7231790286609372577804) (lf 16175145191) (lf 16175145191)) (node (lf 3211559) (lf 1062970465587003440) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 115462277578826) (lf 4765048839)) (node (lf 11745419399) (lf 7822257235954015617040) (lf 11745419399) (lf 11745419399)) (node (lf 12544308438262509879316) (lf 7822257256844736544822) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846315731) (lf 8560027921910960783380) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 878296495538143256) (lf 5301739535) (lf 5301739535)) (node (lf 131403384971431) (lf 6863008534118911098904) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510321755) (lf 9298240000213807661152) (lf 6510321755) (lf 6510321755)) (node (lf 16980599019) (lf 8560054952304818077732) (lf 16980599019) (lf 16980599019))) (node (node (lf 954848893111279748) (lf 819750800632234030) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11585104751532957909034) (lf 7896026204447548293148) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925283) (lf 8707601867903835865096) (lf 1925283) (lf 1925283)) (node (lf 2105593) (lf 891806189405798442) (lf 2105593) (lf 2105593))) (node (node (lf 10805813397) (lf 1008926176385433690) (lf 10805813397) (lf 10805813397)) (node (lf 1663051) (lf 981879282807144492) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 6567806579146423091212) (lf 16040943787) (lf 16040943787)) (node (lf 3375413) (lf 9002920932959310135346) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 134155183489116) (lf 9740205138888510980100)) (node (lf 1400875) (lf 9298113855443775946768) (lf 1400875) (lf 1400875)) (node (lf 134705007206597) (lf 9298167919530025418806) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 945837291111579668) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854089) (lf 1080971123154092056) (lf 26939175854089) (lf 26939175854089)) (node (lf 3959840787) (lf 1080947480969412632) (lf 3959840787) (lf 3959840787)) (node (lf 68725718556701) (lf 990873288258060308) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020088513050675347548) (lf 8707664933691781955620) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31337759285257) (lf 1135002774548742190) (lf 31337759285257) (lf 31337759285257)) (node (lf 2072749) (lf 1116978477548503068) (lf 2072749) (lf 2072749)) (node (lf 15638241477) (lf 7305712368694143107080) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 9003074050948594499626) (lf 3326217) (lf 3326217))) (node (node (lf 778267) (lf 7600743184681767469072) (lf 778267) (lf 778267)) (node (lf 7315431437) (lf 8855419034664868462636) (lf 7315431437) (lf 7315431437)) (node (lf 139104396091565) (lf 97865930522636) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178821) (lf 1044943972181000248) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 1062960569982206008) (lf 155653)) (node (lf 1319063) (lf 9150269686876188377104) (lf 1319063) (lf 1319063)) (node (lf 43435743043599) (lf 9298167914032467279916) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399415980) (lf 891789696731381772) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 84122371432581) (lf 3506553) (lf 9003002015344788996178) (lf 84122371432581)) (node (lf 102816082665643) (lf 8855419019271705673744) (lf 102816082665643) (lf 102816082665643)) (node (lf 1761367) (lf 963872580610621498) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863572) (lf 7305712375291212873748) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10035244966473436872716) (lf 774704900767768604) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 133602945163411) (lf 9298086838244058185752) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103053766869) (lf 11409285162) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067180253) (lf 990882084149461028) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330428900450345598984) (lf 954870335600754742) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516143) (lf 9298086840443081441308) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 891787497708126216) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 1098976173398310960) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3277139) (lf 8707755023276515573828) (lf 1597579)) (node (lf 10805813393) (lf 6862963493724590800912) (lf 10805813393) (lf 10805813393)) (node (lf 102157552558725185994768402) (lf 8264979110216524578862) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8855513644349823500462) (lf 8560181039900245147660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 8043483061248158040088) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711950549) (lf 1135020364117164104) (lf 16711950549) (lf 16711950549)) (node (lf 16577650871) (lf 9002893894868871446548) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 1080971123422527516) (lf 14161191059) (lf 14161191059)) (node (lf 7852040213) (lf 9298275989428408090648) (lf 7852040213) (lf 7852040213)) (node (lf 1843423) (lf 7231754255613330292744) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 120957285662756) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 113262784528456) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115941660810297348) (lf 9298239962830412316700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 127552476479496) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 1044943972181000240) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 9003002007648207601732) (lf 11074084997)) (node (lf 1351717) (lf 9150368766067990708240) (lf 1351717) (lf 1351717)) (node (lf 1744981) (lf 9150548926545760272430) (lf 1744981) (lf 1744981)) (node (lf 140753663541480) (lf 8707908114877520871436) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 86321394720901) (lf 954870333050617872) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 9297933715856727310360) (lf 130303739076749) (lf 130303739076749)) (node (lf 104576584825608357357895706) (lf 8265105231896812109908) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114409) (lf 8707854076080038838292) (lf 16712114409) (lf 16712114409))) (node (node (lf 117108257235091) (lf 1008900880973791267) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617260679318) (lf 7600842270470639566876) (lf 100617260679318) (lf 100617260679318)) (node (lf 1892581) (lf 7748299118475156291592) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 111061815083046) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164982626875818004) (lf 963886881576763476) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1035945575865442498) (lf 8264961094718503436332) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465828) (lf 6272631652368769122316) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 990889780730855474) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 8117513259410799607882) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 954842291477479440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510330785989) (lf 1080963973643829302) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131123) (lf 765693303735009300) (lf 8121131123) (lf 8121131123))) (node (node (lf 9731956871) (lf 878301993096364056) (lf 9731956871) (lf 9731956871)) (node (lf 26941189365777) (lf 9150404799263056248856) (lf 26941189365777) (lf 26941189365777)) (node (lf 8389369947) (lf 747672311309844488) (lf 8389369947) (lf 8389369947)) (node (lf 16846250203) (lf 11006246948) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 927848737299611694) (lf 5838921751) (lf 5838921751)) (node (lf 16845856947) (lf 9297978754052024352796) (lf 16845856947) (lf 16845856947)) (node (lf 7315726437) (lf 93467615510536) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 7305793452179133595690) (lf 3187075) (lf 3187075))) (node (node (lf 10537312397) (lf 1117015865977405536) (lf 10537312397) (lf 10537312397)) (node (lf 981897982089117834) (lf 8265069181109560524844) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194667) (lf 9002776796880513089548) (lf 7584194667) (lf 7584194667)) (node (lf 3408183) (lf 8707908135768241799218) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 15570108472) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 6715317483540607893520) (lf 1269903) (lf 1269903)) (node (lf 113813078204559) (lf 6863008546213539004462) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 1044912086343680012) (lf 7584211023) (lf 7584211023))) (node (node (lf 684626317392527492) (lf 3375485) (lf 9003074078436385194076) (lf 684626317392527492)) (node (lf 129205167038635) (lf 9298167898639304491024) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430134471) (lf 1135009369000837178) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 9002812830075578630164) (lf 2023543) (lf 2023543))) (node (node (lf 88520417976457) (lf 783715955829489692) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089971177395601554) (lf 9150539907251877609496) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709890928797) (lf 13154115652) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050869) (lf 107763145932836) (lf 17249050869) (lf 17249050869))) (node (node (lf 10268893321) (lf 1080971125167358006) (lf 10268893321) (lf 10268893321)) (node (lf 565315) (lf 9298113862040845713436) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1062924286098341896) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 129749620293680) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3359063) (lf 8707773037675025088580) (lf 1089541)) (node (lf 1319065) (lf 7895981161854204739600) (lf 1319065) (lf 1319065)) (node (lf 120410953392339) (lf 954858784151896110) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926084153393) (lf 8117477196528920117260) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7453250302387237781643) (lf 734170311808974864) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 9297861658262689251352) (lf 59926672416805) (lf 59926672416805)) (node (lf 136354475983060) (lf 1135023662652096584) (lf 136354475983060) (lf 136354475983060)) (node (lf 66528306077753) (lf 111060607123476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 878297596391964716) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460260261908) (lf 774704902646890524) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 1843297) (lf 8559919828922833928200) (lf 1843297) (lf 1843297)) (node (lf 974943) (lf 8117513238520078680100) (lf 974943) (lf 974943))) (node (node (lf 12550643867) (lf 119859854393416) (lf 12550643867) (lf 12550643867)) (node (lf 125357547602052) (lf 783720897994670124) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500755017) (lf 9003001974662858768392) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178789) (lf 1098989367538040880) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 111063962566726) (lf 13221601413)) (node (lf 15369281669) (lf 7822239221555506102288) (lf 15369281669) (lf 15369281669)) (node (lf 64327135158341) (lf 8855446057362144362542) (lf 64327135158341) (lf 64327135158341)) (node (lf 7718199347) (lf 738671705970737172) (lf 7718199347) (lf 7718199347))) (node (node (lf 702640716170477700) (lf 1008913528579162128) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189349415) (lf 7600842268271616311320) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029675210) (lf 9150593984532266614870) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 9003074038853966594068) (lf 8389615731) (lf 8389615731))) (node (node (lf 117108257235077) (lf 1080958476085461027) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 8264925057125391384604) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876131) (lf 9002677715489687502856) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 93462246850602) (lf 8658034785) (lf 8658034785))) (node (node (lf 86322065875085) (lf 1117009268907638868) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 837764093523214380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 7231862344203410636812) (lf 8255266891) (lf 8255266891)) (node (lf 3359023) (lf 7305793456577180106802) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 9003074068540780544074) (lf 13356032135)) (node (lf 15637717129) (lf 1134986279256653840) (lf 15637717129) (lf 15637717129)) (node (lf 134704470319253) (lf 8265096208204882935862) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121131093) (lf 8560054943508725055508) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892706443) (lf 954852741401444376) (lf 13892706443) (lf 13892706443)) (node (lf 1369121227842879504) (lf 7822257240352062128152) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 68725987057749) (lf 1044909887320743944) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 1098968476816900132) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 981891932828155950) (lf 14429659287) (lf 14429659287)) (node (lf 1532077) (lf 9150422815860589019164) (lf 1532077) (lf 1532077)) (node (lf 7315693637) (lf 882780298319101960) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 8560181056392919564330) (lf 3285391) (lf 3285391))) (node (node (lf 8117288054694580748428) (lf 1135043458626453624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7315480645) (lf 8855392013067104190508) (lf 7315480645) (lf 7315480645)) (node (lf 8389500973) (lf 9395634188) (lf 8389500973) (lf 8389500973)) (node (lf 3359035) (lf 13153894456) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1044956066809086008) (lf 1335429)) (node (lf 1318945) (lf 7822122127965194256400) (lf 1318945) (lf 1318945)) (node (lf 999912930287337614) (lf 8043600166933097791534) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194343) (lf 7453367388276404027404) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 3473789) (lf 2885902347) (lf 2885902347)) (node (lf 8633913991695816810658) (lf 6346382606463792283672) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16577650839) (lf 8265105217603160948794) (lf 16577650839) (lf 16577650839)) (node (lf 16712130803) (lf 1044916484390191124) (lf 16712130803) (lf 16712130803))) (node (node (lf 87970662154376) (lf 107212853280796) (lf 87970662154376) (lf 87970662154376)) (node (lf 3825623061) (lf 8855419023669752184856) (lf 3825623061) (lf 3825623061)) (node (lf 1008927827197329564) (lf 14764728412) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980549869) (lf 9002893903664964468772) (lf 16980549869) (lf 16980549869))) (node (node (lf 10805780617) (lf 927848738104918074) (lf 10805780617) (lf 10805780617)) (node (lf 1614019) (lf 8265123215508996046876) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 7748515291257270468616) (lf 16040927463) (lf 16040927463)) (node (lf 3522841) (lf 13153894448) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 127556503011396) (lf 4630585349)) (node (lf 303139) (lf 9150359758868735950864) (lf 303139) (lf 303139)) (node (lf 120410819158163) (lf 1135002771931070510) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132323242032) (lf 120955675049996) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 15944059559941) (lf 774708755769425936) (lf 15944059559941) (lf 15944059559941)) (node (lf 11611234469) (lf 774702703623634968) (lf 11611234469) (lf 11611234469)) (node (lf 136354475983000) (lf 1135030259721961544) (lf 136354475983000) (lf 136354475983000)) (node (lf 13872496543863466164280) (lf 115458653700116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1946329107) (lf 107213927022636) (lf 1946329107) (lf 1946329107)) (node (lf 93694038668630720082395158) (lf 8043555121041219354652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12987084341976450695200) (lf 6124985639985762959368) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 8707908128071660404772) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 138551552344136) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 8855220876281263800364) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860044900) (lf 6272559594774731063308) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 15838576688) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3260771) (lf 134153707094086) (lf 1105927)) (node (lf 10847144907794593103878) (lf 9150404794865009737744) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132995510293) (lf 9298239972726016966702) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 90169885884436) (lf 16443662515) (lf 16443662515))) (node (node (lf 774704907479523460) (lf 1135014318145765392) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 91277957943850287122137102) (lf 8855220865286147522584) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956382669815962) (lf 9298167939321234718810) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332411) (lf 7231889378995314442276) (lf 8255332411) (lf 8255332411))) (node (node (lf 954848893111279762) (lf 1116987276527599660) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8120639513) (lf 819740898920677404) (lf 8120639513) (lf 8120639513)) (node (lf 1892515) (lf 7453223270889304653832) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 1098971775351783466) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506572230797) (lf 1080981571400237142) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259970569) (lf 9150422824656682041388) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 9002749775282748817420) (lf 15906726091) (lf 15906726091)) (node (lf 3211569) (lf 108863597101106) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40133852209157) (lf 3178869) (lf 134154512400466) (lf 40133852209157)) (node (lf 127554490237064) (lf 8265096187314162008080) (lf 127554490237064) (lf 127554490237064)) (node (lf 16443416773) (lf 8265123229802647207990) (lf 16443416773) (lf 16443416773)) (node (lf 136905641320661) (lf 81367618945044) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7600842263877932630150) (lf 981891931351760920) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 9150422813661565763608) (lf 1466419) (lf 1466419)) (node (lf 68725987057693) (lf 747678908379611156) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619436) (lf 97867541135396) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429642887) (lf 1080971124630487086) (lf 14429642887) (lf 14429642887)) (node (lf 16980074669) (lf 963856087936204828) (lf 16980074669) (lf 16980074669)) (node (lf 6778560549) (lf 1044909887320358920) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 127554758180906) (lf 3178761) (lf 3178761))) (node (node (lf 778273) (lf 6715299469142098378768) (lf 778273) (lf 778273)) (node (lf 7315480589) (lf 8855401020266358947884) (lf 7315480589) (lf 7315480589)) (node (lf 139104127639725) (lf 1098955282677366796) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522875) (lf 1062957271447273528) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 1099005860212703288) (lf 1335431)) (node (lf 2214797329) (lf 9150287701274697891856) (lf 2214797329) (lf 2214797329)) (node (lf 1728595) (lf 9297978763947629002798) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 8707745985290935238668) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 702645109585575960) (lf 1417261) (lf 1417261)) (node (lf 14430150809) (lf 9298167921729048674362) (lf 14430150809) (lf 14430150809)) (node (lf 16577880279) (lf 107762072190996) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 981891931620196380) (lf 5570453523) (lf 5570453523)) (node (lf 7852154901) (lf 9150593950447406153752) (lf 7852154901) (lf 7852154901)) (node (lf 794719) (lf 5460866824533992112136) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 9002902910864219226148) (lf 1056891) (lf 1056891))) (node (node (lf 1946378251) (lf 1008913531397734458) (lf 1946378251) (lf 1946378251)) (node (lf 1613893) (lf 8855446047466539712540) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 8707754990291166740488) (lf 16040911047) (lf 16040911047)) (node (lf 3440925) (lf 1062957271447273520) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 8560235113882099269700) (lf 4630683653)) (node (lf 1351843) (lf 783705504831881232) (lf 1351843) (lf 1351843)) (node (lf 8043744303020015894674) (lf 8855392014166615818286) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347177) (lf 8117513225325939146764) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3020136461) (lf 878301992559493136) (lf 3020136461) (lf 3020136461)) (node (lf 15906218155) (lf 8043555118842196099096) (lf 15906218155) (lf 15906218155)) (node (lf 67626072694859) (lf 8265105228598277226574) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130805) (lf 134150351650836) (lf 16712130805) (lf 16712130805))) (node (node (lf 5704458261) (lf 954870334929666092) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730988573316399126) (lf 9297933718055750565916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1153045214564941984) (lf 7231790284410349322248) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 801731996895559718) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 1008919579315667022) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 7600878308063751618604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016103) (lf 81373255860236) (lf 16712016103) (lf 16712016103)) (node (lf 3227943) (lf 1098999263142838320) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 120959835799626) (lf 9597689991)) (node (lf 15503581351) (lf 8264979093723850162192) (lf 15503581351) (lf 15503581351)) (node (lf 14832804051) (lf 8855274924974350483510) (lf 14832804051) (lf 14832804051)) (node (lf 16846315699) (lf 8707601874500905631764) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723147) (lf 783709901133471768) (lf 5301723147) (lf 5301723147)) (node (lf 96218677297294) (lf 819738699897421848) (lf 96218677297294) (lf 96218677297294)) (node (lf 68725987057755) (lf 9298276029010826690656) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 8707628904894762926116) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 878301994572759086) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 8043600157037493141532) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990851) (lf 9002749773083725561864) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 11408965674) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506840682645) (lf 1080983770423492698) (lf 121506840682645) (lf 121506840682645)) (node (lf 6107553867) (lf 1008900880974020652) (lf 6107553867) (lf 6107553867)) (node (lf 16846250187) (lf 765688906225369100) (lf 16846250187) (lf 16846250187)) (node (lf 3391797) (lf 127555295051826) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205143286557491204) (lf 3408249) (lf 129757942218856) (lf 9740205143286557491204)) (node (lf 32438747504683) (lf 8265105194513416765456) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510330671253) (lf 9150666024534118629430) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641205973) (lf 1062930883168043028) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 26939175837705) (lf 1116999920173121560) (lf 26939175837705) (lf 26939175837705)) (node (lf 7718002739) (lf 1134990677303164952) (lf 7718002739) (lf 7718002739)) (node (lf 8389369885) (lf 909817291058266148) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025498824900700) (lf 882795691481956388) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 84626873552489231146975240) (lf 1135014320159031342) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2072733) (lf 1134992876326420508) (lf 2072733) (lf 2072733)) (node (lf 15638241445) (lf 97865662087176) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 97860293378096) (lf 3293453) (lf 3293453))) (node (node (lf 188431) (lf 7822104113566684741648) (lf 188431) (lf 188431)) (node (lf 7315628045) (lf 9150566939844758159404) (lf 7315628045) (lf 7315628045)) (node (lf 139104127590573) (lf 8117369110137863028748) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195205) (lf 1062958370958917688) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 1098989367538040888) (lf 90119)) (node (lf 1319055) (lf 9297843639466133225488) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339945998) (lf 9150666019036560490540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135037413930598572) (lf 909804095509299212) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9731907717) (lf 3539321) (lf 9003056058540317540434) (lf 9731907717)) (node (lf 96218878664843) (lf 9298140877041540218896) (lf 96218878664843) (lf 96218878664843)) (node (lf 47834326425623) (lf 1008908577555415098) (lf 47834326425623) (lf 47834326425623)) (node (lf 1117027414004498644) (lf 97866467393556) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10035244966473436872712) (lf 774708756574732316) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 133603213598867) (lf 7896161310237346398232) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733455517) (lf 778288) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599021) (lf 1044925280483213348) (lf 16980599021) (lf 16980599021))) (node (node (lf 10330428900450345582600) (lf 963877534855512118) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 2105505) (lf 8265096193911231774748) (lf 2105505) (lf 2105505)) (node (lf 16443547813) (lf 9127264264) (lf 16443547813) (lf 16443547813)) (node (lf 3490065) (lf 107756703383600) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3342675) (lf 111063828348996) (lf 1335443)) (node (lf 1319069) (lf 774698305577123856) (lf 1319069) (lf 1319069)) (node (lf 102158438002440724053245970) (lf 8855274920576303972398) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 8707754992490189996044) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 3539327) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964965) (lf 8264843990133075312664) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101239449) (lf 1008922871206674504) (lf 15101239449) (lf 15101239449)) (node (lf 9150697582724241866934) (lf 108861583835156) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 1116999920441557020) (lf 12013723795) (lf 12013723795)) (node (lf 1387139474911428628) (lf 6420241642551826022428) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1827035) (lf 7305541231908302716936) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 127554355527716) (lf 1007727) (lf 1007727))) (node (node (lf 85232590957988797898440714) (lf 116553870278691) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 125908377182341) (lf 9298275991627431346204) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 129751499767816) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 13556596784) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 8707908145663846449220) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 9297942718657935556624) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132995625029) (lf 9298122879135705120814) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663525096) (lf 9003056020057410568204) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 95117487743109) (lf 963877532305375248) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218125) (lf 6715398552731947221016) (lf 15906218125) (lf 15906218125)) (node (lf 121510733439179) (lf 8855446078252865290324) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018089) (lf 9003001981259928535060) (lf 17249018089) (lf 17249018089))) (node (node (lf 117108525670547) (lf 1008900885470511148) (lf 117108525670547) (lf 117108525670547)) (node (lf 135252212596902) (lf 7822203199355556839452) (lf 135252212596902) (lf 135252212596902)) (node (lf 1925349) (lf 8117233999950018412552) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 127554489745446) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164982626875817996) (lf 981901280086278228) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 963883583311200390) (lf 8855256905078282829868) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 738667307924226060) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 1044932977064607794) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 9002956974950468698186) (lf 13355835527)) (node (lf 11208532105) (lf 1008885487811231760) (lf 11208532105) (lf 11208532105)) (node (lf 134705007206611) (lf 1116992771199664182) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 6567806583544469602324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745239183) (lf 878304192119652376) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688749) (lf 9297978751853001097240) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241869853) (lf 801715506838388744) (lf 6241869853) (lf 6241869853)) (node (lf 16846250171) (lf 990882084149395492) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893331) (lf 954858789453594670) (lf 10268893331) (lf 10268893331)) (node (lf 12550758555) (lf 837755297430192156) (lf 12550758555) (lf 12550758555)) (node (lf 7852597349) (lf 8560054936911655288840) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 107763548586026) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 1135030264486920288) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053955576127045770) (lf 8855364991469339918380) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389533805) (lf 76969572433932) (lf 8389533805) (lf 8389533805)) (node (lf 3424567) (lf 9003056040948131495986) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3490121) (lf 15838576696) (lf 1106053)) (node (lf 1826971) (lf 6862891436130552741904) (lf 1826971) (lf 1826971)) (node (lf 131405532717199) (lf 819750794525327406) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 1062926485121597452) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3391869) (lf 9003074085033454960744) (lf 1138699)) (node (lf 102816082649227) (lf 9150666003643397701648) (lf 102816082649227) (lf 102816082649227)) (node (lf 16577650899) (lf 8265069188806141919290) (lf 16577650899) (lf 16577650899)) (node (lf 8121147479) (lf 882786895388934164) (lf 8121147479) (lf 8121147479))) (node (node (lf 720655664502898824) (lf 878297595318222876) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376418857106) (lf 9298113859841822457880) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 139103322218653) (lf 13288333382) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653533) (lf 7748515306650433257508) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88520954912905) (lf 1116999922186387510) (lf 88520954912905) (lf 88520954912905)) (node (lf 581699) (lf 8043744272225569259548) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1098953083654176776) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 134148203675696) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3408215) (lf 9002920942854914785348) (lf 872488965)) (node (lf 1319057) (lf 8043555114444149587984) (lf 1319057) (lf 1319057)) (node (lf 133605092925651) (lf 1008901980485648430) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323242088) (lf 8707773006888699510796) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 878285499884830736) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 6420241640352802766872) (lf 59926672416781) (lf 59926672416781)) (node (lf 123159665344664) (lf 1008926169741606984) (lf 123159665344664) (lf 123159665344664)) (node (lf 13872528070710259515496) (lf 8117477200926966628372) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161436819) (lf 878301994438541356) (lf 14161436819) (lf 14161436819)) (node (lf 1387172460662915092) (lf 7600833263271384809500) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1585337444088922204) (lf 8707493781512778776584) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457138689183988937637950) (lf 9002956954059747770404) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 123158389325896) (lf 14698127515) (lf 14698127515)) (node (lf 1026937276495052932) (lf 7822203208151649861676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454227529) (lf 8707908112678497615880) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195173) (lf 14093533232) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 120959567364166) (lf 11074183301)) (node (lf 1026915284114751620) (lf 7896026197850478526480) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734814781461) (lf 9150593962542034059310) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 738671706507608084) (lf 16577896691) (lf 16577896691))) (node (node (lf 774698310208405636) (lf 1080971122617221136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060971) (lf 7822203197156533583896) (lf 61026184060971) (lf 61026184060971)) (node (lf 8191345281055680184474) (lf 9298167937122211463254) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 765702099828031524) (lf 8389615723) (lf 8389615723))) (node (node (lf 117108525670533) (lf 1080958479508570156) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655833) (lf 8855220867485170778140) (lf 3825655833) (lf 3825655833)) (node (lf 1925351) (lf 6272631650169745866760) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 882798990016774186) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361557) (lf 1135023667417153620) (lf 10537361557) (lf 10537361557)) (node (lf 57729259987013) (lf 7822257251347178405932) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 90169349013516) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 107764085456946) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 120960372670546) (lf 7305658333200028598407)) (node (lf 11141415048) (lf 8265069165716397735952) (lf 11141415048) (lf 11141415048)) (node (lf 14832804037) (lf 8855392018564662329398) (lf 14832804037) (lf 14832804037)) (node (lf 8389566549) (lf 8707628896098669903892) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745222791) (lf 954870333587488792) (lf 11745222791) (lf 11745222791)) (node (lf 1369155862660497452) (lf 8043618169236979400728) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 53332555767837) (lf 666609717040283660) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732019293) (lf 801730897383931940) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282159251) (lf 1008901984982138926) (lf 12282159251) (lf 12282159251)) (node (lf 1532061) (lf 9297996768450533867548) (lf 1532061) (lf 1532061)) (node (lf 7315693605) (lf 891787497708060680) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 9002902914162754109482) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 5756068777307456864272) (lf 270363) (lf 270363)) (node (lf 5033730061) (lf 9150539918246993887276) (lf 5033730061) (lf 5033730061)) (node (lf 110016824881924623630630956) (lf 990868890009862156) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391803) (lf 945863679390810168) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 1062970465587003448) (lf 1597573)) (node (lf 2214830105) (lf 8043483056850111528976) (lf 2214830105) (lf 2214830105)) (node (lf 1071978770998050958) (lf 8264961095818015064110) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 107761535320076) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033385995) (lf 3506557) (lf 5033385995) (lf 5033385995)) (node (lf 8633859947400709554314) (lf 6420169582758764707864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798001593970114710) (lf 8855401027962940342330) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 1062930883168108564) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 927848736091652124) (lf 1204243) (lf 1204243)) (node (lf 7852204083) (lf 9150566928849641881624) (lf 7852204083) (lf 7852204083)) (node (lf 1135030266232520860) (lf 15570108511) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980549853) (lf 7453376408669798318116) (lf 16980549853) (lf 16980549853))) (node (node (lf 720660063086346376) (lf 954870335869190202) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630403) (lf 8855419025868775440412) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 8707745983091911983112) (lf 16577798375) (lf 16577798375)) (node (lf 3244315) (lf 945863679390810160) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 129755526299716) (lf 2483134469)) (node (lf 319523) (lf 9297933711458680799248) (lf 319523) (lf 319523)) (node (lf 133605361377491) (lf 8265069182209072152622) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323209264) (lf 127552744914956) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 24740957921293) (lf 878296495001272336) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 7600833261072361553944) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354475966616) (lf 1117024657037197384) (lf 136354475966616) (lf 136354475966616)) (node (lf 13872528070710259417144) (lf 120956211920916) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946361877) (lf 927836092177694764) (lf 1946361877) (lf 1946361877)) (node (lf 93696104730989123407855654) (lf 8264916049926136627228) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585337444088922144) (lf 6272559592575707807752) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 9003056033251550101540) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 954876383787122766) (lf 14698111115) (lf 14698111115)) (node (lf 56630687883271) (lf 9150368781461153497132) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282160193960349040712) (lf 666609713886167052) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326245) (lf 16375513136) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 9003002008747719229510) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 9297978747454954586128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327672045589) (lf 9298276001523035996206) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880275) (lf 7748371182666264117268) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 878287699444989976) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 9150368770466037219352) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1810525) (lf 9298239996915272777818) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 7305676355290286866468) (lf 8255135803) (lf 8255135803))) (node (node (lf 954846693886673028) (lf 1116999921515298860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 7600878299267658596380) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891)) (node (lf 2105597) (lf 801734195918815274) (lf 2105597) (lf 2105597))) (node (node (lf 14832345243) (lf 1117010368419266646) (lf 14832345243) (lf 14832345243)) (node (lf 1477237857281687620) (lf 927836086473392172) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15906726059) (lf 91268860657676) (lf 15906726059) (lf 15906726059)) (node (lf 3244337) (lf 8560181060790966075442) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 127558113624156) (lf 40133852274697)) (node (lf 15570616456) (lf 8855391997673941401616) (lf 15570616456) (lf 15570616456)) (node (lf 14295802005) (lf 8855446061760190873654) (lf 14295802005) (lf 14295802005)) (node (lf 139104664576213) (lf 882786895388868628) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1187857) (lf 1008895936929988632) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 9297996766251510611992) (lf 3959873587) (lf 3959873587)) (node (lf 8389369941) (lf 909808494965243924) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025499227619420) (lf 8117369123332002562084) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429905047) (lf 1116988376039227438) (lf 14429905047) (lf 14429905047)) (node (lf 16980074653) (lf 1008892084880998428) (lf 16980074653) (lf 16980074653)) (node (lf 15906709733) (lf 801715504221143048) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 129753781469226) (lf 3211529) (lf 3211529))) (node (node (lf 221207) (lf 6862873421732043227152) (lf 221207) (lf 221207)) (node (lf 7315628101) (lf 9150548925446248644652) (lf 7315628101) (lf 7315628101)) (node (lf 139104396091621) (lf 801717703244398604) (lf 139104396091621) (lf 139104396091621)) (node (lf 3350935) (lf 1098986069003108408) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 1099008059235991608) (lf 1597575)) (node (lf 6509830169) (lf 9297861653864642740240) (lf 6509830169) (lf 6509830169)) (node (lf 50033618231379) (lf 837765193034842158) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 9002893890470824935436) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131685) (lf 7600761203478323494936) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711950551) (lf 9150666026733141884986) (lf 16711950551) (lf 16711950551)) (node (lf 16577880247) (lf 7748515297854340235284) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 1008892084880695324) (lf 10134659219) (lf 10134659219)) (node (lf 3825508373) (lf 9298167903037351002136) (lf 3825508373) (lf 3825508373)) (node (lf 778331) (lf 6051162634893771505672) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 111061680865316) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 1080971125435793466) (lf 3959660571) (lf 3959660571)) (node (lf 5704851525) (lf 9150593952646429409308) (lf 5704851525) (lf 5704851525)) (node (lf 16040911015) (lf 111059801817096) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 1098986069003108400) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 9002956971651933814852) (lf 4630814725)) (node (lf 1368227) (lf 7822203192758487072784) (lf 1368227) (lf 1368227)) (node (lf 8929188018558074372242) (lf 9150539919346505515054) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731837160) (lf 8560280119092047478796) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 80999653353768227677749252) (lf 878304191582781456) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 8264916047727113371672) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033349713947) (lf 8265123242996786741326) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130793) (lf 8117513229723985657876) (lf 16712130793) (lf 16712130793))) (node (node (lf 1946329093) (lf 963864889196724268) (lf 1946329093) (lf 1946329093)) (node (lf 100617327796375) (lf 6715398554930970476572) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 7305577260705321746440) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 11140530214) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 1080977173353726030) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 7822239236948668891180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 8559955859918876213260) (lf 16175145189) (lf 16175145189)) (node (lf 3309863) (lf 1062977062656868400) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 127556905664586) (lf 10134560903)) (node (lf 12282290311) (lf 8855274904083629555728) (lf 12282290311) (lf 12282290311)) (node (lf 14295916741) (lf 9150422830154240180278) (lf 14295916741) (lf 14295916741)) (node (lf 16309182643) (lf 9002749779680795328532) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723143) (lf 783715955561054232) (lf 5301723143) (lf 5301723143)) (node (lf 130853629149350) (lf 7822239225953552613400) (lf 130853629149350) (lf 130853629149350)) (node (lf 53332555816989) (lf 9298276037806919712880) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 9002776810074652622884) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 837765199141748782) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 8264961085922410414108) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990819) (lf 765686707202113544) (lf 1990819) (lf 1990819)) (node (lf 2105585) (lf 1044928579018096682) (lf 2105585) (lf 2105585))) (node (node (lf 10805813389) (lf 1117012567442522202) (lf 10805813389) (lf 10805813389)) (node (lf 99740291233317385788735498) (lf 1080958476085690412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 93467883945996) (lf 16846250155) (lf 16846250155)) (node (lf 3424565) (lf 134152364916786) (lf 3424565) (lf 3424565)))) (node (node (node (lf 84122371432583) (lf 3424633) (lf 134155988795496) (lf 84122371432583)) (node (lf 32438747488267) (lf 9150548910053085855760) (lf 32438747488267) (lf 32438747488267)) (node (lf 134705007206549) (lf 9298239977124063477814) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 1098959680723877908) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 82208726765350394861289480) (lf 1134990677302861848) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 92487031319406406267060242) (lf 8265069170114444247064) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 123709890978005) (lf 11006631972) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067245805) (lf 891802890870915108) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330320810210796666888) (lf 878304194132918326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138550948757660) (lf 7896134290838605381660) (lf 138550948757660) (lf 138550948757660)) (node (lf 16443613413) (lf 8560090965708674318344) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 882803388063301680) (lf 3375377) (lf 3375377))) (node (node (lf 778263) (lf 8043465042451602014224) (lf 778263) (lf 778263)) (node (lf 1495254456089526284) (lf 9298140892434703007788) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1135039063399416036) (lf 8560090967907697573900) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260741) (lf 1098987168514752568) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 14093533240) (lf 155655)) (node (lf 1826977) (lf 6346382602065745772560) (lf 1826977) (lf 1826977)) (node (lf 12322920488879339913230) (lf 9298239971626505338924) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135039063399366828) (lf 9395699724) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10268778629) (lf 3187075) (lf 8707908158857985982556) (lf 10268778629)) (node (lf 129204361732267) (lf 8855446040869469945872) (lf 129204361732267) (lf 129204361732267)) (node (lf 12618104422856248672278) (lf 1080966172667084858) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980628) (lf 8560090972305744085012) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10035244966473436856328) (lf 774704902311346204) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 837769598262853778) (lf 8265096191712208519192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139103053766813) (lf 11946156082) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 1062939679261130788) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84122774184073) (lf 981891933365026870) (lf 84122774184073) (lf 84122774184073)) (node (lf 2097312) (lf 8855392004271011168284) (lf 2097312) (lf 2097312)) (node (lf 15369543845) (lf 990866690986672136) (lf 15369543845) (lf 15369543845)) (node (lf 3522833) (lf 458800) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3424597) (lf 7748542345840383574084) (lf 1597587)) (node (lf 15100813469) (lf 7600833256674315042832) (lf 15100813469) (lf 15100813469)) (node (lf 102158438020455122562727954) (lf 9150422825756193669166) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695729) (lf 9002902897670079692812) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624369291) (lf 107214597963811) (lf 13624369291) (lf 13624369291)) (node (lf 59926403964941) (lf 8855139800492854706200) (lf 59926403964941) (lf 59926403964941)) (node (lf 16711852185) (lf 1080980466318344264) (lf 16711852185) (lf 16711852185)) (node (lf 2039929) (lf 8560181044298291658772) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460663029796) (lf 6715389547731715719196) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1827031) (lf 76974940848136) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 129753378816036) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 116561319460936) (lf 10537361555) (lf 10537361555)) (node (lf 125358554259650) (lf 6715398563727063498796) (lf 125358554259650) (lf 125358554259650)) (node (lf 66528037642343) (lf 134149546344456) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 990902974870536240) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 9003056050843736145988) (lf 10000375941)) (node (lf 11611185285) (lf 6863008529720864587792) (lf 11611185285) (lf 11611185285)) (node (lf 64327672045651) (lf 8265123225404600696878) (lf 64327672045651) (lf 64327672045651)) (node (lf 1990771) (lf 9003074034455920082956) (lf 1990771) (lf 1990771))) (node (node (lf 95118293082253) (lf 981891930814890000) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 6862972505321892069400) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 138003542139083) (lf 9150666041026793046100) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315284712) (lf 8707908119275567382548) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86321931657349) (lf 1008900880973979692) (lf 86321931657349) (lf 86321931657349)) (node (lf 135252212596886) (lf 7895990175650529263644) (lf 135252212596886) (lf 135252212596886)) (node (lf 1990885) (lf 8559955857719852957704) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 129753513033766) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164980977407000588) (lf 1008922877850550356) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035941177349128326) (lf 9150404810258172526636) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255283307) (lf 6567779557548658819084) (lf 8255283307) (lf 8255283307)) (node (lf 3440941) (lf 1062947375842525234) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 8707854105766852788298) (lf 11208417415)) (node (lf 15637733541) (lf 1080943082922901520) (lf 15637733541) (lf 15637733541)) (node (lf 121510330785941) (lf 1135007169977581622) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389599349) (lf 765693304271880212) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892722831) (lf 107212584845336) (lf 13892722831) (lf 13892722831)) (node (lf 62125695688721) (lf 837753098406936600) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718605853) (lf 74773166489608) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 1044925280483147812) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893319) (lf 954870335063883822) (lf 10268893319) (lf 10268893319)) (node (lf 16845856939) (lf 7822257242551085383708) (lf 16845856939) (lf 16845856939)) (node (lf 7047258181) (lf 8707628889501600137224) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 8560172049193664806954) (lf 3227907) (lf 3227907))) (node (node (lf 14832345237) (lf 1117024662070427760) (lf 14832345237) (lf 14832345237)) (node (lf 1053962173196812426) (lf 9150512896649229615148) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930605) (lf 882782497342357516) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506487) (lf 891820483057057848) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 16375513144) (lf 1138821)) (node (lf 1237135) (lf 702640711539064848) (lf 1237135) (lf 1237135)) (node (lf 131405532684431) (lf 7822239238048180518958) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 1098955282677432332) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 129205167055019) (lf 9298239956233342550032) (lf 129205167055019) (lf 129205167055019)) (node (lf 16577650887) (lf 8855392020763685584954) (lf 16577650887) (lf 16577650887)) (node (lf 8121147447) (lf 9932570644) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662170764) (lf 878301993364799516) (lf 87970662170764) (lf 87970662170764)) (node (lf 8929061901273685835922) (lf 8265105198911463276568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103053717661) (lf 13556768842) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050861) (lf 8117450188125295378468) (lf 17249050861) (lf 17249050861))) (node (node (lf 10805780629) (lf 1135014320695902262) (lf 10805780629) (lf 10805780629)) (node (lf 614467) (lf 8265105201110486532124) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 7305793433487435923464) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 891820483057057840) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 115461874925636) (lf 1409359877)) (node (lf 15100813457) (lf 8264916043329066860560) (lf 15100813457) (lf 15100813457)) (node (lf 118211795902611) (lf 1080959575597318190) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991999184944) (lf 9002920912068589207564) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1140957195) (lf 734172510832263184) (lf 1140957195) (lf 1140957195)) (node (lf 59926403915789) (lf 6715389545532692463640) (lf 59926403915789) (lf 59926403915789)) (node (lf 1117015867253227672) (lf 1080987063388209224) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 113643749955258445950943288) (lf 8560199058696801173524) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7748434236364146507923) (lf 878304193461829676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7822194192156302082076) (lf 1499191) (lf 1499191)) (node (lf 1585320401457348640) (lf 9002641686692668473352) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105595) (lf 8560280132286187012132) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 131954482479176) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 7895990184446622285868) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500738633) (lf 9003074032256896827400) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227941) (lf 14764703792) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 127556637229126) (lf 13221666949)) (node (lf 1368103) (lf 8264961079325340647440) (lf 1368103) (lf 1368103)) (node (lf 64327135158293) (lf 9298167915131978907694) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846332147) (lf 7231862348601457147924) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907479523466) (lf 1116999919636250640) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 61026184060967) (lf 8043564126041450856472) (lf 61026184060967) (lf 61026184060967)) (node (lf 9224371956933029675162) (lf 8855446081551400173658) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 6567806592340562624548) (lf 8389615707) (lf 8389615707))) (node (node (lf 702645114753925252) (lf 1080958476085649452) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8120639543) (lf 9150368772665060474908) (lf 8120639543) (lf 8120639543)) (node (lf 1990887) (lf 6567779555349635563528) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 11408900138) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572230805) (lf 981902379597906006) (lf 121506572230805) (lf 121506572230805)) (node (lf 40136939708425) (lf 8264979109117012951084) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 8560027917512914272268) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 8560172053591711318066) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122313) (lf 3506545) (lf 127557442535506) (lf 1122313)) (node (lf 15570616484) (lf 9150512881256066826256) (lf 15570616484) (lf 15570616484)) (node (lf 16443482325) (lf 8265105215404137693238) (lf 16443482325) (lf 16443482325)) (node (lf 112434676557187077582389332) (lf 9002776801278559600660) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706439) (lf 963859940656201752) (lf 13892706439) (lf 13892706439)) (node (lf 11216124826914795126800) (lf 8264979098121896673304) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8389402717) (lf 738667311078342668) (lf 8389402717) (lf 8389402717)) (node (lf 68727329366109) (lf 7231925407792333471780) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 1008913530592428078) (lf 14429642899) (lf 14429642899)) (node (lf 2072763) (lf 927827290380369948) (lf 2072763) (lf 2072763)) (node (lf 7852564549) (lf 9127198728) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 111062083518506) (lf 3482023) (lf 3482023))) (node (node (lf 270359) (lf 6346364587667236257808) (lf 270359) (lf 270359)) (node (lf 7315628107) (lf 9298113870836938735660) (lf 7315628107) (lf 7315628107)) (node (lf 139104396091627) (lf 1044912086343614476) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440955) (lf 990899676335603768) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 1098999263142838328) (lf 1138823)) (node (lf 2214830097) (lf 8264843985735028801552) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998018190) (lf 8855256906177794457646) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194287) (lf 8117450174931155845132) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 3539325) (lf 5033517067) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 6715317487938654404632) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101255893) (lf 8855446063959214129210) (lf 15101255893) (lf 15101255893)) (node (lf 16712130775) (lf 1098959680723943444) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 954870333855924252) (lf 1812111379) (lf 1812111379)) (node (lf 3422855189) (lf 9298140881439586730008) (lf 3422855189) (lf 3422855189)) (node (lf 1135028616763703452) (lf 15838576735) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980484317) (lf 108862657576996) (lf 16980484317) (lf 16980484317))) (node (node (lf 1269787) (lf 963877535123947578) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 9150566931048665137180) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 9002893888271801679880) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 990899676335603760) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 134153572876356) (lf 4630618117)) (node (lf 352291) (lf 6715398548333900709904) (lf 352291) (lf 352291)) (node (lf 133605092909203) (lf 9150512897748741242926) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577380161132188991536) (lf 129751768203276) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1946296333) (lf 783715955024183312) (lf 1946296333) (lf 1946296333)) (node (lf 130303739125925) (lf 7822194189957278826520) (lf 130303739125925) (lf 130303739125925)) (node (lf 1794139) (lf 1135039055815114824) (lf 1794139) (lf 1794139)) (node (lf 13872528070710125199416) (lf 127553281785876) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46731190542357) (lf 927848737165393964) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 8855211860285916020764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248821469) (lf 6567707497755597504520) (lf 17248821469) (lf 17248821469)) (node (lf 2056439) (lf 9003074047650059616292) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 9297942734051098345516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196222757368004680) (lf 666609714423037964) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162407) (lf 1098993765584617520) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 8707908146763358076998) (lf 4764803079)) (node (lf 12282355879) (lf 837748700360425488) (lf 12282355879) (lf 12282355879)) (node (lf 64327135043605) (lf 837769591081353270) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 8117306064141126238228) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 774708756306296856) (lf 3154255887) (lf 3154255887)) (node (lf 96218744414351) (lf 9297942723055982067736) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555817045) (lf 9150666047623862812768) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599027) (lf 93469494558756) (lf 16980599027) (lf 16980599027))) (node (node (lf 954848892909928580) (lf 1135014320024813612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11584834533905444192282) (lf 7822239228152575868956) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925315) (lf 8117306057544056471560) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 882798990016839722) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521223348365) (lf 1135024766928781398) (lf 88521223348365) (lf 88521223348365)) (node (lf 1477237857281687560) (lf 954857684640268332) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943819) (lf 765688905688498188) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 9002902918560800620594) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 129757136912476) (lf 9739988966106397196292)) (node (lf 15570600072) (lf 9150539902853831098384) (lf 15570600072) (lf 15570600072)) (node (lf 16443416725) (lf 9150593966940080570422) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028069) (lf 9932505108) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 26939175854093) (lf 1008913529116033048) (lf 26939175854093) (lf 26939175854093)) (node (lf 3691405331) (lf 1008889885857742872) (lf 3691405331) (lf 3691405331)) (node (lf 6241820701) (lf 9932890132) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227553884) (lf 8560090981101837107236) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1253401) (lf 1116999921649516590) (lf 1253401) (lf 1253401)) (node (lf 1417373) (lf 1080949679992668188) (lf 1417373) (lf 1417373)) (node (lf 16443580645) (lf 7231925392399170682888) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 9003001993354556440618) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 684626313029550096) (lf 221199) (lf 221199)) (node (lf 6241689613) (lf 8265123224305089069100) (lf 6241689613) (lf 6241689613)) (node (lf 132507057823917) (lf 7231925394598193938444) (lf 132507057823917) (lf 132507057823917)) (node (lf 3547567) (lf 13288128568) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3195219) (lf 7453376426261984362564) (lf 1204363)) (node (lf 6509830161) (lf 6420241635954756255760) (lf 6509830161) (lf 6509830161)) (node (lf 47834460741651) (lf 7822257252446690033710) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040911023) (lf 108861046964236) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131661) (lf 7822122132363240767512) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101255833) (lf 9298239979323086733370) (lf 15101255833) (lf 15101255833)) (node (lf 16577781975) (lf 8117450179329202356244) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 1008892084880957468) (lf 10403094675) (lf 10403094675)) (node (lf 7852204069) (lf 9150666008041444212760) (lf 7852204069) (lf 7852204069)) (node (lf 778327) (lf 6567671468958578475016) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 8707773020082839044132) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 1116999922454822970) (lf 6107144219) (lf 6107144219)) (node (lf 6778691653) (lf 9298167905236374257692) (lf 6778691653) (lf 6778691653)) (node (lf 16577781959) (lf 115457848393736) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 13288128560) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 8560280149878373056580) (lf 9463472261)) (node (lf 1400995) (lf 8264925050528321617936) (lf 1400995) (lf 1400995)) (node (lf 8929206032956583854226) (lf 9298113871936450363438) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507124990184) (lf 8707854071681992327180) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 86321394720907) (lf 107212047974416) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611185293) (lf 8855211858086892765208) (lf 11611185293) (lf 11611185293)) (node (lf 67626072629275) (lf 9150593980134220103758) (lf 67626072629275) (lf 67626072629275)) (node (lf 141303956283625) (lf 9002956945263654748180) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5704491029) (lf 963877534184423468) (lf 5704491029) (lf 5704491029)) (node (lf 135801968418983) (lf 6862972507520915324956) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 7453151213295266594824) (lf 942183) (lf 942183)) (node (lf 1153058960071049438) (lf 107763280150566) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 10477894764999764770828) (lf 1117005970372755534) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217821735768159698950) (lf 7896026213243641315372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016101) (lf 8707529812508821061644) (lf 16712016101) (lf 16712016101)) (node (lf 3162411) (lf 1099008059235991600) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 129755928952906) (lf 11208302727)) (node (lf 15503646887) (lf 9150422809263519252496) (lf 15503646887) (lf 15503646887)) (node (lf 16443416787) (lf 954863182198407222) (lf 16443416787) (lf 16443416787)) (node (lf 9224480056519836713138) (lf 6567788569145960087572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 783709902542848024) (lf 5301985295) (lf 5301985295)) (node (lf 130853629149326) (lf 8264961083723387158552) (lf 130853629149326) (lf 130853629149326)) (node (lf 6241869909) (lf 666607518017028104) (lf 6241869909) (lf 6241869909)) (node (lf 16846315739) (lf 90163711967268) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 878304193596047406) (lf 5838675991) (lf 5838675991)) (node (lf 12550824107) (lf 8855256896282189807644) (lf 12550824107) (lf 12550824107)) (node (lf 8929278100447367282850) (lf 7231889363602151653384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105569) (lf 1062942977796014122) (lf 2105569) (lf 2105569))) (node (node (lf 121506840682637) (lf 1135026965952036954) (lf 121506840682637) (lf 121506840682637)) (node (lf 129206509461643) (lf 1116987273641525292) (lf 129206509461643) (lf 129206509461643)) (node (lf 15772246187) (lf 8560054939110678544396) (lf 15772246187) (lf 15772246187)) (node (lf 3506485) (lf 8707854092572713254962) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9731907719) (lf 3449251) (lf 134156257230956) (lf 9731907719)) (node (lf 90068884478223274941366282) (lf 9298122862643030704144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134704470204565) (lf 9298276005921082507318) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513108) (lf 801722101290909716) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10035172900632860393480) (lf 1134990677303123992) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 102816619585683) (lf 8855364980474223640600) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103322218715) (lf 990882084351082532) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245789) (lf 11006312484) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428900450345598996) (lf 107214598111286) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516155) (lf 8265069172313467502620) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 9002812823478508863496) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 11945787440) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614215221262) (lf 8264825971336519286800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1495254456089477132) (lf 8855446056262632734764) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 9298240007368016167084) (lf 8707664920497642422284) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3293509) (lf 13556596792) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p35316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b32209c529082510462948410882f14a420b4439873210e2131c23d04c50a5e11f8296860f0904183430b84820c2a220c399088110ee1cc843a87930e541e444958a4e1252187c241061d0c261208308861b09041864299847e0a621e3c395078d0f0e1ca83c2878b0e541e243e5872e0f921f3c39707cd10fe1cc843e89a7149426944cf8a4a133a266c5250999134629284d08a47148c29d43cb872a0f2a8bac23f22e943ee12090faa37b012c859447f809e11fa8ddc5770d0146e60bf91b7908a1e3643f878c9e133bec22b8f08a36b185c16f51b3839a084201dc03b074546c62a786809067212c41947e590fe1f928d7c063042146b630b863ca35708a408851a988e2054a8d3c5a10b321b1a1d7c57f075d46962f785f50abd0f2e03585a30795468e07680e900510e8e1c583a2a3431a648cfc169068d10f61cc843ca33b0394866519b833a070a8ccc44f207140ee22b844f207520b63a5851f0982107441a88371136223c420882d0a6207bc24351978e9613b48c59195843221340e187a18fee1e82260c1a30daa10742604f0f8452065272bce571e1a393c2248f0e8a6b146c29a43ad808a0eb28c9c6130c22157a8c8c1690685463e28d874b0a621ab48c6c84510fb21fc43e518b8a3608642768530a3130fac1fc8e2ea30f3b14821844d210510f632e843c9f6f3e7473e844d1f6d10f6096843ca30b1d44880917f0abd460e100820903291f163fa87c4a303048c21f517f8b42167439f517d84420652795c399024610f272bcf2b1caa111472b4f2b88a6113479551018ea244028bdc58d00ae16dc03d917990ba1dde41f877690070e542cb83c68f97200c3e5517781ae0b4a8bac5df01520a5a8b9c7430cce1bd28b8c223018e043a126c23b0b0a09328b7c5670b6d45b616e916b8c3e186c2af5169846e023c1404e3f9552280c05a8ac09c5b1d7c1c34e139c2638b470b83eb1c7d38b67098e2d07d2386a8b3c3d30ace0e8a8b2c23b068e098a716c3ef1c2738b471583f51c25458e026814ea2c3193c3298368a2bf0fc41f69040a2bb08dc04b8280a2b708ec15f91568fff20fc3ff51598b0a1a028abc049049945561bd8682a2a715f43898680a2a31c548a7c46f0d05453609f81c2a29715d42cc912aa29318341c182e701ae0b428a3c88d111e219a8a2c0e5021d450e30685e70c65450628d874d0a6544fe3df87aaa27b44ac3a7873ea277025c13f51398bd2179460151378abe19c42fe433787020cda3bac7750ff544d61ca806501e20f2a181c02921460c0c1a351338a4e05cc01481a7042144c644d87ca8383146c29981c1225f210c896c88f0f3144ae36c86d70abd44a611680e50221034e2eb8622819f033c00780d2a24f027c1f251259f660fac7d251238eb20e1a890d121206a445c8125121a2420fb41f58e36a243417c1fc8e28a23f176c1f283e100421b7c2af511d9b4a0fac6ce511b83ee040a089c22d022544660cf84c2a22f0fcc1f58e14882b14a40788414a22b027c1f351138dbe10c426751119b2236941fc8d26a21f443c81a83f71c6d443e1fa83fb1c294436719907707f240c2885c5750ba61802424c84b109144261168110a20f011c85c8028a20b1b540d1835aa2071b94880c6110e7d43fe29286e70e7d43f61188386a1f71974096830aa1f3039487bc22d021943d6326855f0d2a1a12879c59100b20ef2878c24500f243be3d6877591121dd2876c6170c8143ae0f480d0a1d31d4438c50e78ec61fe2872c7170c05438e06481cb03ae0842430c87710c143860ee810b0191437e3518175068d061e0c681870421437631d86390e7d436e32d86e70619436610c81ff0a621e8c44d88408d731ae435f873ea1af1ad486ac7911096220a869c47702a5434630a8640a19f081410182e10e760d22866c61705c1432e1c0815d0d1e0ce435a90c98fc2226c43c41598db6133a0a9c1590022054a863c09d019143162e190c38d7a1b1439f4645872e430a31fc63f0e661912861c5df01520f92860c55f0c46193c39f50b9823e047410847b7a1721eda20ac6210829426e120909aa17f14a420a4807907e201a85ec72d0c6a2264401c89b10c91d8e3b18802a177200c85cc88710b111fe1c9847e8f7f221c3df50b787de3e5a411c16b04211dae3b5882290b716341dd47658eca216a29fc5b70a7e19ba3ebc76b0fad20163b28804a16b0e4c23a83a887570e4c2c383aa88ff160c23f50b3872615e41d5447f88fe0eb23dcc7b911121f02858c475214b0e4c1d64dcba14a372c2bc8dcea15f221c3db50ad87260eaa3e1c8770f8542ae11d824ca153163c2db50a7824611840ab50a58af6161c70c4783908e181e436878282e705bc0b980288c07181c2a28602a14705c40b68028a143059c0b28028a13f1b6c0d684cea13b17ac05c83fc9ea319042ba86428ee31fac44d888a8edf18343a6851d01ae087c2998841108e1dc43b788350f0621ac261810307e618ca766c1210615382603f8085005103f605a80fc8d130a1416f46838d12151c3414dd79bc2375c1578f509bc30aac154829d1bc137166e28ee9054e3b326c3ce0901f6361a84dc1210ca60c2a84cd09920060fe47f4509987e60fb47f95097847a00742a88262848b08cc1225095847a153c1808262a1271cd4848c06300ce0842847c04702ad) (ReplayFast.packedGroup 6 0x1db41ad815b253f0bcc1a3529d84ae0b841078348a3970a0c0ccc0f1239504ce0998198a5370d34920529980de093c2d28274a52f45ec8e0529584160442949c04507514a462fc8640a51f0384087528da24a3e4a945c5450aaa1a12944c545052949ee144927aa50f010c942c58121554a0e41b8842a503036408152578bca495a8f7c75323dd49fe415927d908214d293dc2ff005149e60d381a91c1149de0619132a4eb069c0d48028a4e705740c15271867a0c2a937c24f069149b641b8814a4d714d48db8184a4c3183406b8841108e44c4303886b229249840814de99bda379c1f48de8a4d31a6c39f526787b649963078404a4c7195c39f5261854e18ca92fc04d215549762db87650f59496e030808aa4b349641fb83f11f2149667cb83ed1f4d495e06b860d10e1495630388470a5d494e0ce86d106b949462ea8292a49f0aa46ee48238a4e208a926c75d0c85492e0a38141005149261348d26a48f20bc24452458ebe44da921c0750209490610f8075247f14d48db8182a30b1d348c29140a45f02d4917523d80960ea291dc2db05c2186c14b52398f1a1e0291bc19d038a48d689688430a5d1ed63da8800a46701d408392318f0614d2917c2e901ae09ec0819149245b44c43be522b811208a49069229841e0652913c6d507b6130a912c085018a044a911d0a30691488606f8406a43f13cc90d521d8dce134a0ccc1990385486e10c82e9016a45048e9884703ee181c0815219858a044a90bc5f70abd485606280c10051484e26984d108561462908c3b3241f1a440b18488a41b0224905c229021948266e68ddd053a37aa903c5470615481602380ca860b1b840d7830506d1480e1f29120a4031e6c3c6817ea3ff1bdc44bc7a1112d47f60738110a3f703948b851f982d20d228fbc29506d147d63a384ef0bd647ce8c291c0a237446c0e251f182be060a8f7c2270a1a148a8f6c1ad09a147ae3058404a3c7168c1e451d38432478a8e7c221029207aa44cd1d30c65219636888990c1a09ec43291310fd6473c1684637836e1b9c26846318c6e1c7c31851e9843247028f3c6f70e4a18ca8f2c0e505bd478e8a0912f0389478607291b4a3bf06740e251dd813e03428edc1c523b344bc8e051d78c160ecc20351d5a25a1e2a8e9d1cd0a6947461ed83b32095473e0fb835ca39b212443747878f0e04128e5c62105bd47262f082c6a38f15e41d351c5820e1e76303879ca3870fb478551858dee45ee43a8842a2ef1f143d2516781ae04128afc76d1081452e1128386a287016c02e8210a277002c3d1513784560e1a438c1030c661e1e3c38870a23f185420b483f8d9e20fa88cc0d9020944363a384f3238144062258e74a1fb34c42278d5aa1e321ac31950e38c2e0b72870c7f3109943663f5835aa19704b432e830c914b08f48c248a3808e438a450c57d226d227e28d90d88a7f159429f476f89b21dba416c68d105922761e8917a838308640e0489b806243c2298c74b0a6122663a29142911f0d44865488da21e443207ec21701f9130628e84c091130fcc8af48878066459a43fc6d9220121de1c1917690db08f48a5485b8b9a44ea425c75d0c8120fe28e9118907b1d6c87e47f7871a216a1eec03f21c10ef61cb911e85a30e0c1684281846e0a0213fc23704fd0e3e1c783dc876f0e341db4359871a0ef219cc3810671095611a825484a708d41294251846a0942169c38305a50cee1c0833a866b0e0419a433387020cca17ec37f06b10b561c182d4847308e417e4425872210921dcc38d07710eee1c683ba877f0e341df442187221082214c3910851108e1c884228987147426144058a4210123ccc7f70f311fce3fb87f28fd31fdc3f447938fee1e4a3c3c7f70f0d07fe42581fe8f3f212c3cf481b9096206a406c84b10791e1642587848feb212c406479190961e423dac7f50f691de63fa8778801720fc005477b907e1dea435c86d10d5206643688188f9321b43e4482790fe209a3eec87f0fb920be43f882e90eb223c4464837911e20da408c88f10211fb644787ec8fb7223c3ed484f9136213a3b6c89b0ed920d644d88349057226c41548139136204a3f5c89b0fd51f8644d87e090c7218c43a41a590ee0692407c877101d1f5643b87d48fa722243e947a7910e1e9a3b0c8870ec12076443881c8e5b22843964857914a1cb242ac89d0e59214e451872c90a3227c396484f91321cb22a0c8530a811ea642885408f4f213c2a047a590ae15023d1c8550a8107fe3d381fe8f331ea40ff47958f4a07fa3b6c7a303fd06963ca81a480171db400547698ed2002a3b3c76700151d863b0800a8a67086428d85331086223c3cc819d0386223436886f51082226c3f5831b06b50d5e1bf835686b70dfc1ad435d86fe0d72243c51f090d122628f8488880f148420344278722109a8e0c51b0a6114b628d852c8a5f146c29743af87260eba1d6c393075905662928158a37f08c47165181873246028abc23b22ad450610f9140a2bb17348ae5145845a451288ac3972229436e12090daa20b0dfc8825127872e449a879c38d21e5444e2929112a16b012c85650b18af242c284fc507213d3b3602790b4883314a420c4291847e0a4214ac23f05290a4e11f82928997149426543a987260ea21d3c393074d0f8e1cb83e287c30e5c1f0453b8482)) (q (ReplayFast.packedGroup 6 0x4e4c14853b78a9a17f29dac0410322022a9d9c15f262e4ec686a817ea75f174c89353ad8afa1c4433f53ab898a10e29d4c05700f54e9e2aa8680a74b003400c8154a747015c0bc807aa7430c24183854f0032098a9cfc54d04c54e762ef80a905314e6e31385b4a733046432484248edf068c36a876ea1df43bc12253978a42037c0ff53958b4601ac13153938a9a005c13153918ba644529c7c08b271b005c065538b8d4e12d29c4c48b07910ede2c683b6a70f131488a538580c20f229c1c583074d4e063f3879102fd11e623c83a6a6ff194433f537d8ba617f2858c57926c1218602790b08bdb21842f6537b80a2161c85253798ca60c229bbc5810586455a9bac5770d094dce0f2908ea6e319443888686a6df0274148536d87a216341acc05706b14dae1e6858d22dd4da624593678b2e0f229b2c64b023610929b1c12302a90eb62c1847307594d8602290aca6bf19448c052a98c1a4aa276ac37f0da2213a3dac7b504893b4e76983cd1da910de2a783c7086d4d7611f823d05b910de21b8494a6b71d7489b53598eae170431e52638cb6498a19ac68f05ea0d3c19a53578da21bda9aace8f201e0c8c77f46898052468c344476f85ce1dba9a9c0b7042e07129a8c75b269f08bc291534d85be0b84143825b0abd4d2e34686aca69318341738634a4cb037c93253478d1a057c24452d389b61b3c886c74704324b0c8864831843e036496985348e3f0364418882b10322104203871f26751b9e0db86e7099d4b163a392c4a68b087403a926a8337038407180288107020c03e8028816302c40cd81c4a6870674368835aa55f08c495753418e8e136c8e0533f89b20f6c82d533d842e2104423876d0c0e06ec07f5281843e4a0299dc21f0a694ce6348816306714cde1169122a66b09ec929533389e60712998c15f0d1a121a997c4fb23fd3e8e3f688549f333e8c1e78f98a65b45ec37d532b8a6a3b9c3f4884ca20f027411f9106a65308640cf84dd23b5419e1a890669dcf0d440ae868f067137be6f782af055a3b9a6f7cdef0556373a993d3271bca0aac6e45327855e0ab476f53259c1a0aa47834fbd9e663ef41548e42a6472f6c55e8bff178616c44474bfda6422ff426e8b3aa643136c2798b32a63f179c37d531d82ea125298dc4db15554c6610e8182a62f1a34358531582ba057c5df506782ba4c0a095ce13111240a41fc9066824f04ac0938210a6271b448fa53118bd21794604530f885612ca986c4ef09e213645cc530b9586179455f53098bd617a4590530789de13c4555530589de13c42748b8aa6071d2c91fc21d247d4c063998386a5ff07d40be41ab83560842939c07524e549c684a9270a5fb1d342f386cf09b61bda97dc62101e2105a95bc163256d4be62ea8294a5ef0a54050809d021d4bd63298684a237085c3c2879f22354b7605b8217246344343b4c78302050bee0a1814b00510be617d82f90ed21dac21351c5843e48c40825185807e03228afd1c5037d05ee28d815f22be14d207cc19d06fe085c07c81bf01ee03ec3ca878d02f503e63cd87970f1a1db407c817a98bb31748c292dca5e7015412a52b98c424ae2977c075030546161b6918506ee179437586031f654b7e2ee8296a30b1794174918509de0ddc8df8c00a30b46fc174837717a630043689184a5bb31741b691bf193a1b4466b821f23ea0ddc6024c5da5ba31749758a1b25de297c27d85e50e8a1bac10c91d3108644b443a92df0df54bc60e181f502f54b7e50d836b019e180c51980bb25be0722977c4fb0bca1d1436886f7112a21248e992eba37e2a22970c135042a070a8e9c2192219317696e8c5d237e474a963c6cf0ded474e97091d325d54aa61738632a3a74b8496386eb0bca02dc8e9836b019e180c6f851d3842e1d1417492a9228246148e9884510861c8c0fa87e5225a21d41b581c90df62f1c190831b066d4bb61738b4ea58f4b1c975cb9d21e20dac59c52c78dd6179405b92ad06d6033c30192c71be1317696e91bf18b94ba63c887e6a5cf48040e452e5826a0bd4953c6d1033a0d6c95381c298bb3174970c4ef09f62e7262ec74525ce087c8a092e125ca21144218c5d16d61f9489688750bca02dc8c286fb039207143918321063607d419b52e78e8a2e7464c82170bca02dc8ff52e1843e45044218847225a181c97092e516d602dc88d52e58da24b8e2f291f2a5c31d1417392ad169e14cc61352dda5b62a345d092dd193a13ec05b82170dd61d1c8868843225a21d40e4836b019e180c60285eb0df64b7e1908e0ca5bb4b6496dd1bf19ad4b663a38532a1b71cdc86d8346a5af010404552d5a286022a969c40525a3206442352cf85ea3dea966c2f522094b2e275821d25894b060b192c0a593048418352c785ce0ba45da52c5a3824b0e8bd86f4a583147c1bf869105ea0cdc3f48856a57f036406b8c36a3e71d1c8f952bda3460b8295dc399072e133295cc0f105c14ade3488336a56b10548ba8198a56700640a751d5a3aa06fa438c745042e179c05a8870a48f491c40b52b183620842957c75f0a454ab61c387310e664a72955c89703894aa6174836b18014a9e3cf87f08f9b1fb43e651ff833a1b448ff81c4a473061491c80fea54b1e343ca50f18bce0ba43a39141230a211c39290f0a547011c064453389e614ca950c37f0fd6) (q (ReplayFast.packedGroup 6 0x712a26c74b262d49fe3a5821d24fe4cc2a25c3cd007551260f1809d05724a8aa23c6530d0151161af8346a887003c85553a3805e4e8aa20c177096550fe0908156a87b078c951543b8b0e42d2a1cd0af0ee550de02381e3029d50d62aa85470c0950ce04e8294a86304840f18477211d50be0f1908e90131de440452078242481c92f542d86160da266accd5174550ae3358cc8a8530ca43ee87ee99ab335426e8cd8a84f04840a75425806a15a41548244a847163c02a8252a77b0f4c9de54218baa0a5aa0fd2a502f950760078296a38b03648e243af809e0ebaa0dc5d50bfd47368e68632a833194ca0bc1210619505602190aaa82708743a591c12823463435a540f82be08743a3940da37247029fdc2bf27f5502e1bd8510a773150c9dc54098afe42d2a03c57f280b11b41d35403858242aaa00c01722c94ffe329830c8757005c06440dd80a20eaa06dc0db01ba1d829fec87d0d694fee2c29156a7f30de49f94b11809e11d40aa43b5876a4fe458884f3162d4fe626e84e716394fde39a8207070d4fd61a48308a7e7013412653f1a3824fbe8e68634a7db1b547d192cca7d707bc29a53e98baa180c1b78296a7cb0b2c129531b8242458a92cc2c123c7160492f4f6d8ba60f8278fc061078937a63a386fa9ad30b140674d57a4b237a26a9c4ef0d6235268c691c09a8b08f411d826e954701ac8f145e38a3613ac3328531084f463435843b595464c6c5524091808a01446aa8f6d06460242119c05904a502467b6804500a2013c87e800f009e011404883b50bc63db42b88649000e110c01582450f56207421384b707ce34fc25c82328bc7046402780450bc63db21dac29b054635a469a40919eda001c022804f1a92024408c8d3f07e208ce2368d448123001c7b68d490aaa1924221804500a2013c0158011001a354c6988d3f046615c404883b50f5643f4186835f1a6a0a8c12243b58a9a17141c8881d0f4e1d842128483076a3c7a6a9c0071eda0c8c02880451a92354c1f88d56a27f1fb41ad4d49802200ac0278051008a35226abc46d1aad35266a490fda1fa0c6418d8d30a1fb34dc1918d4e9a93155418683551a9234c41908d509a93177c2e983230ae2352469a82af227d3db602280511ab6013c6a5831d1b193c7e1e48d3c9ad30d7c14b4007800e0e9a3d9c6db09951dee2ea82bb0c090e962ea8600817b15a412240af8ba60f9203bc5df07cd001e025804500a2013c0158011001e00342b085470b0615fc1d28579015e001c22780771b5e43f46b48d2e80ef003400780110056001c03b844f1ed901de006800f002200ac003844f1e52003400780110056001c227907f001a003c008802b000e158415782450f661ddc3bd844f1e3e04ec09f8077000a02f278fc0fb1f69001e2a38561000e4f92412c4b51ffa1d5c39f4007904a36ec78f8eb91d7615142b085431ca6001c75553e78a2206b428c45398a221464004c1ad09a5001e15782450f5620743b1864907ce0f9425b840107760024003853880130abc12287ab0ec610041dd84b7103a192400485398852120c1e48ea480130abc12287ab0ec610041dd8447001214e47524ffd896a1a5c2564539855e09143d9877b0a4a1ddc1e4840b08123ad426484c70922123c108873f0a723ff407d8e769ffb02f403b81b902ee14643a784b49e3f0fcc75c4d1d82ee12d2057c02b001e00349f380af104a36ec68e8ecb1cb60c7c74a4f1586be0c3268ec5450ac2150c7298ebb1a3a0fcc7554d1d8c920abc12287ab103a1d8c1f383e5096e10042138421000e120c1e493e91d49269618c8e84904b34c46a585e3863e34e2057c5470a8a0044007800d023202bc32485e30646356468e89a5104a1f1418d8d4f061a0d541af90051a99269621384b707ce0fcc6a945e39ffa178c191885f86363bca1ddc58d07a2015c1dd45e38a86158419186490232151c2a2839106420c349f58809104a217c2128427090612dc1e483e71e2a16341e88057077616d44d283db0f4a178c78f4f159e320fcc78a53eb86aa1f14783900506be3b42802c5c9054e45a27fec32306423722057c0af1ed93f662c683d10b6d3db66e9831d1c1d02be0578f37063a4072057c5470ac200ac00880af1ab635a615783171afe0c341aa835f227e35a2057c5470a8a15842a18f29023200ac007800d04660abc122831d0f561ecc40e8777062e02bc02b8ffd0792120c21184b707ce0fcc80240af903a1d8c0158011001e00341c88761011e02447ec830d015e0f447b683c90906108c25b83e720093db61af8f6c815f02bc03c4fd9801e00347ec83e707ca12dc200842309060f247eb93e987a21fda9f3c5470ac200ac00893e527ce3cd418e901aa7cf0c8c1908f04a7cb3b1c7648e591b7a0abc18c8e87061a0d541af8e6b227f1724122913f22d14f8e351931ca7c3005c1f253df806a00c469153dd808e055c9edc01f01a146062629180a7b3007c06653d78ba618129b8c57d26e14f562388516a7a742bc12953d1802e03329c7c03f271d4f3e008801f01954f3616582eca7970abc122517980f245e42da53c98b1a16d29e3c05f27694f162bb847321494f0e0f180d0a7831b0c2e1477580660e8c3ba8078a77f116c26853bd806620043fd87790eca01ec1a8916ea7771a14353916ea773153430253938526) (ReplayFast.packedGroup 6 0x1cec8df838729d644dc5ff8203044a28c455f9535180a1d2c833933b178a21140b88349068e1f740458269008a1624a749532aa6b2cdc55f87330e7616fc36390d3026a394aa99c2f30cc20c9aa98c73304ee16fc60294e91dfd54be3a186670d6154b61d98bf2aa57373407d8d54aa531d2ca93c21d0a690eae00683aaaa4b169435a47b984961ccca8685770f720e1ca758205045616fc13494b31dfe540416d923b06be548e79483151de51ee6125950d0af215dc399838729d608ac2df826d1dfe1ee4a80d4db06a6542a3dcc62104b251e478b87b917bd3cce77d95011aa13c667998f19079a3c42a90c1e3019d547e0e880c8a9a7011ca69551d82ba48faa8dc9ef145e0874a67551985ce01d4556551787d63c723dcca251e52355433380fb17c23f8c6e642538f72094aa8ac7bd100e43caa79d4f315655436a868f26aa270fcc202551188da48f2a87c09b03a20342a86c6271e49542e4f7950985ce2ab2a83cba705ce2882a59c00f29655376a6e8a24aa0b356c1e78f1a9e2f355478583cf1e2d540e02b8774aa030f3c77e54f397be223c5dc424b8e661cec2c2857b29e6092c3638387180a08ac1128abf166e0d4c09a901b1d26199c8d49459180d18ae3a594ce849753cc315857b0b0a161c399873b0d8e46fc1c394eb040608ac112824b2a02540c4f782e7155a402c1a794cb155d540e1a98ff1019e0fe470555018c5228cca6d8c0115822ce409a9501069a532c5e355019d26534c70580fb24d553fe0f38152a9fb0864a6754fb826a53e68dc8534a9ef0ecc24454f586de0c32a79c62b0e66189ca7385850c4e15ec39d87330d8e3014a7494f3237e0e1c5ff82250e962cdc09a926aa9e7189c39994e70e6646fc1c394eb17fe084c1128a310e962cdc07d81350a6a2114421878d225a53c60bf81f5037d3f8e1bd80ce8c5715ec2c287330e7618ac36390191fc63014a74c35329cf44dc55f4fe38e6653ac2bd8585211a1cec39986c72032151ca708e43070e44dc1018fe306920994a748dad01f60d4c4f74fe3862a0c847f1853b1d8d36be85c814e910352e4440462b8e6618aca7585850af61cec39986c7180a36bc0378265237e0e1c89b8bff04062afca72c34920ce2f126d7ca310af6161439d87330d8e301412594e529ce1aac6d754e58e660e1c89b81dd157e534ca728b36a9df083c086502387a20f4c81154ed8a121c62315c7330c5653ae11683868c5715ec2c2873b0e661b1c31591bf070e44dc101822529d601bc132834929da16c45dc8bdb20ce2acaa76cb3918022b045e38135069a49aaa75c7330b0a15eca7091370e761b1ca4894e329d328cca6d8ac104ae2f1c1a694e79b1603ec70654e586a604d474a54e3a01a1aac83f54e18e660e1ca6fc1dd019d53761738baaa9b728cca6cc2e71769535e71b80fb1b4953565db82e714692fb65f7866717d9534e0f1814f003e0322973c135042a4b9aa68c1e9019d36be72380fb1b5d533ea088534a99b05d4a65c2570691532612b91f8a98f04ec59754c588de12d29fed3fd0a69530e34786b4a7fb211434793fca983018440154bfa31a14d2a5ec7490d1e18b435a887d10d152ee42394b990d618b2a5bc2d90c4552d604e80cca967005c04554b18cda19ac60454af8402082c08654ada09241ac1f68e46a8730154a11943900f152ae01f80cca95301841e3549f84460432a3dc01705294e6e16c8292834f069c0974689a6ba1a229a6d16b269949ae10e926a82f708740bd526185d24982919c21b24650c0e2ad83028bc71d0c2f152718ac64e6a7dec06724e137be6f78fbca63f1d1498f533384324cca965c747259549ce10d9272a8e3164ca3d546b843251aa3b4c21f0ed1514e26e9452a79700d49e5544b8ace512a9cbc383272d499e06f9266a44f068c91345318a3614c29efc2a7293d4dc62329370a6bf1d741c3417182e251c298ec6a3263902f601880bc910f00f49ef438b8716221a42dc23710b511ae235935ea94f039c88f509f8a4a427aa52c2010416043aa51c013002a464aa50c04b23b9527e04785c904fd527626283e6a93701340f38156a93342e40ab5497808206440aa54958b26165439f548b8a0a522aa49c68f066d5246136948f8af609d2a46c09d01320b7a968d1c125a2101aa45c42b290d52263a685e5265b4cb48e95487835a133aa42c31d0642356aa41c73b0e72197c8c954818aa215242e1547f80d20f12a3ec209040607aa21bc01902de10daa3dc5cf0aea157aa3cc59b078d51de0328210a8e309741a4546f88a2115c7604d8f9b1e51bca3883d1206551bea378d909b1f51dca378d8ea8ef51c48105475879a3c5aa39d053079a41f27ebc58f04a526964d2831706463f724d2c9a51d753aa67eb8319062e3aa27ebce8306463f5a7f2d4731fca0c8c743547386320c5c764547187a60f3c827546f9b460f346cc546da4c60c32294c52901ce084298ec45f263951ae26e91c091df23bc478855ea8d3086c10e8a88a8cf313406b8a88a8cb0bd419454639d6a3c8c1919078a8c318642af476985ce035c3b491408c67179c3a28632a8bf03643058406a8bb029c26483e6a8b7027414b54598e661ce438c52b18a4a4ac2a2bc759226d48ae110922b0112030c05f9455a1420652a29c19f289d514610c81c2a683087c9a0544f8432)))) (q (q (ReplayFast.packedGroup 6 0x55daac9c1f50381560e0ae9492ab0308648ef557b8e96544aabbc3b30d1a1222a8dc87510f5544e10e932aa9d31d3429a4ef18e9a14b272ccfe51cb13aa67548ef0a3ab08548ea817ea9cb0864a71c4f123b553860fd8406911f16c444754d78b624352a2ad5811b494a9634783510d6943563a694bb0a694266952817e9c1b43540c14e05a132383470083eb1c094c3e98784b49cd3152c2a4945480a7014c443c73329d50efe2c883be8b670b2c42d458983064354358424baa2603fa029c24b29c2151439985b30c42014c1558de105520a4c14a913706da0d7c007801f1bfe053cabb405380a61ccc39d8a3117ba44dc55f8075110e46fc1c38bff040616242df826929ca30122c4c0530c421ccc1c38225166e44dc55f82030a8a221ca598295048615842a1873b29ae09bc02f826301160d1c008802b0082011412285890f564ffc3df8355026a36ec8028e68a9af1ccc89b824304de017c0458041201a0c7475c488780a628c412182770af21ccc89b8bdd157e01d488845b38496538444385b29e8b05d41a445b38496538402985b30b7e30142bb85450a86188c16485610e663d14a8d94e91c0d3d1ea7182448b67092ca7085b300a63d1c2a194a917ba151431182c90ac2535ca8dd3cb29c71ebc3ea82eca9af1ccc39d8e1f1c6a381c1e68e150b061b1c71c86ab18093d1eac6824a8b67014c5188bdd0ac2150c83d8e3729ae5094a5487ad20a21d942c683cd0b6640d42c194e280a7014c443c2a9055638da029c733226e1cec02985a50aee16fc7a38629110e01bc13491bf070e080c1a4957b0c42536ca83868f2b060b9c4f783512a3555ee3998387040a52cc2a285610a86188ca5482c905b648ec1af958f27961eac857957b2b230c7c1888fdcab1f38e47b9c31f1c0d221e2b080530af2221c12287af0faa3d1c2df8733226e090c39d8f73237e0e1c1019121111a1024ab354f388e253fa7b9c6290af215142a1862305920bac7b980fb22213dce2df85790b4a1ccc89b8d271c2a09b4127825704b253cca3c8e1e9e8f014c2bb8f45a0fe0c7c80640538e6644dc2b0958d00a63d1c9e587ab0f7e42bc31394b30a8a563c31082951ee64f7c1658f4507f2017ca769032ab1f15142a1862329520b2482793df1ee60b641198f449e8f189c71a4053a0f656343999137048638dc0298f472b130114045805f04dd3d1e2a190352b1252a420483ed20bd014e71b94250f5642bc39991372b1a52cc51294dd05ce1884ac780450116014c02f8fd71e8d563e2a29202a9e70f3ca79558d848609da447c749111d4f4e9e987aaab1700640455589a06a41ec1e69050ab0f390c69683d11c49561617a8a22ab072ab48338bb0a0af1a3c0ae8094a08b2eec5df83b328bd36b66d69045079e415a2f6c5ed0f5d560681a83cf20a155fe10f85352afb1e0c07f557b9e7a3fdc119c591046555e67f58d85079e3fdaabbc3171b7d55060949540a1fb090c87e8d4b062e35faabad54509a1071e0e381ed039144d633387450f361e7c43e889522e61bec3919134a913199ca4441858d6e220c3c88181830a07bc0c05573816e537aab8c13f232d4bc610b84f323a6537c422884301f61e3489692f0aadf07d40e1556d892a106c22c556b85e60ca2ab2c88b0de5557e2799559a3a645ec98f54df89e6474c89781c8a26b189c35743cb879644d416d5445878e03b416d424b8e661cec125955f070e53ac89b82032aca537c3db9559273609bc1a485bf2ad14e6e2a285430e76017c16c939b288a098aab2c733070e080c89b94eb0e7616142bd82650d8e0d24a6f95652ad355741749552aacf12d4259845b0929559670382ad2019558e1508ed0aac306bc704555f849615142a187330e76537c1c394eb040608aca48955f0af61edc16c939b052a0d7c00b834704c5557ea4887330e7609dc2c286c72802555caaf955304ae550c1a98c5198a20b8c546555f85d20b94aae825714860d4c4f8555daaba0d4c1a789f2aabb294c1a68a02a80315142a1873b05b24e6c1af94010529555eaab8e0d053e3d7aaadce0f055a4072aacd3271e0d555e15682a11bb5537e399838729d6537aaaaca09026a27c2aa9d55306a60d3c570555398f60d3458f5551a01a189c8054dc3a032362c1e98ff28f6f370c3db554f9b620c6c6e3554d88da0ea278dc31b1c913bc678d8e5106363bc2aa5cc5305c62a3aa8fc09b2a3d552604f80ccaa8f516c1b690c6a9db011404552d5a96600fca8f94b30e7a00fc1ee92d4835306a40d9837ca1af3c9c1568dcc9db7039c8844ed38d1e435c9394dd19da63b623dbcedb053e37422dac58f28461edc2da4d4d854235326e1c2ad0542370aa15d0fd1ab5317679382a11dad1d9e39c873329d9109e33384270a69069633393168273199ca15411798ba337204ac6670e860364290821b0d62220c43c8791103607fc76a884f02fe060c2028117012a1b3c09a813900e206943b35545836e06b41be554394020b8c5694c2f80d212441e44a6794ce0b8c617554186c20c32a9ec21d2a7954fe0ae929aaa7b1a3c0ae874b0a6a2114a9cc78d0fca21f4a9c553b8da24b02a1cc02f287154e6a49817f06361ac2a9bc627206954d617a9492aa67199c83f546f9d4251bc76455319d72189c75b47b9827619ac196424b84961ee4a98806f0e66) (ReplayFast.packedGroup 6 0x14c2fa83530c2e151c2a287390e6604d4ae3836f052637843db85850e3213540e3879b0fba1ee4192956d0ece30aaab6cc1505ea308aa07cb41026a30cca00c7430cce48d62f584fb038e225c37d478384360bb417180530b7a185430b923500ea18fc2be85f52b66500495f8c55017213bc07f87470f064702a00c075280148d610d82ed05c6014c91a956d281e572aab6c61706da0dec112956d22464c4c613540f84360b8c2de86150c2e04d4a0780b52b9255b4ae092bf09e203fc3ce81c6a81f04d410d80fb281d572e30b8b40ab9304d4a6f556d8c2e30ca91ac2ed247248d4a00c21b08b2211c3038353260607ec05c80fea4731ccc8a5523580de0bb4067821b08b2210c43a82e300a616f430b873306a6570c4148b51070e09dca4885f504065004aab48298e9617ac33384ef0df5209e10d80b5026a48e222cc74b0a690bb6399914b00a6185422c95cb05da035c2de8827107a2af2413ca930a861cec2958829158256cc89195c10cc2161433d8277040612b45618ab7295212548e984f3027e209a414ca93156a18243a5933b1082204c20380cf016e1e86abf83d11c691166ae582ed246a01d4399956d229611623c9c7e12b99116610d80530b7a185441e85430e762cd460081352b66448cae086610b0a19ec13b8203095a300c5f494a909f2125420d845910521e843c992ff229955b6399914b00a655b441e8b34aadb0d4c03a821b01ae04d40c0878f0c0e02dc07f52358e66452cae582ed01ae014c2de86150c7e48d42fa8b2d16765724ab64827883621144138458aadb14ac03a821b0c121cec3a394bd26762cb459c8845108256cc89188271026198433d8203095a101ca638b2f076213acab655cbab962acaae7c01f003203ca09ec057039204cc09e87610ee64ea2ae5c7332296572aae6c7eb06660b2c17e55cb80a62cac91a883d17b5572629585470e721ccc304873b06a61d2ca9e8831164e0f641ed8b33070e080410184d109a60d1c22d812d29ea1462ae3c7330e760e1c6db836f0406505c1a35235826a02dc2789234a4ab495407f5235843648d2ae2d1b90a5d570e1a9874b285556fe09a821b29be03eca5e42ed80a6189417687d30f5a16f4adf863eab8319dcad95593826a0d4c3a5959329f155ce10d81352ae556fe2de86170ac215f42c0857f0bea56cc5db8bb50cce3ca481b803d048956b63368ebaa97b04d48e984f3108a210c3c6912d02fa07d4a28540f89e248d691a81c8a737134c22d85188497210442388130c0e092a996d23528a13bde27881350dd6474ca078841108628ac409912d24ca499ca2883d9145a065c9094b13a52e37a257fc74b0cce4cb2029c733226e221c9cd94bd157e014c2c085750afa178439c86091402550c3108aff2b663bdc29080d9163e554c57083810d1e56fcad68b210e86199c358888310f221ec40d884f10ea101436786fb07b22c4c26a9574ab7f280455f8b190c060dec55380cf09e202d438b8e32a97b1ccca7595bf05d20b94029857d0aea56cc3999137273616042f08609140627dc4f88ef72ad252f44f955bf8e6653ac39991372736014c2be85752b662b0455985810bc218244f782e7155a3bdc557834f29794cb6279932cab7b04d409d8b86a98f04d4a6355bb978a419c60255b998020d445e15439a87253e2ab2c60906da0dec52d8a8b0da23b543339564a857087429a8843225a04d4a7c926b03ea03ec0df53ed87024fb28cad19523813f966288c049e6b56e45ff4ef784ae09ba72ccedd053e374a4d2cfe51cb23bdc79a485f934a3ca442f8e5280f3015c9b6880900f143f687e942aab57294452e815d2a694e6ead5939aab6b199c3a1878b0f2221d444195958de61c8c358539b910e56540bb80530b0215d42be85e10a8e1cccad995b52b7609dc137838725aa080c9cd95691bb556ee2a380530aea160444381770e661cec0b88277070e022c1018011068e53d43014ddbab76372414e8ddaab770aa414f8ed0ab732a1c1718c4aab6f28641718b4cab6b05dc399873b17ba2ffc5188c05043a01d43a5906704ee14d45e28387108605c4101822510ea022c1a38b37002253d460384f32b63199c37d54bd8b6252f2ad1cd271c6a0f4c70a559d826a05fa77bc31b06463bdaacdc667180556560bb80530afe16042ba857d0a86568c037888725aa566cad895b329b61884a5491bf2b3a536c310873304de0e1c16c82251e4a56d4aca82a91c6956d6a348a3318022f1c5f38b390a361d3429a838102ba0364422933d0f1a05f2ad9c7330e761b1aad8c7330e7609bc363825729b7536cad7c2e505d2290aad6c717255d566e02985e10aea1604ad188872b3656ae02990e5255d541ea838a3785ca0ba451b559b80de56acacd95ad05d22f6c8338bb8ab5b29248338a64ab3756ac304959b049e09baad5c7330c1209bc1c38257042656a4a6b94dda9ba28ee17282e9147556a6ad482e905ce2ec2ad4ca3f05ca28baa8ad5150465569e3359186ab4b0dec30155a380a656862c0857504ed567e28492aeab3b29a41748bdeab37223cacd82e9149e0874a6b559b94422f0c10d94d6a8eb1d1c27591c0a48f491c2034f25a8ea3c927d1cfa305f956663559302a1ab087486a5597873a13dc70b5595a8ea0a747b483cd1ec951cea399036a8eb51d4785557782be)) (q (ReplayFast.packedGroup 6 0x10c4a4349438a12148a039d1bf00e5223e09f80b71b811fd643e95eb0cc24c5a25ec13b0cd63762036c25900d9106e0ae821d069a53ea1a5c257083605d4a54834b01b64f8a20dc0e504ae09c48ab90ab021a003c101923b06020d2a1ebc04702a10bdea1c94c281b709041cc865d0abd01ce30d861f0c42014c39986090e7644dc867841b097a2af45f18bc32bea14841c0815d00e64cdc8918a2f0426080c112807501b257f459a8f75092a10b421a8be917ee04dc0cf941e80e72af45e1815d1286251c1648c012b7216c43a4888f2986220c43c87910fea206c3f0927329260bac3e890af04660bdc20383d700e6036a25ec41b219e1ccc89b861b0c3e18840298609097a4cdc89182032bfa2f0455a8aaf2bf227bc06c8bd5248e2ae25eac74d0c121cec24a843515760f6c4184bc1a246084c99b874d0a6a2114420882f10262f045ea8a27144248445154bd5a62a1d34920834d20892f0689182130e9a14d4422878d0e66089499b913709322ef60a994c71d1e2ef40be8075177f0d345104bbd83ea0574593932d177912f639991370966185c30f80530b861ccc30d86210e76121e89b83871a8a080cafe8495073212d4216855e8837106c5ed8733226e1d3455990cf17720d3499b8a2522460894a158b2a88372f6c5ea8621219e1ccc89b86090a361d3425e8bf515822f9c5e3815f043a0e043488535108a2104417884f090e106c5df94eb14652efe28d87390c120364418876d07b212fc0cb84d317f512f639994eb0e9a2f5431090cf0e6644dc25e851b0e72182455a8aaf13de2ae41c081630d1e087c06c85351062211442083d9105e213c3b68487097e065c20d8bbb89a62aea25ec74d17aa18848678733043a14d4422887d070e08041129299043a14d4421912d0e7218245dd8bbf14422c9c93f883108360f642698bc1097212f409a81c2a19f4ab412b90ce97ab188439991370c36187c029873b299a57ec99b91230426080c11295fd17b61d345ea55fda9520f1c0068259215609b25eac51b092a0e6429a893117aa2acc5dc8a25165621042af838102ba036421a876d033e2f62afdcbdf17b657ec39d94cd0e6644dc3108ab329d61d2410e8535108a210443e88132bfa4a661a8951320ce4a64a6155fd9442517c5dd55fb97b6120c16495150e921ceca668733226e2acca898bb8abf3235c46c855eabef254c4aa855e926b24d449b855eabeb25144a4855e927324e449d855eabd71a440b187390e7620bc3f295eaa373087409b91b9231557ce9238bf2abe34f8c1cc842d22d557be21684b4abdb531c55b813f152557ae24392b708360bcc32f46b786f62b0a359c6b70e3a1acaaf4c7150d0522ce45a88b30abd3dd69238bf098bb3dd462e55e38e8e578aaf3c121027b11c4a4d4053827a4d6c0294fa385ea3e8aaf2c7e12925578e277852cabc31d2c333852d2bbf2114421887d10ea1ac43919172abbb13bc2748beea65b0864276932cabb702ec99455d981420a52aebccb90cd632aa936d22724da499aaeac135167254f45934b63974a54f45b155d389a6082424a55d1817656027bac2ab1ee957366278c552a7a306aae5d3370969571e42180bb225a5602ae0d12d28a1491e0b19246ab2b1bd4ac9c8970385555e333866d1879503e3368eca9eeb3dd414e8f26a8030db457942fd8da20bf294bd29726ad4efe9df84d2a763199caca524787661a4492352d188b6134a965c7e5066d499605d95c8a46b199c6a951d582ba1d1c91f4ef7a0163fdc1e68fea827b221c09e4de184324ff26a9c74309de087446dd2c50e46354a413c29d1acd1ede14987a19bc21eda3b3c05f0115178e10e85e30cca1c8c965435d8a0e47b209ec8db00a6209c3d0813d0ece20f4501946915120d741b6837b14be4c4c548435d9512280ca348a1b017604d427895c9038e2a443cb912d06de1fac4218a5f238209ec0ce871b06b91d9e029883d0ecd37669d886b093fb02ec09a92348ecf236c3d0813d00a6185439c87330ece27e44ff8829229627b2414c74b043202ec27891c11082210c409912d10ea499493381c7289e20a41ec89fd027e065c50284d10a0627ea3b3c73322960d4c46d87a1027a014c30b85450e661cec0678767070e080c1a38dd906be0a4a6eccddb0b02555a3b3c0cf0c2e151c2a28767142e293c05d813528022a2c1b782930612296c13d82f51bb11d9e1a9821d2a7a1d9c50548db80a6209c3d0813d11b628ca46fc6d12541209e2de882691b7185451389ef107a0d4c39c87330e7628bc10e953d08b228844208813070e499c93282010406089451683d9068e281c26990cb1dee0dbc51a47a1827a014c30b89f1143e20f42de8617147e1e844138a428f43087430b923914121d9e05d84f12b250bb609a9400827b0bb417180530b7a185c3b3813d104e2b5209ec2ed05c6014c30b87670b7a04f441e8ad0827b185430b8acb01b202e446d88df0c12087c3a58783152a033c278813d0f424b423c1c36d06f62b1c9898ad6827b087c06c80b909e24b448e08843108e44b430380b1027a03fa3b3c2ed05c6014c3c18767107a16f430b8c4d104f18fc2be95b28ecf1e0c176876705c6014c30b873306a6452c03a80b90f7220f45a547b9904e04d40fb81fb23a91d9e399914b0f060bb417180cf0172014c30b940f1682) (q (ReplayFast.packedGroup 6 0x28c410d80d700ea448c55c8203044a2ffc59b851b17ca187430c855f09322fcc0af8d99178a146c10d834d026a52f407c8c07248f0dbc5e84d9997660e0c0b88349068e42545e88135033a507a5f2cbdd176618245f28d99178a491c24c8bf29b332f945ee8a31157e448c10180750e721cf4399873b02e20d24a3c917f0c46034c2e78d9925aa022c02291209b33366424c952ca847508c99b817aa84707245f58abf02f628c48918ab9044a2ffca06cb37272f2f7468ec4ed026e086c03a852f1a3a210c0fa95c0a48f037c9235321847a08ec1364435886a197a0bdc17b0e6644da978c15d28ca0bd43c987d8906f148491386d5106d46de0e18897912e45ca0bdd1bf02f53766a3c849497c705743478dd89777140c889417b8e6653ac0bd4b298e8e503255dc747026a521a4a9c20f02212526107810e928b551488948d78e96508a0bdc1c900e6014c399873b11ae2ed4602895312aa28cc5608c0101ae184430a86132326087c1c38203044a2ce40bd8bc715820d344a2417b97ce0e0c0b8834705e6036c1808bd3033a475c5fa815f02f64e5c38d87f106b525165608bc702ba300428d95d5167203e45e9836f25e2302246bc8d7145e2af43998387044a2cd410181c917fe18545f1852104360d4c09a8945178605743478aba928b07245ff861517c6148402989451292464c30986110e7605c41a380db06022f3c07c815f23ae2fc255dc0f9179e0dbc601959b0e86376246bc4b50e660e1c101820104261d2c0e480530e72182439d8b29157e27bc46b88d90c2218543099193156a20c429a8bbb07b221041a787eb155e0d1c17980db0602134c558910515752eee0e48abf0c2a2ad40398aad01ae184c3088733070e089454982030402084c3a5851b00a61ce4304873b106214d499083d910822b0c1b78ab1033a537455783472542036c36a8bba96531ccc1c3822504021d2c0e4805306a6542c30886131652281c4598135236e4a62594c1c90e660e1c1098201044a542c30986150c220d4c101874b00a61ce4304873b26425464a15836f165a2ca441884592a7a0f644208b270fd60d1c17980db220a134c5995519a8562cea990c74b0e72182437594d5165a20c4af083d909aa55d4990550b86a61d2c518942b166d46de26a84dd236d540627c9594a9ab1d0ca6a54fb84c609b2a73c16b095522063a486670bca220435754dd85ea211442087e50fd60cd41658356a9ab086493f54cd833a4532a06c21d027613aca0641c9910e0722974c13505ea05fc9749492a59b1fac966548789e64a62a30c047029d50e62e785fea84704d42789298a65b08f41208344a62b1764a19518da31a1aca94cc21523822114421878d225a55bc0bf527f89e649f633388daa4231b4444586f4906f20dc42a51d7878e4f8a5dec4f9254d2ebea3c93e28e3f164c2e1434b8b9e18020e4c0730e721ccc304873b226e542c1a591231572084c10182252b522ef4a6e874d0a6a211442188470f1a44b443581c9175e057c8eb9507068e1c7c32983012b660df42d281350c5a05f42f095190e32288c26a919aa3af01cc39991372a160d2c8918ab92b521d34112841b17791c7e0398733226e542c0e48baf02be0d2c8918213157256a4a6e874d0a6a210440988450f1a08945de820300a61ce439e873b068e0d24120917f0e3e186409a817d2a32287c51380df23ad07261a58499039146de8898a2c869701cca6d91bf0696153c3128733226e014ca6e85c30b6254048054baf975e0b9c515434b80e6536c3a48733226e542cad490452a0e0d2c1c38225177a540410e942b026a28ac0af94f8a08b0d44a9e47f58c3a51821a5c0730e66189489b80530e721cf439d8f45047a45fc38f85cf0b865404aa8424b85ce2ea20e4c0730e6644dca85873b04960d2c8918ab90426080c11295a90e9a2ef4276813723162114421878d225a51440e4819d0fea07d48dc817d01f6288c1a695071eeb0c041a34bbd964a0b9c50347f58fea1ccc89b834b157212b23fac0730e6644dca85834b157256a43a69123044a084ca6e8535108a1e345de80730696448c3999137044a080c02987390e7a1cec0b88347069209048bf871f0c3251e49f1812d29ea5354125950b298e054c34395ac8e3f22cc2af82e712550d2e8df873305df44dc25a424b975a0b9c514407380a60b24039824b01ea0bbc3e890af266e185c6e086170e66539c30b8c050e9625344a8916b043a0d2c5f990cf178a0d443fa884508b10d2e10e8617180a1d2c4a6895122d6188430d861f05921cec2e1834b178a4cac83383510d1e508ca67424b8c2e01cc02987330496539c30b871f1b8346fc5ff44bf897e101238fc6171462086c3108be50c12370424c8bf302be2f7438ec0d907661c7c203848910261c7493e4dc18c2e28c410d894d12a245ac602874b08b221146e08bf3219e2f141a887f49b83188430b8be514620364304821b180a11644208813080e0ec44a695f117ba01d4add424ba37e092a5eac7430cca1ac2125c07317aa185c3108be514620364304873b04962afca6484a1178a57cc5ee424b80a601cc30b8a3117fe087c3108beb17ca036430d860917ba01d430083a709d20e74297824b2069347627681370a5e2fee8db817c97ab185c3998d1d29cd2f0600a802301a12ae61189122928f) (ReplayFast.packedGroup 6 0x204c20283db189255cc5a789471c8d0d5e49e833700e6182439d837b01b63f9430a91bf28d20d5c5a78a43186e02d409a92bf0a424d7c101836f184e0dfc0ce81bf0f2e204c3b6840702be05741d88c431832437c865849486af036c03982e3066e24f47f2861514de037c1bd8a1b0c121cec09a935f04060dbc8cb8a5f033a09ec3ca955d06920d1c12782f306ad0bb627695c482f704d410a87430cce2f8a06dd1bf110e05ec06d833705da0dec03982e3142e0d4c09a836f232e296c13d879580e6014c73394d324be376a1abc2d50f9a0d5a176c2ed02f60dec03980db05c60d4c3ca88d72a7a282a3cac21d0c2a0dec03982e30e66182439d836f070e080c1a4824f11ae284450680df04f60b543e7884908b10bb60bd807301b60b8c49e83370e6653ac79a874b06f6286410a87330e760d4c09a929909aa137449c8a83070e0804101836f02b2432c1a3417b85da036c0bd88870f29232636784e7033e46da3cac07305c61854536852100a6232c464919315161d0c039860906a6199c1808a4f0d1e1e54ab2836d0556296c17a8ed50fb20c9a3cac6670e8627f450b43018e660c043ca42ed82f648e449e8cd90cce1d0c03989fd173505ee17680db127a1ccc46886110c2a184ca75817a915f199c3a588da82f701cc029873302f61e561c3822506f905ee3a5821d0a360b8c1c1860906da22bc50e88b11422157c1a9817b01be0c045098a0b0d1e057449a884510a21e548e086cf032e13548898a1491a31ccca75807305c61ccc8a58a1885db036c44382ec864b02b4a5742ed80e60b8c49e82ed06a601cc17180531b320c92180c7330e760c041c38203068d0c963a5821d026a49fc94c8a7911a2234c26a84dd2326251454242ed8e960874547835324fd036e176837b066e01cc7658b4b042a0d4c09a80db182a05741b78c232ada0674a4987e70fc61e7c3ed81bf05520c9206dc3371d9624f4625861505da014c30986110e661cec06d94eb147d036e61a852106f62d2c09a835302e20e1c101836f068e308c06d80f902be475c6204ecb85da0dec19b88d706a64b6c176837b066e235c49e8b4d0c2a2d0c02986130c221d2c39c87330c121ceca75837b14124cec418884107b20e1c3f5820104060dbc1a38b3f05e6036c88284d31691304e72482a11cb5235e1a988d685db1ccca758353127a0cdc02987390c123b2c7ba82ed23b21854609896d12de313c5a58c35182a464c3a1836d0a421a3c4a38c2327da311a609d5cd25b654f439c895912b6464c4a395e109b6304a96dd53d167947666258b4d18a6305c28d821d0e960db41c0868f184a1b4449a885085db3dd417680729ef313cc8ec933285db3de451f8c4f016a0bb27bcd4d52b993dd639992db1ef2452c02987330e7624344859193070e080c7ba837ca5b74b6c0dc807300a61ccc39d8387265a080c1be834706be0c04a5191932156008c0648ddaa5b7312ca6a8c529d970cdc3998ecb25b60e1c1128b510bc62d2a96dd14b16893de68a58b4c9d970cdc0dc8ecb026e054c341866b1d2d3b2e10a8c39187e1d2c93f4d998e963662723c33718aa01cc0298c3d2aae1a0c723493d8e660cdca75893c9c8f3b2c1b691971ef20a7414f8f3722ae391a8cbc5d905253b2e0a9813b1d9524f6a6d893d237e56a249ec35300e60ba4172893d06f6282410e87330e764114a749507108a1f741c3820306de0d1c51c82f3026a4e0414e8324927b01cc17282e9148a1ccc304893d232e0e1c1128a08927b01cc17282e9148a08743a4893d29d1121e0af868d06a612f219bc73329d60cdc243861725b646fc58c52db866e121c03982e90f7346fc4ff43378c2e121c19b92db0e6653ac03982e9066e121c9754337a47246fc2438617066e2e6c0398353110e32bc5438075016a1ee2a0fc743283d508e15582a91b7d507e10a81370cca2f8a19bc73329d61ccc8a58336a8230574a08941f141a284ca49866b02761f8c3ed9464866f121c86791bf00e60ba45278351066d507ea0882f51419504610a815d0d1e04d425e817f14b21e2417a95e4866f1d2403982e9149e285c10a813502ba1a3c0bf8be30f12199c3f08a8b066e0dbc17a8a5aa70308640ce94e921c20d5a995c90106f62352243c6210c2e14ac029871f0c36187c399873b090e12ca993d5ef09294c9602490c685ef087422c884510fa1d2c0ae932b05ee419a983d32726494b563a6841aa3730aac14e8e6ca32f179c3a691d32abe211c35594b89bd34c1caf08aaa9b3346e40fa8d98928f14144a3493d908621d4422887d1279366609b9196927b179c9d8493994a20d4409a8be314a205743338a8f06f60dbc50c95ab026a4e0249ac15d0d1e54e2498c4590d1a504238ec205070d072626a848082f708743a384eb2382210c43a88450fba04ec3368de905560cb2039c17b28ae05ec0e4807300a61c72459c73b02e2437c0ba947901b6125238ec5c10c2618543088609266e448c55c95b3042624e433984992bf222ccafa8935126224f40af871c92733514891822504060804ad98ab9266e12b496a89391b3257d296ac73b0ce219441be849522c251ec1e34d99abf222cc498855f1a3a2422498c9331262157a5f2c2f5156124f649f893d232507260bd945702f64cdc0e48bdd28462afc4a8894d00e62ecc0bd80530e76))))) (q (q (q (ReplayFast.packedGroup 6 0xc0e6f08733070e084c06d837906d646fc89b83772a5a0c0c1a6889718ca31fc5b080752979225e3cd91bf11665102181c79b237e1ccc89b80db06f20dac1bb952d0b7a37841c3821305723d6c1818b7900ea558449c4303815a04d4ae48e8f18aa0c0c1658f3c8f37378439983870406084c06d837906d646fc89b8377015a221c39d88972a16555c1a991d51896325c5cd8cd9033a04d433386d1037e4bc43cd8c750fba55ac1a351d586a60b9c5a58c23189e04d40ce81bf09f644d244bcde10e660e1c10980db06f20dac89b8377015a475444b835325a9225e3a594a3154e2bc4590819d09e61b4444b9332a9470b9c54a8ac70a662b5a96ac5a5299e4b54a518b76a5ab1d2c17394e928562114ab98b50a3ab378439983870406084c06d837906d646fc89b8377015a221c39d951923aa0d3496a834705e653bc64e8cdd1742537c62154ef85ce2d3cae48c54a5ab554c8ebc2e7183147568eb874d05ce50ac5a74de18e660e1c10980db06f20dac8df913706ee169405688870c123784a7791d513fe296c54583530e864fb496a88b314f5475644380ad0e66036c1bb9137237e0de41c382131bc253bc2de820306d60afc39d91d52b2a0d1c1a4944706064d52acac8870e66036c1bb9137057e164ca7d54ef94062a2450d95c91521378639983870406036c1bc836b237e44dc1bb88871bc147563a5835313da28148ea89f49bc3164c2d286090e761c7c2e195951bc20d4c50089ff13da28144fa87490a6537866f0950b142e2a2c09a866725aa3a5c1a3812128c137862a394ef1bc15656a8c8a8d1512286c52f8a9121aa18a429949318e9624c2abad3cf28c155ce43e956f8cce1aca096c12d087d55b678b831f206e414c1e78da6aacb019424a54fba71a4e3ca7d43bf80b20efaab0c8b3096552e601f808a9167164c2de86110c2a22ca6acc4b30b2616f430a8d5904da52cc01f94a90116007400d94b89ab3185411e8e47236e3562a9dc6670cd629e2a7ec21f0c554326864952ea9c31d2ca7e50d98d1e54bc0ce86d105ea436443c4b47967a2cfc5a8953b168d5046a7087492822282c5258a55148e085427c913529994fb628f93eca9e3085409a94f0aabf0bd49a15557989a0b9c66b54cf8e9601d492081fb2afd4b5654589ff149e05ec50b4de1a5aa378410e874b299e1a3c50594d514a94b56a8c8a8d14362a2496a8a52a90f199ca4355398f3e071aa96caa916362bcc96c8b229bc31d2c6f0821f0a6a211443e94c315c32b841738ac49bc31d2c4f68de113e5546658f8ad505ce280a877d0ef00f5542e5688b1905ce27faa83c9f715f20b9c5644303847a1cec023814f003e009c00c9193060627e2a7bc38704060d229c6c00d271953be1a394e5a79e0c32a70ca8d14322a3c0bd8a50a9bf335c66e84f31741333e5448a9109e6286a623ca81199e0b9c62348f191d2239c47891d111e5537639c873b2ba5536e1359354a9af16f42fb863e98e72d7463c946918e552e60b98c48a95f173c1bc85fca9472aec65b529789e64a5aa43c1350da24bc23c9c6d10f2621e2a41c2f509e6310aa3dc57d0bf951a610a8828a7db1a343338ed510f24d2a9f5c1b32ac14cd60528fe4a64f1794a6b52eb848204a470452db8246054294ac15d066549962f2908a886710cc2694da39b46189c6d252398ca60c2a8ecc0e70825475e66b8b1f17422aec66e443389a210cc28c51d5833a3de244dc057113546de03389f8a2b30d4ca6a4fe58bb20a6238fc5770e3d3e8e00f830c9eeb166c1e14f35840653ba765c37901b5391e03594789b33044c124915a9ab3312425949538406254a624c73b092a4c9c1cc9192988704d49534c418cca410a61bc5750e3d2f8e269851693f31ce439e873313f12b3e2eb83e49597194c8ac4a838766101c40b8813105e21049f594f694df026c04c821086c304a41b0830680cb01941e344898d1a0ecca708488904f209c6ac4a6d85ea4ada4fec0a5042127e68bf826292930864a6f40db8e6644dc06d494784024a524a2c5d7224d24f6091814e92732e945b091d51739236e308860491af007c0a848d188de116ca4148ab843a0d4c4574829826a23223dcc74309de47023cac50b26a10d5e3a3929881b7221c06d43378a124d42180c2031291036e19b807301b60d5c17182e514062804180837b13da1e544ff836f019e27d48cb959f017609ec4fd8153027e36ca3cac37b0f2a27b2180c35701b601cc17182e51402014c45588ad2326280c18089ed10521ee2180ca050e8618544fc8521070618241b689f506021b4413d89f30d1e3e8a414c0db00e60d5c1718a0305ca1e5450047cd89e64cd446887f1055a1e7cac047958c2a27e439c882886af0cdc06d8ad506ae1e0e8df8ad086af27c4039805305d22b4c1ab837b152a02d43a5836f29ca06745634357843e2b5c1ab878315290d5e10f86151596036446e88e123261ce430480b523a6537c4208843102644b4202945326660f64567819709a610c409f8acc81b746fc1ab80db00e61e5417187cd1521234699a877126ad1f36544874728d213bc2f591c1108621d43e68a1b06da4d5c52f47cd951251a49324795866e24f41ab80db1fca290c41e8337189a0cdc62a87470c2a30dc029897512ee464c10d92bf0c2201cc39c86090c0a13bc2f591c11082) (ReplayFast.packedGroup 6 0x53541a7838706d608041018aed15b20d1c86584d288b30dac574430385e21ccc06d81170c2a189439c86090e762aac5918ad716061d2c1c180d7267620c4181884107b20d3c3f5845886071d2c47e88ff0e661ce4304873b267620c442083d90fd60c0c22ccae5070e0dac100820315ea0d1c17990cb220a134c58b43038e964cec4208813080e211443e88310a361a3ca61884f0d6216342e586630cd21e9c42c93c907a202dcabf42f181b6221c4f68a03140a1d2c299836b13e907f60fe88b313e61d2c10e873301b6045c30a83030e72182439d8459108a210442187dd10fa44c4409887522b20d4c333953d262e298406c8831080e0f641d882f1070e0dac1008203115e0d1c26a84db219613449f18b8c85e3087422c884110261d2c422887d06a6199c98b8b59115e178c26d8b5705e22d6a530c667262e182439d8b4316aa2df406b8f4521be093c17982d5064e4ec413c8243239127ce459874b03fa087439980db022e185439c86090e7611644f9884117061fac418835307b22d8c1c3836b0402080c5b6834705e6432c88284d3173127ce459874b03fa0d4ca1548df86d6432a459c1fd043a1ccc06d81170c2a1ce4304873b257e22cc3a395bf169e2e0429a883111be21041ec834d0fd60e1c5b0836b0402080c5b5834705e6432c88284d3172d237e1c186150e6656fc5c087470e72182441883d907b62e5c46f815f1722484c100838691bf08743a385351082146c594876d13e62e22459c0db174a0dac650821d016e22ca178c42b14bd07f606d81170c2a1894443829b05e21f443b181fd14c245645048a1101be199c1a9874b043a182439d84592a7a21144208a0b10fa204c98b86b3080e4db41b588de94c318545228a1d14e204d406f83530e960874304873b08b254f4a7c884114aa056c0af8813068e29fc20383b106d60d5e86593e283fb087439980db110e1cec50d8a91199e04d41ab955d070e0dac101929f03f9297e3048407080a0ec41ec94dc94a7016412a49f3832e4efa08bc0db06ee045a447c0750f27057c7069316897b11c425a4117910e036c39c87330e76045c1c391bf06d60de4109820104060d1c17990cb097a1e4ca8c950b0e96528c5538af10a662c823c9c793111e27cc1738ba316d22e6c33386d1258a135426d84cf172927ce5a58b5106a622bc26a84db099e2d22447d2ed17411e4e3c9888f026a570c64b8cd9254e232426a84cf188d223e1738353026a223c6278c230cce50a49a1488f86a61d24a154793aaae04d43c98c9d13e633723c9c2e70e9a309c2998c54897b12f4a8c89ed13ea2814a8586670da213cc96244bd8f2607f425e8a8f22b22a1a3c9ca1b143a285c1a988af09aa136c2678a14897b07f43a48353026a12f426a84cf0f262a2c4648a808f272aec26e8a8489f329848ac8a5a897b4a6454592a714b507f652f8a91199e310a08bc303110e036c304836b06f21e4c08b84bd15c20e04347834f09f22a9c5788b2105ea1b443a181fc89f30d3c1738f5a897b086c25e84f92aa62d7c63e81350e86199c8ac93b318ea31c424b81530d06223c63644f984361d241738b3d1816306c09a8353033a199c9d98c1122b2305424b8c0f09f244d48a644bd8c120e041a8868f097a294c5d18b690e860bd436895830fc61f943f6885103f20d6a529c351043604d45268c9f0e86507ca9e8667191e325c9d984971929293609a815d06a2293225ec15d0d1e0d4410d86090e920b9c52984bd2a7a2d1c5a284971695294e173835102f605741a88c29026a293617a819d01f2560c393872ba27e1f8a08bd519022e475c63d411784361cac1738ba1022e327466e813504620bd44f9d4df254d1cae0ae834d184e2d3c62a82f5026a4d0c07c87ef0e564b2a3c9c6092aba294c3c98a0113e627b44fa8a050e920e0434782f50da207f69a187ef0fda1f9442a81fd29251e4e3048a532aba1e4c5288a0b14aa1d2410a8d59026a199c52793b3149a125ca0847938c121e4a53ec5e526ad28365458a5b142e521c51f479382ba294c347955d14fa282450e8a0d2a5e0bd43c94a7d82f608540ae92e914c1294eaae9519151a294c50d8a5f1522085409a82f50da21d149538bbd2582333c53b849714f930d606c80d7186946de01f80caa35f137c41b50d985ce30e27adca9515ae2b1c86c8ac49e7b21e4a974e47842a4b926f4c68f2a5d378610f845886071ccc89b8302916713c491b43038606221c45980da91bf1d2c28d845924d64c0c420813503f607d450688df1439356610e874b24fe54f452a45fb8bf6157a63fc8750de1312613b826f0102098a587c0db12730ddc55487470a660dac57948f58e7a46dc8d7826291670afc13b876784de00fc3b34897858a18fa3cdd57d23810c0e056888701b61ccc30485a50b260ddc89b91bf070e0afc1b583790426080c6f0879b0b7a185418188b3112e23d45778b1d0e864fb45878c491c8e52a413648b3a8ce2c6c5ce8c99196204d40ce8075037e1e763ce80fe86071e6c39980db06f20dac8df913706ee0c0c3a5889711660d3cab08a9715ca14cc56c48b38e6644dc8df83870f360c0c44b8de10426036c1bc836b057e0ddc4438de90e96146c2d2873b24fe4ceca7e8ad715ea210439180d7033a4a846ac489781b61ccc15f913706ee164c443889729f5)) (q (ReplayFast.packedGroup 6 0x365e7178e4107d238726c9c8030b2e019403590cc8ee31b44929877122e51936327864d0e7d35ce10b80b5038935b62c286869ad705140a691a289d71d1c275866d0da24b0c2964d598aea170a6a5c5f90c7d336e34a86930abd17ee2f985fa99a30ae48f04ccf8eae469434986710d8d332e1178e2c998318543ad8642997f46fc2594cbd84364bba65dc74d267532863a78718993f1d2499d8845108e21f443586ad0e5218d264dcf1b1d9d32662bc90a4992b167c39f4c93a92a170a646c59904d931ee55182e10c423dd263cd35d0052468c02f82e095d32ba481d946e80db020403647cb8c1a0b4c3e5891d8e922472244c60b0e9216c431a886910de20bc2444c77aa361bca639c16903292e6e5cd8eb68913206c2444c7184da16642e14c6f8c1a213a634c5b10d692ba65749046988f153c0324c438a8615342ff4c37809e0ea261ac5d10bfd178e0f781ed0bc5304639c872f17f618f248fc749123d303e39c872f0c812fee2dc85bd22552ef63ab8642975f015c31385630b1a0f448bc4ba5a6be08148664ba38e9a08649f84b9d8b264f025cdce9b079a3a925ccc1251f7921961728864905b135c41642ed8f420bb25a1c5d916852b960f28ae492871d4c4a14b978c7230da5cac3512b052e463079220886f1a6c21b4b8d8ada4f2a1aec6db06b92e263518f4485f30e4417c4a5f94be53a25c1d00d1c0e0fe47f54b81843a2fea5bfc3f71c0d0bb66e282ed1bae0a8c6f84b7d808a55325b6c9d313b610744e44b6b80c251e25b4c5750c012d8e2bf936096c3166c20494a896bb0fa47144ae9a10a11347644ae195c22ba472e4ae18896115c72a48b395c222cc7db4b5b87ee3e4a5accf3506912d563a691cd1de12d2606f9098902f1d3440b4b478e9a52ec8e04b438b3a52da176cdc5054a375a09bc219026e0bb259ec21d2b892ca669083d31c012c5e69283cd1a552c0e8508f0e95fb3a3474b844b1d212bd6a8b8f2695df2bbc22b844d20212bbe7fa844f1fd908d602c8235012e44ea576caed1a76350c2258d4a95db2bb422b844d1b512bb66cb844f1b252ba62268f2c95cb011c23392da95c33edc22784571f292b7e00893da95b33c34727844f1e252a5e7c98a971add2aae7d982a51e9d2a964a98947022214a40324aa1954235cc6b683cd1ad52a867cc83d107a63e3a54ec4b5095605ac24a4a999fd636141e9900a8cbb1024069412d8cba04b254bc3cf1f3d2a3686b82ab1c6e0aa486b4a7f9dc60abc6f54a7b8f4201ca538cf4d054a3b82530cf931f3e0f347d84a5f8e9a4fba506d4e7032927ce3a689f28043004c01080d093e717a444c491fa9d216c49f7491d8b6218d247fcebd08963a7a47ec19f09ba514246fc495096522ce8808e78915f0f3c71148898e9a226240bd1cd0a5d205625a842f09651f7eac986f68fb32044421473da3a643849294433836210ca395c3ed1ffd19a63ee94648cc7363407d8e0e884f1a3c1a7874b084d178e3959492812b1ccc89b80948b971cf42ec8299266a02841084533a92607d41ad44f98a061c6208bc21f022d116633284eb2589025606d83770129101e709812b11120fec1fb902a865345ec8b940959d96025208bc0b729c5025604a883d022d0c0e17a81ff0fe24d0a178ce0701f636120fec3db1c51025608b8615110e036c0fe8095163627fc5528afd15a230d410b852107060dac58e8aa50e721ccc304873b15de067436882f115be0e1c95082010406222c1a391732196135426783b485e31b443a1868f05ea21543f69342812b045c0fe83030c2a30d422c84f90e66036c304873b05e22dfc5a5891f123a0e0c1948b5d02e20e1c1b58203068e432c04a8dd9171d02561a9868d02be0252194c3530c2a2dfc48e891f0c12415a178c11703fa0c0c30a8c3508b213e41a9811703fa0c0c22c8615186a13e43a1821b0e66036c304873b05e204d433393b30a660e1c1b58203068e0bcc86583290fbe1f6440d87eb080e4d0c1d893e3192514ce08b81fd0606116430a8c3509f21d0c06d821b05e204d433393b302f631cc637853314be205c40a878d225a53c407d81808a6710ac25a42f18e86086c3998739026a199c9d988c9197632f40bd8c69070e437c1b5820105e6432c1788c8c89f3086c5ce84f9026a036c39c87330e760d341c38c7706d608041018c99068e0bcc86592a709aa139c2678cd089f3185465f85210e66036c09a821b0e7613e41c3836b040632641a3819d0da203e417990cb06b6057c95387f11996139c40d8a5f19a113e630a8cbf0a4204d406d8c7702ba03e41b58c9888b3036c30a8cdb173e33041a9852108b204d41a98c7902ba03e41b58c9a88b333042908b9f0e6604d439d8171070e0dac1018c9b068e03e4865815f175e3332181c1fd01b6221c5448a8b142e1d0c1a981350cce085446493b3150229ec1818a4f06d62832181c215026a1ccc39c838721be0dac10082f3219613e4178d2a709aa133a0fec11701b607f41788303161e1d1c39986150e72182439d8459153a199c99d88310a66210c1ec834f10ea0e1c54b836b0402080c54c83470da2432c37a84d3076914ce33380d90e8e182499d8845108221f4409944d2a5e101c550868f07622a5c9f188df21bd11663a387330e72182439d91d31082204c333853325a6116406c840507b2) (q (ReplayFast.packedGroup 6 0x2c6c3a3821f0fb20dac57986d11076210442187eb225a21d41bb8aa909e606749a181c306361bd241dc7d9237e2c6c41d91d3164520ee1bb8aa88fb346fc58d821f16462b041748b1f0fb22aa41b6931315e51f6659181b923a644bc5918ac1155213cc07a8e3f219e1d740f894532b02071c58a8af321fe04fc585883b0fb21a942dc93b923591f6629284f303e219543ec483b89e610ac3ecc6e307b2474c3ec909c904b498c187481ba55a2b8a0f8c1f1163608c498048198a8e17f2319c57d0c0107c64128b2310aa185c58f862116021d3439c860912722b0431985e710de219c424881b10ea474c97e8aa9162a0db4579935709aa47b41ec840503e22262261c3db0daa068c91384c3107607c440c8404904b209427883791582086442a8617163e18242f4881690ab2c3c7658b22904b0dec55447c9a17205540ab818923651f1e1348b9705c1041e2be9402820304040f881068c5f0e040ae87988987470494184c2840f0fac85b41bd91262c1c42a8ab70f922c243e38b0b0eb2448c10385c111262c1c3178a9f037a27ec10b88eb11da033c53e8acd0c2e46b45d2825b199e2c348fa86c9104929f64498b070c5e2a7c27881bd13f602d43e48b090f8e2c2c2e080d705c64b746f68b0d0e2a1c5cad9935891271f1c55c8b0a8f931f248df8b068f931f2455b88558c5e2a7c1bc836b161a4b6457547c98f8e2c2c3e48ab9160d1f260de89fb0c5e2a7c278921a8f8f46fc9c5477185c6035c08142b1816e44020dec62f153e08b499b8b0b037a2adc1bc8b0d0562332c9af8b0729122c220dec771045a06f413c80e526020b7a3b8c1bd159a09ec575836f161a0ac499b8b0b0cce53ac3178a9f0ebe1d74583955916110cb63a28a7c837b08b4891832516161a0c1928b0d0cce0cb455b81bd159a08b41c3875d1612179c1728fbf1ea6175497b432d864a2c34158822d0c5e2a7c1b5912315d61dc458541bda19e06f2192c75529d507be3828c10837b08b40de8b0d0eaa0e1a0decb05161206f455b81ef05621d141b58a7d15d507be3178a9f11161fac929836b15d506f61588b0516121d1456e822d0c5e2a7c47588ed0536179c0de82e5159a4cdc0728b0b01b61a3c1a785330cce0b84575824f226a1bec44887e5067207bc0fa8855038a4fac19242b18c5e13ec54f41bd95ba2c14584862f0dd64cdc58581bd02a61a0c33385331cfa3d4c575831706be3e0a0decb0b0bce18bc54f82b10f8e1f243ee88930bce1bac1a78667065a1a0c98f8fbf1dd606f49bb8df2960b1d74a75485582b6058c58282108c5f0894317912316151aa62a1854f0d0d18be1bd8b0d0c5e2b74299836d15d50a9e1538f608c5f0ddc55b837b161a199c35386830e8608941c391bf06da1d745838aeb1612146c1bf86d10bce1bcc449887510d6433c566860d05ca215431786a91f192c162938b0493fb0a4405089fca45b035c3068877245a0412953c2e70c1a1d349f78cbaa45f1d349308cba95fb085c9174aef95de2bf294cd2991c714a8609693e2a53f0e4c8eb9120a387470c78e5299a06e0fe483f507ba0660fe483d527f8ba60f9a935c5bb0b7e157a910c5590a961812395ce070e563faa90ec5530a96170a7e8c2431c1a3f4418b8ea28ad715ac2b3856f2119485e1fc8f26a42717a42f58cc8a3c34c4460285eb19b9476e2ac854b0bf9475e2ab85490bf947562a685450b85473600f800f029d472611b808f0ec12ebe07d8baea303011c9e14b138e8e2c4a8bdc57f26f9094e129827e9e7b4f4c1224533869e0bd434786d10a663cf23f7c75d0c79178e1a782f50bc514ce3f087eb0a6519a617a9343027e19a43f7510d89e64432270c4e1098145e61018386a2e304ec10e817ea29b19ec339855ea27f464c32141b58432476a0d8c1b503613c3601f8f0ca2774d6c2e15101a5561bd2870c5770b85435e1a9817aa1232dd409a8af6a08f104482390bea10b165c9c250578aee19fa677c3970afa33ba0d8c1b10051411e105840b09a53b4e1a88ed2a0771044209873b2057083c24a50118db6134a371c1b724391b7e36f86e30abd3fd630a90be9fdb039c20b4fbd814e0f9a7dbc0e722e13e66009802502a1235e00788d69f2b165434d855e8873122c22d84c5293a155421c4f918096027c0654f8f809203227bac5d10ba6132a677c5d30abd0e3e1918cee812f148428e80970b9a0e3a7b3c2c927293d8e2a686009eb700640a84f4d881601927a2c1e52545119e23391809e6b147428f864908413cb608585289e3707948d44f0d813e00a20c3c09b14de061c08594b8876f148428f83b69ddf147428f811908453b3e02b83b8875f11d41d74ec981ce0686116810e81271efc049828103421d8275ec57304893a962c780550ff24ef485792f280a301442c390aa9d231a6439f4e8d8be2485a03bc0a900ed38b60358e2c9d031a5c3634e798eb618542918205082d39760298f509cb33964154829d1bc5395600893d89c5f42441314e0d9c1a0c8c18c8e809abf3d8c7b383d11abd34a671e8e2107a20f3469494ed1c2d38b62d183c69c470e6421791a29c270d9c96f4e0d9c9e0c6c7774dd9a4c60c22654d5d70cda199c65446598cb2273433589ea8cb319b433389ca8cab196432a873e9baf1a6c39f8659092937167cd8f9707de3e426d4c2c529a1) (ReplayFast.packedGroup 6 0x24fe1ca83991202275c69291368f371e6c96c88e48f370e541cc91370e62125496c89968bd34bf410b91ed0ab615242ab8551072a0e642f4893712ae148406c90cf125a0e043cd95f523a6210442688290c5e1db446c815b02c644dc49f8d258e621252414c3970732067c0ce89410dc624ba3cdc9570372156c2a485570aa20e5c1cc924515720df4afc95f70dc620a44a045e98bd246fc97e80b50372008c00a80c9042e13548f690cf26b634946f889c111d2268c3a380751ef207dc3cd4d259376262447b931f01b200741c98015072a022c4d680751a4603fc69283cd0f0234ac3c685c103060d444f14df1842e37c406c935b016a13541cb83990e8e474c3cd8843225a477ca29899100ea4d0647986e311c926461cb839913221b8c4d54df1a6b6433c3ae91bf0a92155c4c789e51202181430b91ad26b216944f5874b06a24ff22f4d2fd016a06e40118015019213548f685490aae17fc867934105d217a46f85341816a06e41cb8399137a27a44c5934113b61b8c1be5341870203642908217033e07143cb912d0eda210c0ae934111f249144f053a7a55a0de40dc8023002a03249c5c393072e4cce38b9120a63f0e541cc815d02be4c4e4c493e313a14c461c9839722414c0e1ed89b4a5fb4bf48df88caa5fb4bf44589303263e0dac96c88bca6074c0c466875d0046155c98882970e3a46d2988d31110864bf44588399072e1b8c463836f11a61d1ca355311a5fa22c445a8399072e1b8c463819f26214c0e97e88b1043213543a691c1108644b498988cf266622d49c588bd07320e5c37188c7033e4c0a9c5c4d52ba14cce1b59457117a22b498cc19d25c14c4e3a684d525fa22c410c91ed11824704424860b0a420e541cc9313117a0dfc98c88b52666214c347868d266b22ec9f188c4a6671b4498fc37911a54c6698988bd0e9a135497e88b10432571c8e05313a5fa22c41b588b507320e5c37188c7033e1d3426a82192382210c988d12d2607135405d944ea5fb433c97492fd119d4c063a5852ca5fb0dec1b688d3117614cc45e52f7919a22fc2d888c1003a0e4c00a8395209e363c1d9808b0936231296dc8b1213a231a956d2db25594bc697889e30e9a279a978c7490e962782977c53311c54bb64d5933f13454ba61129122a5b70ddc1bd92d58a92008c2ab8015019a18147ef52cb87d6416a956c023002a032c95652c792fa23944cf817b13414b1648793e312313bd67988ef5062a3c0a961c3790c011ece1cb83990f654afe3688dd8a55b0e4c1cb8407257e152401185570c0218141b7829725594afe1bc8fdf0576475c956d1b5040a4d7a955ce411b5603ec7dd5283816e477a934c1e3090147d609f866d2a011406280909ca3db18841ca839701e210628d9c01d002a46569ad808a9d3f113c74f5135872a0e5c30a8418a203185420850ff8e6e2a7285bc449088a34ea84ec1ad257541ee27a84df13bd3f7e1c98397080d270e4c193e313853f5e32c908a9fa31a641a3820322453e0e0ce82190e9651ac4228841108621f43f5912d220a070c1898f5386364c5a761cec31fbe0c6c845470d8bca205a0d5c22103551c0e38687030e7d3b2e32a843e9cfb1cc4a754e3f833a13c405d81b49c1b0dac14c4dfb979e14cc5e14df3843213748ca4ded953e44826ecc4f3043247ca66cc59f0d2e4e125b5c61516d51e8e70687a299af173c2e8873e999f05741a89318992f150c9db47b58ae61ed2634c731070d30668b5855f0baa0b7a608d5bd027e2a9a5d7d2750446084408780bf21452c5695c8acf16292c8e2a293a696370fac7ff4b158c8a0b721efc0eb07bd2c3e33886770abd2c3622183770a311ed601e87b49617081416f4b01aa6e40ca3dac7b507452bce66b8c7519b214cc64b4aeb869a3062571d2b90c8909fe38a8d6c800b0a8416585c91fae001413f45b38b663d9256ed07b1c6910ce2198514956f11f4a7f4aa985764be21c8c55507212a7e07380e107c929f631f80db0c0a1d443214939a91a0342475c61701290f7e1ef90be9133039417048558116010c1374007800e0ea23e9c0e71fe91f062ea82bd28b51ea6039863c8f473f44789412d898a04b220fc22b18e50a9e80e82a71c1d0e46143916c8017015c2c68391005a158c11b808f0b921ea43d188050016107c9b6446588ca2152235c627055a11ac3e087d32799224e0168bae898f176c26383e690cf153c2a385c290ab194441dc4c5087d206e12b82e08fb31a3463443c18c2a0f0420b435786ae437a293c5450aaa1a1a235c2cb27bd07c6262846a836f07c458f81b70a4e53ac3aa81b68a4f280c174837915811496293926883e306dc3a894eb036e0dec8df8b1b0a4a1d44867836f21da2b8c57982f51c7e2aa43a881f10e2e033c2788dfb0def4fdc6ec452586f206de8df81b71646578c58d41b7a37e2c6c591884310ea06dc55485250dee0ddc56046f796461d1c2f584ef0ded14963689400836f210c43a88410fd621143f281f10fb2280c07282df04f22c8c8df8b1b0e8e13cc9298af306d62b042f592c70dee2c540db883b03e20394170824f045a1c8c3678b150a4a08440ad833b103520ee59181f10fb2280c07282df04f221043f5925315e60dac56091bf163613cc421912d107602ec0e3483b908621d418d931f160a2c7a3eccb23237e)))) (q (q (ReplayFast.packedGroup 6 0x49a4011855702f60a542a480152156156c2a891bf070e1d043ae85ff05da4b9c46c95f71282087426d835324f949a61c9839903d249a23dcc21d0f711fce9ef855b0a921a040a4913b0aae0e4c1cc84810c0a1fcca01513b8a92154489d47f382ee0cbc3f954038a920054855817b0aa23122a00c0e510354ff60a48480a7e3022478753ef8d1a53828e8c395072e4742282c50521394c4e1ca83990d1a1a3c9894e83919e26fc06b8e82a7db147c28e89ce9da716c47694eb187063ac23cac1c3072a0e5c3ca9351122a244c27e84971236474448c52c781b2035c9635341872e0e649a053df8a92155c1c983970c0a4f6e5e09120a7b30e541cc898127c626da99ac39507324cd21ddc3bb268d4f4e29584b2934b0e541cc815f02ba26929e5c68f13494f0e4c585b112fd31be1ca839912b64f8c4b44923924a243448d8923258a0e0c3678c6ea58b0e541cc868d0d1e4b129dfc9cf27c6261a63fcc7f10854ef60bd88e0a76f104447453a78046005428580ca8833039c20c531f8da21b3c4cc52fd870605ec4b752ef93b21b8c4cd52e78ab6152401185570aa24b9cafa829505d94b9e01185571c1b383416352db8c161834963c9bb23da25ba956c2e702f62384a2b8976a53f26d42858914a537070c2fe4b478c162d1a936c9a70a16244a92ac17b12d147d61ca94a7016e232a41fc3db107d42664cf86e313b90836106873ea0571a641a2496782f6259a214c51f0a3a10a23cec1c7042e1e72808c21f24a93ac60bd89609d17183430589bf1d0747b44bb4df189aa13bc26c89eb0f662772529c59114a526964c793e313ad23c626a84f309b64b6a3f8c3810706256a3efc4d924d91e2e815841888070e5c1cc901083870e541cb910082f7070c3f88df1045a448c00a8027134a053c2ad817b06d60c348f6854907260e541cc86810f1626fc49289eb133e23ec1bf819d042a04d4867898d05ea4b941a6815d1d06135424085210ab6152434083970cb23ac420190988f17005401389a5029e05ec1b5878b0fbe433c6f447df8cb2156c2a4868106d60e541cc87df134226544728743027e0d4c10a93b3258e4f8c4cb47df8ab6009c1b5830d219e1f7c97789008fbf067410a81351d160bd44c1898f0da21d0c8fa478b8ab615243408015004e26940a7817b06d647b41c98395072e0e64240878b11aa240447286d10cce14cc88688e311ee4f8c27e88f08f17156c2a48681002a009c4d2814f07260e6424084d502f60dac1a987df21f201bc8678de9026a4b1c0c0819d0f16436e89692e09bd32444668c9270a66243a3efc015004e26940a783930732120426a817b06d602b41628cd10572479439d87df1246249c2f295328fbf0d4c1ca8399042a04d4973815b03ea057c24a899713ae274c36887430bca1f7a4d2c17b01ca44dc9068733057247920bdc17b011237a20bdc22d2246433c00a8027029e156c2a48681061642ac116935f237e4bc486d929b290205ec4d285b1122505ee4d285b102f60d3c4bf529b931a24944f1841b11f548061af879aa1b727a44f089e711f24564491417b87260e543d18ea9134a0f344bf89b1136605ec4734df1864a070a6f4cbc121f124fe27f87b28fe3070c011855706ee0db414b81ff910e47920e1d2ad038607fc3f8893f06ee152400a80230aae180406693109a570334692c397253d24fe97e87f1124613542a480230aae00548df89210e9a24fc493836f06f21c5c14b90ab12120324176493fa37e248449f9123124a0d3caf0493fa37e248411588d502ba4a6c48947f18a92185c8df82b112424d6c46a9045124a448c9ac82050e2e1dec8da42b1844a4d7a0ffc1c3255a07fc15887f1044a15242ab935f06ee17fc3f94885843e205a3f9c549002a42ac2ad80270046155c0f4836d052e0c34176892d0f3623623f8d0cf121d1f9e1b58797861a1e6a158c1ff0eaa0dec89b88d483ff07fc867837b121d07fe2a4801503fe42ac867890f125a1524011855703d20db414b860505d907fe1b581ff06ee24420ffc55b004e0dac18681ff1fa20ac42f4c37712490ac60ff839507324f8c1588377124d0ac61a984d50da21d0c3339173112221f41bb9317123107fe1bb890e83874ab497e84d523da0e541cc8217274e17a41b581ff05621f9c867898112fa148406c813506fe067436881c30f2e1e7c3b6889502b6057c8b98985131a1a5c24a47e7a19e263a181c0ad23bd0ac60ff92fd02ba085c26a8135069a480405b81c683ff17a41b592fd23da07fc06c89c1132623a4a2b82b10a6626fa0ffc5e906d64bf40ff82b1219e238a158c21709aa156c0139457061a0c0c3cd898d131e25f43a186670da20ac23cdc22b02d231a41a34303804e0e5c1cc8197033e06744cc897d09a605a486d41ffa3da0c0c1b58397073207fc0cb819f033a266447284d30e5e44da181c51b0a3e14844dd88e9093e26da0ffc36b042e1e6c42688850606515c0ff815b02c634ac49f94570fe614cc8e989e283ff22141c081ff0fce1fc46928d2b9342267c1a78de89a4b557c4f5834f2a690c0e1c0821712022394181855b0a92155c2a883950732056c0b188ef092a1a5c29988fa8f370e041b582170f32056c0b1879a8fe7515c0b1849f132e14cc4ea479b8fe624fc3cd8d252abe2392692c3950732491489b8d2513a1) (ReplayFast.packedGroup 6 0xbc17b8079172112fe3a5851b003a0e4c00a83950116143c97b8d8f1082087c47389af13563ac44bf89a310260574347860b01b21db425f884e8b530e541cb83990e6e1ce43c5450faa523784456450b843a53e2284c379178113f6a94884110264cfc1ed91eb08de41740fd959920c10cde25981a383fa0724281855b003a15242ab8551002a0e5c2528497139e26a447781a3066e070c462808b136e121603a83db1b39068e0fe81c9094a125c4d49481128600741c98015072a08bc28540df83fa07241ca8399262627449f1849b131223dc1a884fd01be4bc44f092db03462484242879111061ad42d889ac890b126c47b8215072a0e649f1898902ba56720d1c9890a06276428e92fd26260dd44cd86d505ea215c3f48b9481bf037c10a850881bf0e5c3e989bb06a2057428189d90a3a4bf428787e11dce093c8ce896f01be1db40cf81a3090a2482287c78902fe04d4284c37b124113f624d88f7072a0e649f1898906a2057428189d91196086c27e878924e626b227ec8cb258e147497e876d0bd2068c242c375133507f6284935b0392142425281fd13c24b6c97892fd0a062764346851f072a0e5c1cc89ad290216c4827905d20de0ecc25d89bb217a47b404a841083fb1d2c242933b108e181c0fe81c90a06143c1bd84fc8a1f087c05a877102f6576c4b544fd8e96121499d88470c0e087c0fe80b902f61dc448644859152072428188c70b5222c43f9836f117907f645481fd09fa22d20fec8a90392008c00a81fd0a1e032c9c541fd8e9607f445481c90a12140c2a480230aae005445f84fd128218048e884d9126e47b489a892b01aa082c1c180cd072a0e648e78909016e20a444f8e3b090a388245fc393072e101c011801506f203320fec8a9039222fc6f088470c0e087c28189ab004600541cb83791266033405c877112c247b40fe89a291530c940e447f389ba3e0a20cc395072e10622f4c92125fa232c0cf92c70ed9140e28187b28a1314242d4c37b039114260e48509004e0e4c00a83970732053c240837917821c4c89045098906072428484b28a17022c6c744fd86f207262ad85490d0216a44f581c9120226941a985e912ae05ec4bd83831152275c28f88fd12321fcc4f2850b09fa249c4ef813511b2067c5a489c0923316a44f581c9120222a49e948fd804e0e4c00a839909020ddc0a748a986a60e541cc93e3092e263ca9e89e490f30e541cc868d279520ce7248e65063239ba3f9c21d042a279428589268bd30a6c011855702f60a542a48015215616a44f581c912020d4c2f4875d26be53ac11280c90f2b376c6f245e98536008c2ab817b052a25ec2a489e90bfe0b947a58edf054a3e2a0e4c5a913d6156c2a4868103920d3c4c787e712ae17a425289e48bd316a42a4935b13d205ec4bd8015053616b485588d3011244ec13b45ad843e48ba0e4c49b13ae1a341c98399094a27944d9874b0b5a4fbc35a89270392220a2d6c5b126b627a22d4c7f30bd2126c2d485ad13aa1a443f3898c8b5b126c346868f0fce26122d4c7f312d217a424d84a50f2a1d1c2ad85490d0216a4419888310921d1c1c983990a5a474c26a848102921f9c1b58de88b5325a42f4849b094a1e543a389d5136216a430780df150516a64b485e9093612943ca89b10ab6152434088fd108e21ac30388a910f21d1c28d8389137e24644678e83043e16a49ad89e68b5344c41c1860d05ce45249a492a9109e3b5408190050b9216b42d486cb22ed24661ca839723b121e63f989690bd2126c25287950e8e156c2a48681108221e441988fd8e8e0e4c1cc852d23a613549fe89249067199ca9786ad069e08ac9af93c30fcf156c01387e68f2b0e0c4f189d1262626b43a186670a3e23f43ca88790d5a16c441948fda5b620ce9ad89e08f2b0e5c1cc884f1daa1b3c97745e992d20e0c3f9855b0a92155c2a888fd0bd223ec46487432a5e21e43ca88f7092e23bc28f8833109e3b5493e48338c1a183c47c81c311d11e56464952f10f21d0c1c18395072e146ca6a88d50a0a23cc367884f0c12183c9db45e98fe623f42ad85490d0242642f48795043a0ddc3a18027072600541cc814f258a1204a9784d51a911e563f98969213217a43a188fd0592156c2a486810886009c1c98015073244340a792c512421204a97849709fa49b4441887927da246441987911246057c46c95770f2a32f4508510d86ee1fca84cc55b0a921a0400a80270372053c3f988fd157604d474b91bf0cce278a47ec3970732443447d91bf06ee278c4928747043a13cc09a91c1108644b447e919b213144363338353237e23dc1bb88d5221a1b4493ec6cf268125a693e896902f623841a9897692d349a493e87f302f623843338743072a0e5c4b092e712de125c4b4815f262e220c41987912aee32f44b191d911714b9e0bd88e122b20ddc486527d8ab615243408393072a49a4333817b12c244eca3941c9909205240e4852ca4d305ec4bb48d9872a0e5c0e191d9274e3492464c55b0a92155c2a8839507321a3434788ef27c6238a3f9c7f30ab6152434080270aae0e4c2a88015073249a40a7848124fa2364afb890922b2085409a95f5119213f44a0527d8a92005493490ab0046155c0bd82950a92005430280d105d937967a58edf05463792934c549044a14143f9855b0d02)) (q (ReplayFast.packedGroup 6 0x420c82186f507da1134a9c88948f1706e42ad854900f2002c33f8027002a27340ab8659027e3aea3b8c49f13ae0e4c1ca81c3138226cc1ce83b320411db627d84f713991cb6396839707321e2c3b687370ee2132a3c5c39707321cbc29b84ca8edb1cb43b692bb0ee3332c0dc855b0a9201e4005867f0382008c1c98015072e032c3b888c311a6199471c903707da41823b8c0b709aa06742ad854900f2002c33f81c107260e5c89085e126a61e7c44a876f139a1d0c9ab476f87260e64261476d872a0e64104849500f244dc258472d801601e41ca83990b691b4e03c800b037214647ef400b8016100c100893f00f20e541cc8c69153917a63a581168a1f1d247694503873a244a005c00b0a064aba168c1c100f20e541cc82d08a07002c8f78393072e142499944c39c2a143c718444f8c1620da005c1c100162764227874b1c7e0dec48d44bf890a0bde0bd896a8017002c0e080790e96136417b81c100f2156c0138549072600541cc837b0a261a140ab95a6890b087c6f080b9108e181c3b842f786f224ec71f837b122d002e0058079138e137c1aa855b0a92008c2ab8551072e05ec14c896f038626ec1ed837906f657d4289827b1ee10b46346868f138507f6305860d118247b445c41c98c1618349ec91ed18dd002e0e481c100f20e541cb839905ee07f400589c913c2276c416903b13a5002e17b81fd23da4bc41bf81c10016147436a82d1262625bc96d88cb0e5a0b9c435891d13590b4636a851d23da4bc41bf81c1072a0e5c26c852d10920b4442983818c121042168c68d0d1e31bc3b7933480170dfc0e0807907260e541cb8399138a27644b5835d118e13a428d852d01ae0b9c953860d043e1da44208847102e44c4427860707e60fe416886d3020a407c005902685ef4bc403c839302f60e0430582f7138a27644b588c709d20b9c10f88310ed2205c0569116839307240fe837b02f64bc41c0860b05ee276448d8e3f089f0de44a0438193c2276c3ef897286bb0e541cc868d0d1e4efa17bc2f709b2130a17bc37f038201e498991af138d07f6978837f038201e44da89bb137a26e428d882d09ae1b549ec852d0d1e2124429860d02f6258a0e4c079072a0e6420c873b1539070603c8395072e0e644e5844f13c6146c25f84e9038207244f392f11d163bc4420884310ea0bdc4cf832d03f90bde0e4844f00f20e5c1cc86e305ee14441c042f786ea07020fec9eb06ba277436a8485109d0726227839503820e640e489dd072e002439b80791539072622781c100f212dca0583950a06529c0fe89be8383140c227807913960e542f4851313ba0704a5389bf039226c20e0c9250bd227740cf82f7089e278c03c89cb09d24bc409f81c08bd30e5c1cc86e3133e0bdc22789e3124a086403c89cb09d248da17bc5e9124a156c2a485570aa202ec17b45e9889e278c49282190a0601e44e584e9072a0e644f5851928ea0e0442094a7106a26fc41f89dd0b6b43fc2694503889e278c03c89cb09d2156c2a48023072600541cc88cf0b6a19fc28189250196146405b8e171c76112c7204503919e140c2ab85490ab615441bb95f68b6b233c28185570a92156c2a882f68a07113c4f18079139613a410f852f108e181c05c877124d1134e1cb839909a64f9c26544fda1763f6225fc38324d112163458a9c889f01e44e584fd090a070c4df80791396156c0138549072600541ca8399097e277449f85010cfe40dc4d8902f2042113c1d98e9b13aa127c0a844bf890a070c4df8393072e0f6c812448580f2272c2ad8023072600541cb8399090a12fc4f591ef124a140c46780cb016e44847188e15275a143e2258e388a0712fc4f5893f13ba01e44e58393072a0e5c8ec89bf07b6409427ec39d136112fe4f380791396156c2a4839307321bac2f2867f23ae41fc81a844b20e1121603c89cb004600541c08753127e47bc9a789dd124a032c46784df016e38ca1c0c0790ab6152433f89e700f2272c1c9839913d6475c27a85e5066f4204820844b211507f64d88079139607261c9839709be0f6c1ce902880f3072403c81fd2b3e278a0fec0791152233c0bd897701ae07f447d81c906f237c44d8895500ea02e480842f786f257da03cc07903fb07240d1c755226d037e4bf8075117501e60e482f7072a0cdc1cb839920761d449f181a301be1d2c0fe850307260e042d2848501ea01e425f9529108a210443e8813254a261c4c083db24ce412c8128c6f079e039487687c71b3912fe3a588f311d213642968841102613f2242c74b003a0054045850f108a210443e8813097e121447988e909fb499c9de4485872e4a944c388bb090a260225fc8e7254a25fa1c0c1a3072a0cdc1cb83992076072417b862527c6037c3a581fd0a0600741c980150702022c2878d8f108a210447389ab12fe268c43e881306a21a3ca8992a520ce499c35885650b690e062a4855707260e5407a8d4b14fa298403cc8e700f254a217bc39507320cdc9f181a301be07f40e48503072e520481d84bf01ea1d2c28182f72a5214b426c88f285ef1d2c28d850307260e541cb8399108a21043c680791b1e01bc17b88f311c6232447c88e9070216c4305906f20ba12ec42742f78a060e5c6678987131613f44c040799082204c422887d0e96239c4bf89a302ba0d4495290670a16) (q (ReplayFast.packedGroup 6 0x144454e84ab0d164f8c13187f125aa0b3c05680cb06e2268498f88bd0532257c332884f043e040c1668f76859f14748f68393072e0cdc25d884f1aae0b44332844b12f60b3c7a042d1a0860fb47204235836a44d4105839523da01e42ad80270046155c1cc82350dba0dcc14a836905a20c2a11ac1b5072a529c8f68009038222f44af848504690e860048079074210644c989b9097e07043a5800b00f2156c2a48393098219fc4e086650d9e113c82144c18012264c00581c100f2156c0138549072600541cc86850cd60dd40ab9186883300241ed899909820dbc0e081b5001601e42ad8549073219fc4ef866521062c1420c44c18012266403c84bf8982144a20cc1c10e9614b44238607118e12fc4a080d9043e00244cc81b5001601e42ad854900460e4c00a839706e2246c06580b7025603fc70b85f900de112c33f92aa874327641ed89ba836b002c0048079072e0e640da899d0dc6276c20c83a116d913061ba851087430e4c1ca8397073240ec4de83db074110660e0800b0cd601e42ad85490d0a0e6483943a1935e0e74812438187da40da1bfc76d09ea1bd4493433787260e5c1cc906320720fb471d42d1a7c612aa0dac1b50a92155c19b82d10bfa0e4c0058399116601e4013801506bb0dec0ab433780f2156c2a48684840f3ee41038fa685a3002c0e0866b07260e5c7d58fbf07d63e720dac00b0012070403c855b0a920e4c1cb839905a21a3434783370dc60d740da867f23ae21e433285e520d60e048244337872a0e644cb93e312f90b46004839707320b4419b837f0dc608d21c4d57103810dfe16891bf00f215242ab8393072e0dec28485132586101a19bc2e502f60dbc4af42f789d2137c4ec42d1a37e07043a4800b00f2156c2a48397073219fc8eb82d10dc641ec28882f713ca14b4422887d066e189c32c86ac866f0e4c1cc833685ef199493242d18ab6152403c867f03821d24005800907260e5c4cd89a109de19942f2906b2092422c22785110d92134a0dac009036a05ec4af82e5046b0de449741b58a92155c1c9839706e60dd430093da801701e400589cd00120dbc4ca400b80f200244ca800b06da245a005c1b500f200244ca81c10e86156c2a486eb0cfe002c1cc83970dc627142718023002a06e428b87910f3e032c9a891d71fad06d603c8009132a1bac1cc83970dc614442ad854900f21bac33f8399072e00244ca86e3138a138c32c83a080170e641cb86e3138a138c37583930bc217ac49d8235138e1444203800b015a067c0da42358bca27242f086eb07320e5c37180230726005489082350372145c9a880ca846b17ac49d800b86e2245a004c1c100f20dfc36980090e8608d448b82d105ee14044e284e3001617944e481c3136a20dc30789668017002411a80790da6245c17b8501138a138c28e82d103821d0c368855b0a92002c33f837f0046005432c83a10de214cc44888951116260c43e880d109e1ac4913860906a64a7c47681c308321f9c69542f7846a01e436981c100121d0c2ad8549001619fc32c89c709de245c1c983a109820e2417b904887130e4c1cb85e103d20e22260c6d1072e113c26081e9231113061cb82f720d5113e27783eb18fe578a1d0c5490aae0e4c1cb906920860fb41f58d9721160e7e1628604871352b48c4902d07e6387217bc5490aae113a11ac1c100161b4c00482f719a20d54013855b061e13d4332854900f219fc00e80230aae0e241c98551072a0e5c1cc817b0532098c26090692106410c82a8fe11eee3d24325811b073e0e842c885cd046913062a4855707260e5c0f49121089f0ddc30242f785ee00240e086650da6156c2a48079001619fc22785010726140c81b444f872a0e649f1807909550bde1978009038219942ad854900f2002c33f839305ee1a341ae9037072e41841c0c5490aae0f6c1f593d9253641fa17bc39507324f8c9f6800909ea070433287430da2156c2a48079001619fc1aa837f0aae0e4c1cb82f720d2410c1f683eb073e0e846cb908b0de21f0430285fd0586222c7bb829b0c4a3eec798884f059a3d1a17bc39507324f8c00481c10ab6152403c800b0cfe145c17b81e91a490bde9f684f50e861b441bf81c3070226e4227884f0c1e0bda227c6650e8648421c0c4f50cca1d0c1bf8381136e20dc3079254870313d43688393072e0e6420e84e1207a419441a83eb11161bc2004c00b072a0e6426b93e313ae147c36989270daa070443c8079139a0dfc1cb86f50012277c41684c1083a279441c880d105e4cc4480877113d21d24227885307022702004c00b00f2273436989270dea0e541cc84d727c6275c28f86d5038221e41bf8501001227944e0874b0b511bd626a909d20f5113e1bf8749089d135e00586d3124e1b540e0887906fe135c280909d13ca135428d874b001227042d4c52d1082213c307817b12f5002600586d3124e14041cb8399001201e42d484aa89af002c26b91bf13c9135e00589df131e070403c89cd09ae4c0496688408dab0e5c1cc86c90daa00244ef46d38f161b4400581b900f21cb428b876d0ab6152433f81c10046005437a89c50da61e443cf8ccb01951e7e1cb8d251c56070c9814791815a02dc692935111851b4e3c581c10e86067403c89c704324a5c7bc85e1015a1b4a37ac74307260e5c1cc866520d2) (ReplayFast.packedGroup 6 0x8ec11f802124420bb2041c00901ce05d435183470a524bac04d810e80fb0024114830f00fa020c90a928e861f002408991ab01c6485217cc6fb0e361be217bc00901122c0a167c621159d07f62458aa283931aec360873e8387027c90241b599662dd42738cac82f73ed4059ce7706463b8a03ccfa51f5e0fa47c940278c2a2ef2011c5750bf9007600486730cf64d3200ac56f074500260da8015003a23dc0fe8009016605ec47085ad266e22b200ec1fd016605ec013821d0e9a00740ae815f039231bc17289f2803b02cc10e94e903fa008c00494f9247e04d499b801d00f2070c458837b11a501e60fe80b300ea49844b04027802a05ec0fe80b312de0b94187801506ea26b200ec0b305ca0ba417b40158012007400a84a300f2022c00a802702aa0b3c4738389134d0b3e16782f883fb0dfc19b82cf05f2002400e8015094e07f21bfc337059e0be40118009004e0e4c1ca94971dee1b0ca6d43758012126425189d102ee008c00e8015072a0e5c16782f9011647644dd83b31fed0b3e0118393059e0f3c7f54337866e0dd41c0837e871304ec0118e8e8703156c0138399072e1b8c18684b709aa02cc0118009135226441c489ad1de221143f28a6d12fe468425688e70a0a057c1c08b3c871302cc31280090ab6009c2a480150952128c49f815511ce269c4d9868723ae04ec2f2940e86ff0cdc0048027002a0e641bf84a9094626a44d589a702aa239c09d841d1d650dfe4d6837509aa0cdc011800906fe129c49989a911ce057c10e95c5026a0ddc489437f866e26a44d589a7083a008c1cc900686eb0cdc1ba837e866f02cc0118009072a0e649f1849d093212844bf89a7135a239c0ae874d066d0dd695d820106e90dfe1bf8399135226ac4d3841d09be41b21bfc009072a0e5c1bf8413040a448a1c0c13512250dfe004839709464bb44d64375a246002219bc13b0a1508d61e88fe681670dd40bb8337003a005405980790116233403a82f8816705ec00485c1016600742a8826304ea00241ba817704690dd60598009003a154400a817b04c64cdc891822b11f2022c2e0827486e317041374337935e0cdc9ad88e6866f26bc0bd80b3003a154413180090b8200540bb9337011609d2187c015004e055401188f7138e04ec73942f98046361217bc17b11710b4615c8e12859f008c1ca8ff684fb360c1e68d8881bf0f3c1e98ff88167002434c801504fa4cdc05989510b82037c12691b304ed02ce1b580b284fb05ec004933704fa06d41ca839927c6008c00485c111f2274c4b988cd135e057c10d80d705c632f403a878f0c0e041213ec00904fa0a6c3ac8699002a1b1c126827684fb00240da8235803a00540fed3370115008e00494570045070e0fe88f10bce2d520e0c2f52701008e0049337046a05ec0e181c10046156c00e85490aae0e4c2a88015072a238447c808b0c1a09f4afc912306f20ddc1188aa11202235447b85a509e62e8a13ec235004623e40049337115a05ec470827d11ca2bf4432932a84fb08d401188f900124cdc456817b11c2035c30681c306de0db4480887111a908d6004875929d6070c0e0801d072600541ca935b0b82022c55041c380460024353855b003a15242ab8551002a05ec3ac94eb28ae22b404588e1255a0b8c47c95f90b820dac13a80b3212d070601188e7036b515c00440df8eae1704363402380f205ec06f802282570f4c7b540df825602ce004855b004e0c347e8402382560d3400e855104c6009c2ad830f0046155c14c801502ee022c4be80df1176256c0e081b50efe44b4487819d0436229c0bb8027072600541ca83970732053c09a8d3525c234cc69f8d431a7a34dc0df827d216e12e402c80b305f107062a4855706f608944c7837726be24b42ff898b04f6179c6b341b581ae086c0bb8027002a243c0a781351a6a34cc1658104832f1a641a4412b86de0db41b593de80f34cdc004400b8d1e0d3c5ea40098012002c03c855b0a92065c342812a832f0e4c1cb8399204a112c82c412b872e4182004c00b0012070403c855b0a920e4c1cb8399032e04ac25b86e3127e19fc4d0866506e240da095c1b50386002c0e080790ab615241c9812b0cfe08d433282cf05a241fc1f5903685a315242ab839e859f0e4c1c0876e846b277c1ed89c0825700240da8197038608d400580790ab604ac28682f726220b442fc93ad07b6246c167894085ef1434011801506e60342168c1b50386143448a800b00f2156c98885f9275a24dc167c0bb0edd08d64cc83db132504ae0da9351046a002c03c802700460e4c00a839706ea032c19b812b0e26055c168844b1d3d08d6005800900f2135426f84f706fe1ecc4cc83751235065e0058079032e135417b87b306fd065e0048397073208d4371899b032e0b3a1b8c39d1321065e1cc83970dc6427c201800b032e00241c48910859f0e6411a8079072a16d211ac00b0012070403c855b0a920e4c1d082cf13b2264411a839d0cfe144462089de859f06d41d0800b001201e4167899b135a0e741b8841906ea144a20cc9ad072a529c0118393002a0dd449080cb23ea565a1b8c00b038201e42ad8549072619fc2888c4113c90b3e28e81b5074244d406a8395294e47b40058009038201e42ad801d0a92008c2ab8551002a0e643a5852d1082211c30382350cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133a48cc6df0995245e398873b0c81245618e83211e51244e0cb83490b2a170a488c499092a1cc439b873b0c82230a487c6e72739243609282109217007c3b8437598ba0dd2484d209015a134c77182a31e9d240645b830a91ff23fc18e83111d0923fe74783171f8106be0d981af005123f61f4845120c123ee2ba937c82db05b409748f9840a48a247bc169042123d63ab85c1235923cea75826d29221cc48ad8b5891e3165c61748efa1b6210a324c06700c6084208cc649023123b602b83d111d915962b290a891db05e4017807a807715bc01d48e983960842473c47d26e5239602088d0888f23942238ebf08a23a72223c445088e3a8a472c8ff1d89238e86f939491c31c1430248dd814a084246cc6990d8d23561f283e30bb6133a469c2d91fc9144e2ba851318691ece7e888bd116e1eca414d3f710511f6e9fb87da8d7f4fdc35f479fa7ee1e7a3e0d3f70f811f369fb87cc83934fdc0e448d1a7ee36ba467d3f719ad23369fb8eca83574fdc0d54703a7ee1c0a3c8d3f70f211f269fb87c891974fdc86148c9a7ee27f2412d3f71049061e9fb8186918f4fdc6eb48c5a7ee51b2461d3f7192523069fb8a6e8cab4fdc32a464da7ee193245fd3f71c5d22f69fb8e9091774fdca4c48b9a7ee525245bd3f724c5157e9fb855e824f4fdc09348b5a7ee450a451d3f7114515269fb854891674fdc8bf450da7ee143235cd3f70d7122c69fb90dc915b4fdc88148a9a7ee4312280d3f70a01229e9fb90b88e7f4fdc39f4211a7ee0842452d3f7039636ba450d3f70fb60f1a44fc47526f522463298f1491171eb443fc7652791067e0cf8df290f350cc2a2915690e32afc436d04517892196236800690af03ec50f485386be0df2343c46f0d0d213e00692b2907f11c4a4b4839943a285426d8a16906f15fc3004695801a4f42349c6950d261cec36793588e37535c2a8871b0c8216e436748358ea24a4227fc4ff269d20b63a3924090531d7432a44fd824250da212c4fd26d9046608c844d0849206e3ae90d08aa702d4918401b8aa6006c009919526411fce6e48e0f063237d22a9c7f30aa520361bb80ca8feb0854a4147f38036004ca2b808b2641154e11d854b047a154c2e1826e8207087c08147f1842e13ec94147e9909232ea3f3d12d1ae51f6e03494768fb31d348f447d3816e446a0f5c6f103d502a605485df05291f362e9857f0b2e42b4006800f078e0f241f384090e3a1b7c86e873f0b861d3c8bd47358e6a1ccc108909302d213dca4682628f8f0d5c7168b888f83137c43f85c28e1b13bc3864787843601d43c3891c8d7f166411e85770d7e1ae432687b38bba137a3cfc59b192900260048c188f2300245d7478b80122c3a2fdc0090bf51dc600492bc83df00240f7439180120e423b7c00924d51db6004914c8e5b002478646df80121b7a38ec0091f2906c600481b08e37002489f46fb801231e237cc0091ad51bd600492768de3002493a46dd80122fea36ac00919b51b4e00492228d9f0024746468980122c0a33dc00924f519a600493ea8cb3002493c461980121fd2307c00911a11736004922a8b6b0024a3845ad80121a220cdc009033516a6004934c8b3b002492542fb80120bea2afc009220d1576004916a8ab7002490a4557801246922a8c0092325152600488a48a2f00248b64513801221b2286c0092279142e00488a08a1300248994505801243d2281c0092255140600490c089f3002485144f7801242820b9c00902e513860048e088053002401444df8012157a26bd5af18a1134e269829d249d134e76b829f1b9913066d983231bc512feaa78dd289770b641638a7a89731ce432143998e8a0e6225bc7490fb1121636d84f880db03b4036444f8aee2e7220ec03d1d790f0607783c08833185c40d440388e64e0a168c09d05a10f7e30c83de87b70024164802123450f2e3a193b087671d0caef43a1869e24d21cfc21929790e661739256872f1d1c3e64395842a57221c9c2b92a8d0e262ce88f487030d44939437f83320f2a1bacaab1dc50dc607390be868b090411e919086871d1c29a402180420cde11e823f26ba0c3e16d87330e390bb61f783fb1c51043e7798eff0626394a012c1e922410086187892900420de44bc4021861e24a401083771215008601082ed12b200941a688dc8043009446e821505da2564010810f12ba14cc972866912ea0dd44b2430f85da256401288dd061e25d41a88021021e257417a8533172a25e43f1837b0fb6242c09a9464861f0bb44ac802511ba0d3499b88b7047608f41b8897105d20bb44ac810f12ba090496742ed848208f4152c34506861cc48bc4025848208f4012919112b10096a2b8021021e25742ae8241047608fc4ba82f50a660d3c7e48f551dda25e48a983791f8e0a944944021804a25e433389750042242c112810f12ba090411d854b0ab208f4815895906ee0bd4494935f12e217fc2f38fc7063e3be2012c02106f6242a010c30f11ba0bb44bc81b90cc20904012823b047e004c09a814f10660cdc1bc89291c960a7c0108db0866f08fc1208661047620cc18c837912520a74738430f85da068c4bc42ed8372009400982ed061e23740a7833686eb13cc251896c866f043c4ae8241047a40ac4ac834d05ea04d473f430fa8ae0bb63338974821f0db41b7836b1252) (ReplayFast.packedGroup 6 0x137a30dcafb069a319a2e7cafb208a319a2b5c555052d134e7fe8481091a12ca010c0210c2e4932212c53319610dfe57d8ae70a662b6a153ca0f14d627dc8ac8a68851f195424040218536134c2e7828f0ad61094028861b219e4ba4112836d06f609d406d825b04b20b7c1bf802111f255a44ba89ae80430a6c06d82df01d20b2401093f30df216744c89569054d0dfe14d80db05be03a4107820b00a20b24010804927f6456c0f183db0ac2151c73483092ad204bc48589910cda388c1bf812b139e0a847ac8d5d1eae21fc7ae490b9ec20a8480e46298092033230dc56b01ca47944b3949e825704ac15089808ad7010c13282dd00a642aa212c28f0b9e134c16480210536433c13a825b04b215ac8918201040a0b7c02995b30aba10948b0837c8ad707fc8df829b00a20664164802101b60b7c105820501d20e1c7c787310e5e1d541be836921f62b2c4e88e2d11f20bec54e44258592008406d861b0f1656ca1c2c6ab08490a3e269829b051e0db41c2804304ca242a1c2c29b09a60a3c974836d06f601444ae917501b6433c87c827505ae25dc4d743398b0a2c8ca0e90aa851f433c2e784d30536014414792b904ea010c4b790ab1216081407280ed0a8616141af9123264a21541e3819113663bdc5cd832128e50a3e14d84d300a2433c2e7824f04ca096c49c9325070a4fcc2c290ab001e384c147913728ae08ac0ca875502b630bc565833912ea260415689cd0626347c6fb83d31bf90ce64ca899b12b61a3c1a790c906710a3e16c82c900420a6c31495690eb21cfc36a828f06fa1c5444643858536134c867826512724c9412d91bf00a2173c1c289b5226e515c1158195141a1d54617844306fa0d7c2b582ad130226ce4ca899b069e272a2b5cd8f136615aa4dad1bf0c5255a43ac8e810d8e3ff45518443138e0ab44c089b5069a266a4e3cd8f138d18a64b88975136d0e1614d84d3219e099412c8939264a0b6416b91bf00a2173c026925f117626ec2b085450886458c1c2801f023e048c3988737052e0dbc4e88e8123522a8c2678629055a26044da899b069a273e7fd8ff31b1621fc80c462993a6271c4e78d290dde33541748629143a2a2c9948a84938f26d44cd834d138d274e70d8d2d1c86561c43f8e2493a355a4aad8975136524e616c829b127126ee89b822b13761d541be4385809a458c468801f070a384c39f48bb82a608ac45d4939a1f2012449c49cf9c4e38741e78d2e886b1b7c21a49cd9b7a346c1e98db892eb25d41568dc28ad738746978e450ad6389a485c2c9004242ac2a2805312160a5a4e5d55b12e20c6c7e382ad1be925764ae915a92df010c132896f215527262238aed02f22bba4e3ce011c163484701856b8ad621fa4b8cdb7055a3a522e7c29b09a6160416480212156003c4b8892b0e1e173c585838692e325c44e2c36f2841270e700829f1ead27067ae829f1c1526fe6db829f1ccd26f63cf83c6937326e47508d47079e3a9a4dcc9b907a60f3469e49b99a760f4474c498d9b0a402c1e88ff68d432bbc57486ab230d1a76350869d09bd134e16480210536134c4c6826f04ee096c12c89a913722a324ddc2c900420a341b284f7042126e601f94b92a3e44dc1158734936f26d409a8b7705d2283a4a0c94105b926d64fb82e915f126ce4ca866712b526c6380873e935f26544cd895b0a66321c1748a56935b1b7c0d884d090ff015c1c587750ff60ba443f49aba372304a4d4c2d718b9176e2ed873e934f2e04a9349a589de3b0a4c6d12900fe02240429337045a46fca758755228a0a6c06d91e501ca0b24010948d09661bd44c6828f06f925762a2945a8dd3508c6d882ad1cb512be24084ae89a70a6c13b89a309a61ba489b44d385360b2401085cf12ba134ca5993e893470a6c4d0c22d0dd20e1a4cfcefb1e0a0f3477e499d8baa137a4aec29b12b9266e63182e91491266676c829f1b9d265e09d818089830a7415484c0932b29a41748cb49327124c25949918cda264453b82e9198d2646a9d82e9027119b6336866b15220ba466e498d8592008414b81731319263e1b280a5284126361b28210931756f460881bc93131c14387873e8dd31c3c301465b8cb61ba24b7c05305c124d66ac893512dd261e6908e01079e380a4c2cb890965260e1048669119102ae270819b015526066d690231b2a0f346cd412b9abe26040958d6093030f341e78d6492ff181436b84de91bf205446f497d8dea12ca4bdc6d50d8d25e60c4818f042125de85f8e2d1b1d25d65948e0a92e71914890461f814e02ba2e7c61f0b9d25c62c0941a92df255c2ff496d916e0cfc46784de92d7145428c86df25a125a610884f9117d259e029915692cb368c0bc95308df7006437d496389322a8a4b0c34b05b9077e39b872f0d8d074e0ef81d30421228e04e88a32545257e48a8e528b9f1cec399805301b6173ca1c878b0d8d2576a4694aa92b729ac1748cb69147027445181d700ce157a4acc2211045255e36a850c92ab150c1314951a77252a24a1c5750749250601f94b4927f52cc49dc18b0326084249bd4b3230924d62e888a892673d8c2e1492f9166098a496c8c1019924ae14d8602925300340238c7304c51bc63788210924f04840144925924a04ec09f89ec924b27ec09a8a1292470c747714921951a29fc7d9491b8362)) (q (ReplayFast.packedGroup 6 0x576449f429f85364cdc06d924d024b0494a2b81250536008443c92e90eb2014c260829f04de017c155808b0d76010426886690dd10a7e092802110f2448c101805311e613041328855032e0a7c46dc34d0b9921e699b81248deb014c14d92868cd31c4c2be88cf0bfd1306092933709810aae8d386c70d32098a154c0bf0de90496029802105360aa409282ab0112135c89b87310eaa26bc334826523f21734a0a834f0cce1614aad46698456014c010829b0f4209bc0c588c924020d944ba82108557008415584d711e6014c09282a9102a099442a8353053f014c030866900420a6c0288981053d19a60108a3b0cd120561a99306855746fc1554441869e2b12155c29b00a60aaca0a8543024a02146a294eb0e6212cc11694a506020684294819b2952205424a42ab89660a6c6a2802100a60aa4092822d0f42260c137930705560d7c1b690df2aa625d46f782e500a6008447284410dd216c456a8135169d0e5e5538af115a62c641cb8b208557008414d87a104de4e4c0ba88c88543177446d41258552014c010829b007e049404484d7052208ac89b87310eaa26bc33382ab069e17348fc816904ca23044b7831d05421a0c1d6849b154621e449c866890f3008451d85e71e3119a60108a6685430a8479b412589820c9409244c180a600fc14d83ddaa3e52cca5c83dd11690496029829b00fe042c08484c1047646fc092837d017e25f2092c29b0982014ca0a854729d61cbc8df887904ca08ec084810b0cd20da41088125130a0c2a43cc4c10536008443c44c180a60aa4010829b1a8a09bc62e8109021600fc4c19433013a266a154c05300420a6c4d184d7098224ac389836f250e4944154492b8536014c4958087250a0a6c01089a31256310c26084d7189212e415485d524020a4a495c29b00a64a1c14d80211346014ca598aa90982135c25c82a889830a6c4d1805312561c3c1bd9137126d0a7e4e189c1079a380c14f8f58897f396426084bf053e326a4aac7a1260e0d7c1a68fd10b990aae14d829112164fec14ec2ab1ebe0a7478342ab8556558a148d0c7013a0db414842a185560a8476c8ed10d563b7231ec95b117912e62be8b230bfd047646080d080a704744aa84b90036008414d827712ca1d5c31e80530aa256cc32990ab04ea00347e889f892cb04744aa829b01b61fba154ce5905521aac3ca49558972006c08e89550bde17d43ae829b0e2625ec53e4955823a17ae14d85ea91fb437c55148db86ce0a4a154c999053a0aa46ef4425990a109463048d9932224022f5c75d249a397446d44b982260a6c08e84b90fde4cdc06d44b9a6ee09da095c72f09710476010829b02560474112836d06f6180c2f5912312ca26bc26b82770cce0e1c4aa88330e6223cc1a9890b15964fcc1a3915128f917ae08e837b06da00844b285cd135e4ba426b82e98a66047e08f8a5d05c6309208fc2e905ca28e208ec12b00420a6c08f896504ee04743aa836f226e20cc26888f30bd60d4c26b8fd10d42194c47e94f48bd70a6c02889bf23c6013492f93f3029e054c7028545003e12141f3411d823e00844b2827702560a6c301837d135e17ac46c84d728ae3f44268811d06be36fc14f8e6c91b30a6c028866711b2107c9f9929891b30a6c26888f3023a22be1a98970823f04ac010829b12ca22bc3aa836f226e134447985cd069a047c41989bf11b209d2419c2910526003c2a290aa823f22bc1b7802104e24e8408f45cd946e173208fc02112ca22bc3aa913709a20dbc095829b04e2047c9c987130e0a22cc131884f098212fc14f8832915f00844b2812b0536180c13a8277272a01444578a3b14cd26beaa582e905ca29124b2c12b0225255620f879b24be151ca0b48fd80220932479d54305d20b944f848d9a4be213c4aa44d189a2236208fc021053609c49c987a0823b013492f931b029e151400f811d023e0a544ad836891b3550c09a95b68b9b29441718c1689a30ba41729554888326cc2208cb515f24114631444185ca2b246069045186104ae14d812b0b9a09dc8df804927f6547c35080cf1caa5344066822503c6027ca1d915b070e230420f85470e5e05d426884408d431d6446c45cd8256008414d822d266e09dc11d804927f650ec8ad93772a1e53ac479825f0a8a46fc398872f0eaa0974a1989af06da02fc0f481e30b9a13e44b49165153e432c24088fd12ca06f458c86a1163d259624089c9198e332466283530272354a47ec48100420b944b28b01159a23f443f49afaa1e03441be88c117320da2095c12b287609da217c42f092904ae14d89cd1fc60a6c13b8049139a547ca5a80cf0c060334112836d25d223048ad89af0a8604ac24889b4939b08b413b804900420a6ca87915b138f150c45f8274936b1f6c1e449b3985a0b946574981801a005c94490aa915f260415688ae92cb2594aa8499b8a9a25a24cac5452159264619f82748d4313a4350497788ba4dea413c827055635324bac2052bb2153445f496f85361e84a1e89aa92cf17bc3a885f50e0a1a7439f495b8e6e0d8c1a3469f802e1a7a457c95b162e0f4c45744af8a32145422d86e288831104257495d95be51824adce111c320f4469149399e320a846e8445388a6111a43fc44708ae461a37dc5d10df31b8426f469f801a1bea2e7ccb30b9e32e2336c5250d3e) (q (ReplayFast.packedGroup 6 0x15d4168826904d623cc28991230556080c3ca891311b5144e14f802105361b9402944d78436285a268c4d1062a0c8474244d19d760c4c7ee42ad855a0a7c0108053053612fea2b86e485c72304a1e42d185a2506a156c29b00420a7c02982ad0dca15d413685130dd10b461b79250855b0a9c029802104ce0a6c14f857512c20a9c02992590042099c14d829f0aea0a5447986e522464ba410189130b9a1d24268834d137d0a9e02980210536250c14fd35b054e0a7c01082ad04d6170413491bf1bb62e942598b8905c50ab69ad8021053e0a9c156826712110ab601085c1237e12cc029863b070e080415885b90c7215d414a801b053609b415682d109bd0ab692c85c10b7218e431d85750bde174c06e896b05590e5e34e8346853f0e5c9af822b00420a5400d8053040a43342cc82030aea175426f8021219a16648df80530c7218ec14a801b0536170414f88c709650e5e029829b004215d4928836f0ef50ce634e919e85d31c7454e429f8c7218ec2ba8d9301e24ad414f8c7a85a3238429242a78536008414a805326b6534c6d492af0b824d6c25a94090b7218e431d857500360a9426f88cf22a6134a152c8290c9a1202150c19104d90a763459412823f0a9c5324053823e2a3402992e90e91047e14d829d237e01440108053023e16fc1339123040a0a6c150944324750a8601080530d86047c1338295003616fc891820505c2157439c873b05b64ba41af836f0cbe0a8422d888c85431464446429d8042014c2df915a852323e417040db86be0c242aa945a80a7014c546829b01b6047c14a8021052209a44a0429180a60a54136829b05220db406742918536036c08f8397004247544d4945b05bd014e14d80db023e0e5c14a80210af609ac133925f05c24ae416e820501da23e486783870eaa1be4028956912e2200c029829106da26da148c29b004215ec8558011052a55a492f8339060e272a08fc29b052a008408f826b0522515c1558a8c8523008408f826b151a0a541cb84d70536008408f826904d600fc148829d054244dc39891f9069e1732150c29b052a0aaa08fc29b052a0e5c010811f28ae23cc15282d10f420a844658955232d0b461528397052a0a6c08f945711e6448c10180210b7e4ba4133925f032e1734268834d12e10a961cb82950536047ca2b88f3004216fc2dd915b04da0a9416884be854b515ca1e84fd002e3f44131411f915a0a6c010811f04560a9413687a105d20624464920106ca1bda174d18318e61bda152c397052a0a6c08f91370eaa26bc3978731115a135c010857b04ce497c8fc91830b9a0a941b682e8854b00842bd8295135e135c14d90ab06fa199c1a7800f2ab62b2c59191f6823f22b414a839709ae23cc40a8397052a23cc45684d7053600842bd826724be22bc1bd836d135e20cc08f866706a614cc48585cd15960a92457c29511e6134445748ad852a0a6c00d8021115a08ac89b86f90b3224a4a8f8735013250f447c48ad852a0e5c010829b11e61be413388ad2a4212fa456c29511e6135c14d829128664dbc02385450aaa0db41b784d1135e1a0433383531d2d1ede24d86a5051f193414742e3852a5574171844188820d4c575444188822b521cbc021053617041cb42ad86fa21e426982ac8f471bdc136474985360a54067450d8d7a1432172c1e312b90a56010829b266e036c1728749115a0a549ad920d23aa1b9441387a2852b008414d933701b61d2445682e5045a4d7c14a836d104e008414d91d50dca1eda14ac22d26be008414d933701b61d2445682e500420a6c8ea86e5104e1e8414a95d9001e23423a4c2e500420a6c02381e30bd61d24044932104da24ac07289bb03fd24ae11691ab128e066c37b81210f351d2617281e30536257235ac7490d69239608488a709c10b96582829b064a180c010933701b60b9445691d5022609ac3d095d9034122b687c826911310b961728089115323e48d548798aee1934340439781b6212a172c29b266e036c116802126be53ac39782e503fe226412d839706da516c370c54511510e5e01082e505364cdc06d889904d246f4116935f04b6099c0ff80e529d61cbc8df832501ea0df41af8365042222a461784b50ac215dc22186fa85cb008499b822d26be0b9414d91d5286609ac3728c5c85cb0c94116935f05361b84172836d0c064dbc62e42e58dc253ac3a091bf064a08b49af80ad05360e5c9b782e50c0612fa1cbc325045a4d7c14d86030dc209b4a758731045a00844a389530dee0d1c1af8c5c85cb0e5c43c82e515a22b5c563821909e6179c8ff4879872e0b9454a48278af6497a3d1d5d90f4104760c4811c8df73aa43d190fd2a063aa43d183cf21f91be6a48915b04d91bde2cc88be8deb233c30046e98696232a372c57512650b46168931511950dd6a1983748dc300842f5c57b22b5130616c826c897f209c14e817913550f7637086e50edd0ab639f88ad0df10a7e37d852480a7261c1568ff31b160f3c7fd402180a60a6c14f8021055600fca8f893b01320332155c03f07b904967f586ab206d0086092863f024a13043a8829f0036014c010829b0e2617d438285ef0dea0aac2f580db0e7e1a749ad837b06de1bdc25f8669909e4ed22f5c125098217d42f787130ea20a7c00d897a8983049431f85eb02490aae97c898f0baa) (ReplayFast.packedGroup 6 0x2ba56dd07d206e0f4c6d34ad9882e03ac93f45fb89362a8a0edc8b30bf5073e0ed81cf04211c0e2ca8702958b1cc45624ad5801a3d6a080c0b702012b2601b8dcc958b1cdc39d866c956302bc4ad4aab829245f24f2c9e50a312a0e541834d06a62f1a554ca2f016e2cd22a9c21f0aa52a863a594bf0d5b1d2c3564a8d88ee4dd2537cf971ae20f3c7d0411fa6b6047a450c7db042222840758028922301242bd90aa8d3b1a748fc48dd8416105a462c4f722f909f605088dc846b048446240df846a037c13e47f18dba43a208fd1bf023d183e2378a6e823f047c13a442d8e02072208fc5c1122209b41608911151a047c1b5949126be08141008379130a4334582955d096612d43ae8377160a006c607884b0e36434404a842d086e183c7d784cf1ade01d41da411f92220de41b58377151a2614582811f084a234430d91d3108644b405b87f1129204d45734a83955e0d3c560491184ea2444550935f040215d415885b90c722c1400d84b30a062a0a550c2b1160a35a2488d49104da2c1400d84b5096642ac006875d26be190486882030aa251e44884a8d84ea2a3455082c104d92a8655082f10b4a2c142598b891f0e008451989ef145e288410e868f0c552a862f5826c9523079490244bf897e516a546c75d0c8243443088b83224e25c211acff1046a3602541c6050ba2174c28a895a94ef11c428c4929950629dc1fa892895073fcc80a83e920052a0610b89fe94ff087c10c89ec94fb2a6c2e792d915cd29ee33a867d09bd29de7f783ef1fd1032e46080ca94e336341918d3894df193482b4a6794ce0c7c18a8d4e94cf35fc1888d5a8bdb17b4122497192e23faa528c3e91f510f0e71683c2947704a41854a17942e3f024dac597136906ce0d9837c85e30bc47c3459f9172137a1e1cb89078651fc2cf8348946f2c140674a1d914e0f5a50bd00f06323bfa50ac4e7150111e62c18478942300842f38630941b183444449fd82520c32289c5131fd527ce237851893e33f4c7e683cd1fb517fe2aa85fe93d71d1c8e249e795c22b624adc95b139b279c4e64023919e008a4f4c1b10f41279e1fb8b5c93cb07840ea821093c7174ca2e49e183c63e624efc1dd03a2084237ac5432361033606583770199155e094802888ab2c1430144498dea180a0aac8a702a9111e2ab844708aa1122285c6fd1166142a4eec7d505d5276e7498f05062e3f12486c56924ba091241dd49d0aaa20ea094c12912190f9e2eb83e693b339cc7c6831b1ef5275e78592171b9927563a786c693a7174c54f81a093130de403989888bb702a41b5939c8baf175c2ed43bd959e0ef20c0c135030110ee262843a93a32c8ca3d49cfa0c20fb471c49cd9c2a0fc481249cb9c3e0fb4825499ba066266c82e4923924639da4e4c31f1f69270e78f93850c3a0dc24e0c52728f5172e96185fc8827104c20892fb040a083c2e549bf8eb21a64a7b49bb92820c324dbc94127fd26ce00f8918935f37ac7d283f31f6526ae2788b7a92f71d3c4bd49a9a5f625ca4d1cded0341266e1f68e34877b0ef439f4645a5f6191248cc19b034110c621889188bff151c2ff49998c32105a37ac57d0e0e1bd24cbc5431ec5264634e86d29033155440c498f80e64932334c1910cd1007619b801c80130cdc00441878132061a4c3c0212799036e15c80da8f530d4c4cb4771a6ba1dc23a9c0210f510e462a283908b530cdc2d44517866e145a07ec02101f90bae01082ea89ff1d4c27f49838e96462a036c16700d910fe26284630a8a0f9c00f8547087d17be1af8547056615147d18296846f17d42f78b050036137a0c3c017030d024e11b80928767199c1d949818e8656c233dc2410cf525f622f937e80e7008403949759f263e941f68dea855f3b847cd82af1bcd25c658d900c92df39d477083171ef925967ce8ee1064639d214ac29526a925867f58e8f08ae403a097c653025d257e1fa8fae92bb0d1c99684f892b7416c71983ed2061114e1638941053111262248453207925566f58f9307f23eca4a0c35f058d24e677f87b51fd51b4e99686d2922310b44884937a37a037413b4933a01a3fac1fa90089257410c82a83cf1b55236e46d84b292530fac80049158ca635b20d9c01f036650b2485c7570d8d23464688b78886f0c1c21b830891e723cc5ba48f7989e3054626853318451abe3a186670d5d10962128cb291e732cc57b8c611c8e3212472cfe5002e27e2470c6551231236e04284e102e6049c24a48d196ca2dec2998b5290ff32e45bc92d91911155e8c3887f2332111a28ad39b0a29140e2fa87510aae140c29248c98b821d44321863f0e2656ca463d045177122be137928704e919b6336873e915b2f7c5dc8be121ae2caa414cab317be2ee48228bda902b14cc558412f8ca204ba3d0c0a707c51e5605f80c300511deeaee8be88e931cfc1b188c48e3b19349ba46e989de2b0a352c8f72a82464233fc1b10999197e0d88fbc8bab193433f45cda3863732289cb7f20110aae01082aa897f177439f43978b0642b2155c2ab1f350b462ca86a4836b4c340da42ad8c821844893928c8557008453842a7868e0e5c398873b1ea10a7e08588e4852b257c48a8053863e3aea010c0210536014c14f82ad052a09a42ba82a712c10a5614f805300420a6c25f8021055a0a6c14a829f00a6)))) (q (q (ReplayFast.packedGroup 6 0x18443098b2d053a2ce43c585c12b650a765828a070e9620b48e24255a6b62cda0acc071152601f49ad9137166e1d5438f8b3a80e301c48228b27219e54a41a981591646281c1928b3b03df13bc1d94159aa52211443e8071208a2c9c039874b120a1d744908b3b03de259c39f87ef0d165492038c071166e2c149ad935f140e2a4c822892104020814a948b27167610644238255164a181c26a84e909b2035c0818353165e2ccc1fb815908ba3e12038c071152601f438f81a3167501c6822821d164e433c5928071141a281c2f28325167509560d18a930eaa41141a98b2729d6433c5038b2500e22cdc14e8f890e2e3e2a038d529108e181c10e80d7020a01c40818b2710d621044099131108a20bc3a592a90c1a4a9c1f9840505a6169c127825517121ef4598880707750a763a585e10eaa24149ad8a93208a0d4c59390cf03de2c9446d80730ea61cfc2d2829c924313bc455935b1525236e10f91c1108e181c442c0d7020a20b603a8b2a8e3f13bc3a38a07043e470442188750bca1c7c17c866716711c7e2f284ef266e281c10f875923e61b24392888500e644dc45e8a93164e0d3438f9337140d1c7e0ae882d165518ce2e986328b9711849b144b98e2612e22b5d0d308ee455227ac3070612007c2b54375a66e2c148ea83750aea172a1bac71f01ce0dd4443841686eb0dd438f80e704d24ae4582921d23aa01fc135908509ea08b41c3855b0e6605bc1b892b122291c7e1ba8b05243a47548df826904d6530438f807d12420b1c084810b01820e1c39888da92430ae427a471f910e22621bacb0504d209ac1ba889900e61c7c284cee313923e1a1bacb0523aa2da4135850906ea2482284cb0523aa01f404291bf243a42c45b489a30216042403f8509130a2a0a284c971013e12cc28491dc930b01f48df826913091a962c880590d4908a62c8822895eb40d481283ef206127761fa92ca936b0fac82548a984ce09ac08f48a385ae228a3d1c03121dd03ce02d80f28f3f3dd457c450f8a1e2f223bdc47502a51bee3a586fa8e6b0f3c82646fb8e9a301237bcb35157a300486b8bc28d4b4f9416589dd0f7508be11791fc8cbb1ca4315459b8b361972344c07d160a4c22272c4f109c9094e5f08bb90a662f2a114c2cb00b2094a062c58f04a90226361822880fb0224062807d022622a40a0942e8b430d7c58b44f58342038470642f78a8a2662174c4f50ef509ce3cf83c88453219c9ba419595ea3c2a062c2292246031407380e501c60384107820b04e6022403e8229160a0654665932109560bdc0268249124e429c86f85a104ea200c8ea82e88b43098c71685a115390bde13b826d068a47542cc90df1ab204848478452818b09cc044920b018a4c8406082f700fa22ea32bc5b10d6509ce04482728ac34a8486f43458f4609da139c11300fa08a408893dd11f1059e05383e4828731cc8c188be823b2ffc2d88c0081872b1424a407d811201f408980bf01860524990868880fb022403e40dba32247e432b86a480fb01f40b48229177a230458293f1068a0bec12e82752922244a03ec0db0322036c08e8143264201f208ec0db02962ef4114811c81b702245de8f0f02ca059c06d93210ab507fe58289a081b7460c47c8229177a036c02490ab0df244dc2a1873481b7129c8c1822909362ef44da8443160a03d413986f904ee166437b85c303fe15842bb80db0df52f066d38d55063235ea087c8ff021d2ef604481128f432be47d744c989921e825d7c58726c126d6044822912a611d40ca4273936a2a8c13944e589ca2fda273cbfd09cd138e5ec84e317c12a0610a8a80974b078caba4ba384ae4ae25cfcb9914652e765f28aae97330084a6c8c04972737ec6004b918dd22af25c0cdcd1c72289e1918dba8fbf288c50f8a27145a1f7c51744f5abba13d46014b7f945a28bc26d8a3496db15f42ea4b5d91fe394c1898ef286730ce434e4b5b88e64dea57ccaf9261a2e7c2718b92938303ec6dd433992da0ce233ac7111381076e33a86fd0e0e076a157c021055d154e01085528e5b4e343964af989e22be2546c6c31519172e58285ca96b311f4af44391866e0e42493c241124d267611f899c929b006c582894c8f6f1cc43db48d98e62236239ac23d0e6902ae04280aa8f671d643d942a58eba0a924b4c23d12d125b6120896c914b080445244e798062fdc2738b34829b05345614b5594fe14c25a4c2e717fd2ca60108bb7146a0b9c6034aed88c22bb20a6cc09179241146014145829a05140144b2380422c941738b3688831104aa982e72ab913962728b3494ff087453f4ae395c602a22b2c6ab0ac92c7e1ed855d05bd049609290329637097c1a44b1782520c1a57cc4fb15f1024669380911b3d23862a788e0961f09642d64b0b83b2073445a4b038022562a2c4c68f02ba1622142c28515111cb600d93cf0e592bae1e293948a2f0f346bc43c583322baa076cc7b01da03c41e243058a2e0c145444afd9d363adc1e98d4095d72bac716854328892be62728cd288274e742094a7d8b9e23442128a7d22b221fa544c3db05b5296e5448a8b149e14cc52d46b18e961ac24abc23f04b60b644ab4ad5839e2b522abc23f05ae0964142855695df03ec6e94aed891610f2575c1991c5a145c62382da95d33ebc5ad8dea95c30f6c16f4adf8146) (ReplayFast.packedGroup 6 0x42b400f8017011a4abc2e085b90c7218ec582801b0a4a0a3c26f899d046e2c7c2e983df135a200c57c85d30b8a15d403c802105d2138c46782d120423d941148f3f04d2098c3278341155612ca168c02107d23dbc82583cf045236741348f42851f18e4582801b0b7250d431d92af0b82140c3cf420da55e0a3c168861309260834a1a8b05019e149417789c512110bbe2728070841b18ec2ba85b90926155414782ef286a184c95785c10c722c1400d88e1177610c4106820b082e1f34152449385a216e495785c10c7608dc2928af90e0a44dc98742d1a55e17042dc86390c762c1400d861305a212ac249850316da0a52249d2af0b820b4425a82210c2616e4582801b054216740a3825900c607344b442d1960a006c2ba85b9114a137c2e982d110c2078c4ad42d18b72229411b8575160a006c1478611255e170446b88b105a2088426942d1a55e2c1400d85750b720a3c30888a511ae22c411b85c10c720b4424984d3a376134a249c01b0f6e31cc0438081125a07aa168c4931326062c63982d091af11cc3098294914b0a3c1bd9434851f0ddc17786130c762c1400d871b0be218e495785c10b7215d446b828f114a083623086df0862133c106820b158a105c2598aa30541235e2f885750c7218ec582801b08ba42b400688d70e6e1434452843111ba133a452c639106a229246bc5750c7220d431d8b0500360834452caf90a491e7e89b84b285df4abc2e0863b05dd083636f820d22251c162dc8575160a006c26f82370f3d193e86f896d1711149632788b10e0a1492327c63b226e3ebc80486bd0c9e1a8c41e84b28c9f008435e8575160a006c8df84b3158a17c454145258c7218ec29290790c9e21844548f23063e4022327d0791d6a0c8480445258d8621e2218c54f2226187c21841738afa01ac2d183c9091e0f1c11e86c1119e137c32786530a4a188447140c382e6030a0c4d1b50312098a445c4f3142922261fa8a50910b078c442425384a62f7a442c2bf019d21a647b8af305ce296a41bd0d9198920b63618682900f11c446b47cb8e621cdc39d850483cb079423893cf26e51e2e04f80288f0f079402390a682a3011c0a8876116051df69cf82988ec3042c0848a1c8d3b11d494943d784be1a72113c191160652e425a83d700ba016c11388e88ea703b497d471f9b1a0c646ba47198ba620da36ec71513a9122624485fc8cdb2b647b6461381ba22a2308c5d112fd06262dc8276819701f40c78189019500ee22b803a8c1315dc9e045ed80964f122eac4611e5516ee02d805d15a916de02081911279169ead280ce8ad30ae416f40bd8ad202f41e8888a8b3f15a41e880570f45163e5df89ee8ac72a8c86f8aea88ab36a438b84548a93213c02d800d114a075c45a40a7814e24fa286c66d04e5142e0ce8116877715dc361846f0776415a282c73f03924a2c28244d988ee525a25bce4d1df6113478044898e9e142c4bd4419a31a54a20d3c141034d101658489fb159a1da458343bb8e121bfc326859e876715b42f643818e320e0436c86d70edd0e060ef8718853b0f0c9f14255842e02d48af415985620df2081c5770e7e1b742ea407180e22a4c08192451669040e08181591671040e081807180e22caa049c699253901c604991bf166a00b459d874700e22cdca93884510fa4cdc59c85b106a655ba049d1bf166a08745038071005a2cec3a39527108e181c03a8381053901c60388b390b82024c926402d805a01c459c402d84aa00b48df8b35266e19e44648a070d422cdc593874d2a7e2caa038d1bf00e22cd212ac755237e2cd410e85a504aa0ecc59c874b2a522114423887d0c0e4a9459394eb219e281c4428b248767024c48285bf0b76143212ad1bf166a095459c93371192281c59b8b2316561d341c0d0cf2a7e2c9a12ac5a50eaa46fc59a821d01262414822835329d62c9c4988a07219e2cc459190df17121a8c36e85bd116e1522016d1bf166a00b44648071167100b612a8a07237e2cd44838903166e1d3465d8841108e2134898860710d60e0459390cf164a2c8c30692a9254e01c40164381a37e2cd412a8a07165e32ec422878d02ba0d348b8429d964a2c8c8b34255a37e05dcae5416182be32f2049c60900e62cac0498b3902c22cdc58286150c2e281c5968b2504aa2a4c03a821b22321e043be878d105e44c41c0957710ee2c9c598824f1711095612a816181262ce459580730c1224744378849110e281c14e8a9302c21224598849f19762cd214ec887140e01cc0498b390c122cac48e886f0f0a01d410d87872232035c1dd409381262cd42548093166a128c5498073298e054c73b40938a56024c081d4571525024e59a8093166a01cc0818b370c2a0a745964103843a01cc304810282c32cb43108b2501ae2a4c1d9816116690ece3108b250c2a2cdc03986090e76127c5958b31123a1f2c434824f10fa12dc8fc834f164d05865968615166e01cc304821f0207247c59540938a5601cc5958887140e024c03a8b370c2a0ecc59689eb1675024e10e874d00e618244838903197622244208847109a44c4303886b0c6a00b45928621165a20c41f99280805b158c10e851b0706035c43b91490206041402a858f0b9200b404780750b6e2164857876101264bcc0b0879887772c943108b2c87672cd403989050c2a)) (q (ReplayFast.packedGroup 6 0xf7e01b8d171a260efc1fa8d0a877f34640968cf1077e33dc85a858711cd0efe23a8007077e3442096c0371a2e04b41fd8d12825b346401b8d1707e2344422d83df19fa10e468583ed1a1e04b418c8d0688730fc4688843f07e6343a1efcd19006e345c1f88d1108b610e41ef937b1a150f7e1f88d1108b602b41cd83df025a0c6c6834439806e345c1f88d1108b633dc091949a87e30fe468583fb10ca344a1dfc469186d0e3e290851f077d00de1c7803708aa0f7e6788d0f07da342a1c7c57f006e11541d7838f19ea33b41f8940519f10e3e68c8455006e0374a03838f064633ec1f88cfe806f233c22a8d1919e200dc6858719041a0f7a01bc8e91a2a00dc1fb87171a2500de01b85d307ee344c30294350b0233f423384ff1a1a341421c87b12849119e22b844b19ee119c68844398ed63cd421c48e98ba607545b448e7864633f2467cd19119e342221cc4391a21233e18f82c119f917f62ba8717046e17f435e86c5119d20ee6788d1307ee342a2d3c615107513fe1e680150927439c1db4455858a124c28d85a70c06502422a93af2722442c682802100e6342c27f8d151fda2f6c1e9811d131233646744455a812343c68583e908aa344a2d3c4930b4d226e1e683b689273414162807309250ee6290851f00ae0f3c1dc40a780420912051c0a3014d1126301844913a920f6a828f12835b06b49228221208e2a74411c3c90816208a378c89b058d197603e801b010e020437841fb83f600845d688e1147a23a4566865d06ee2ae45a28379187256fc61f41fb83f6239c4748acd03f60dec5a2813511c228f41b78c1f033a095403a8c2a83f719743ac8c3f03f6452c5a28c3f1876197441e8ab9187120f64748acd11c228f490f84f323a62eb4421912d06d64c6460f41fb85622d14615883d187223a456688e10f9a28f20c1c07504362114423878d0c0e060c0fd875691d3515c32e486b91d6140a32ed1bf11d230ec61e8c2b187219745d6837906d60ddc61f8c1f25b22d1232ec5b111c228f43a5933b108e21ac42087eb043e00845088a5f193e197461f872506de0dec60f8b45062a0d6a474d1bf26b612d2473c3791759239637c811291c34cdc47048e38e8a4cba0aac07d02aa0104023810c827304e466348e180fa193a40bc0210bce205a46ec7510e390a8e151885a919b1174466435b833a0d6a46dc93b13c63fd2264c20b099251742aa89988d7f298c5eb80b516e10b6616c86be91b313cc10c91d3225e477a46bcac10b622afa45fc02100ea542455f48b180422eac51282e717b922961079564913709f414c47578436490a363c8072409197648f85b10cb9185e007801f0ee10a16007828489cb1bd4870425b866e1a4c2e088f50eae185c363864d0d9e096c13a90e309ca09ba41dc75d0a0520d60c080fb29e11bc611086f0850b007c1424771961e1dc22b0c4990ac11fbe1bc80728f9b01d41cf47b78b62106233dd2d71b190a2633d825d05111ece09088e68f3f277482f83e920ed00163df90af00091e661e7889a860b30bc489428b86ea044a141c283060906961a981a485130a2c14489908e37020404381ae867f1cc446f419b857e08ec024819b01ca0814105915b0e36150c19f88be81c7039411d804903360484071820f057e497c38d85431cfa459219fc79901c2081419f8c6912b90cfe19f9337041e01f48df88de8f33039c716473d9f6216347cf471b8212523c8ab47058afa15440e4470386ea03846a284e08d3723ac3f744398916116c21d801f087119e61b188bc8cab0f4c1ff464fa37e12d221fc43f08c642940078011107511e682e83eb07e619e470c86550c9e11e47668dbc88f311e41918e448cf341741f58679206519fe04e81e90572034233cd5110cab193c82e83f307d60fbc81f8e3d247a3b342398ec106464222327d05d07d60fbc327903f01ba3cba327c64f20ba0fac819464fa0ba0fcc1f595111b965012321c71513e5190602380ca8c3b1a2403e8b052615036e11580da83b708f40ed46138eb643420d3c04524b505960b281a68c230b64472460f84322a0222ac2c508a90aee58282ba8b5b1cec46c42a984460aa211fc23f0f65105e19b8b1e81d718543ad8411082e39e4075865507ce116c24693aa85a72104898884d07061e64169815b24dd167633c8ca0822f07dc08b452589e60c0e8e992bf0e7a210c2f08279225a0c0c16345038c86075432042bb85762682272c2b7250d138e24780ec89a73b8c18f8f868617425426f825f061512be11f86e7273a19fa249c1d5249910d630c83708863473449343df8afe4f5a1a0c61d0822165c2d1826e8673215413a42d1858209da147c28f09f613bc5ba428f935632ca11bc575172e170c3818c9683a752e49c7805b00ba074a106c20d0bea075406e936104ed083638b81d50ea217e4106864300e62ba2106cb050bf23f8a0eac20d03aa1c5c0f0c1e708e246fc28c41d58c7608340ea81e1070d075631d820d0aea1c5c11b8b0500361c6c2dc84df0ba607548df896a83ab07541be883d095d08de10687170c7218ec45b85c10c1e184c42f420d960a006c31d86390b721704957820d002e08dc2f8801f001e16b4147871b106a15d430985250c9a22dc42f8b0500360a84259869b086a0ddc57c428f8aea098c19c864f096508de106800f0aea) (q (ReplayFast.packedGroup 6 0x75421486130559009621485c103aa16e40d680250ea221ac156c2ad12a9009648b84b50956146428893e712b222942628024835b17040ea85b90c2a12ac25a8917181e43441e087510a3214440d6848b098a4402227c9c11ced10fe4458a8509ba2a2a21ccaef1dd510a60ea90b3001e46f42de85c10b7210a43ae891710d60ef44d7442983aa206a0a7cb0b029d040e2e08421020609ac2844053863a014a156c86b0559108e2e084218eba21aa1f8c79f15e90f9e5598bdf177255ec5ed4165a6b62c140b295210b82193c43081d503a311c44464165a37e099c2e0826903aa05942594189808e09740ba90df1182249a0b2c2b126be0dac10291cd109e059416388d31095059658284fd2892437c0c441038206117c58286c30aee0f9c04b91b7007e006c0ee81d106f622d4a2394b902ca00a21f3c10308de0eb41ddc1d51119040e8df882d0776040a1f1c097236d040e2dc8b0500361b0c2bb87510f82040c3288b6b15390eee582801b0aee1f2a065c0cb12a90c36186871507750c363a8830c87771b0c4758f89238e0fd47c2430d8d861c72169c8dd0d050a66361844f23aa219c1dd40899152022200fc01f05fe0a62069c7010e161c541f1830d00fa4d3c06988bd05a5034e3858715061a4d3c03e8b0507c61c4c380865304820f9c30c855d07e2167425683c306ae2e242b088b301a618da1f8c07d096612d41e1931c87cf19dc33e84b4861b1c54389830d06e622321f1c36f26f10c36329836f061a00441cb437386f60f8c1b980ce87c7194c1bd94e487c309bc13b805f125d0b4e25986a30741000e00182d287bf000c31743bf80064cf21dcc0031da903e600180f8876f000c42843a18e1626c21accf871cee1cf46b78f9f06b220249d1438f9f66257c7c94381924e25721a8c26f278e09da113c19104ed07e63a7838083e7075437241d7932e15d449a417f8e66059c0bf41cba02e3c0c18c8fc282ff174c30a8acf160a072c302858102fd072e30a8acf160a0b040bfc0a30c7209da0b3c5d3160a006c2fc85f50e2e140c03986150aa20f845678167224e2eec00790a515d104b64f7821d02ba0d440968845039628d41bd8071026a05fc3c487e106de56145ca41cba3a601c41b68533144504b63a5821d0741046e517807d157903ae71a86271c6d02fe1628b0501374ba40674037a0d2418c9cc8eac800700dc0f9809b000617b46854003817e026c00180370aee165c36185c31a0a344c4358751229d02fe04d80030b2e00dc2bb86c30b8607541fa8d16813702fc037809b04ed000e0018d0c817f342404d80bf19c207cc01b831d0622337ca188ce4817f026c0018d0d19fa018405f831d19ed02fe0f9803708ee06449da89e102a202fc14f4005800a1f443138986813707cc9fd803680d3005c00d920500d2006402381cb03ae228204cc71323b6325c2da85771ab204b426f40978132026c49f400387ce000c0f980371a16344404b85450afa345c1f58d0f07ea4e1c6894097800634441f38d0b01d633a404b83cd03f2345204bc0eb19d2046c3b18859000634441f38d0b03f234542c6916f0d4e00dc22f937f012e1c4c68b4097806e117c32881f307d6025a0fcc03708be07cc361837526fe006c3898d1706f610e2075c0370006344422f83e71a160ec40f9851d0a360f3c0fc8d150d864dfc3898d1707d6343c1fa809f1a261bfc38484c5118632b407583e283f30f9c68583b90ec621641e780370006344422f86510b1a4eea08dc3e71a160e3c44d81f8812f343c1fa809f1a2613141ef93aa800707cc001804b072e00da001cd0b0006111422682270236207c4028096844f33dc0f980371a0e1ecc689400380061fe43b1881d1dde025a001c0370a3a147c1138eef0846108400181150a7a191c1d183cd079e0edc66f8a8d19d50ede67b84d9006d089e40f8805076e025e44d838f03e600dc04b8d150d8609a41ba8cf308ee089a04bc38f0772338c66f83bf19d60f3404b43bf806e11dc2bb86c304ce4bd46708ce7062233921dbc81f100a0e3c1dc839b006e0efc1db8ceb19c615dc36185990b8622a4673831d19c10ede1df881f100a0e3c0fccd0104d234520f9ccf1076e10fc21483f1006e1c4467b847d0cc21c9c0fc81f30e42147c28d8ab716b2079c25084a9199a2e3ca808cc2885333c41db8429087f0fe468b4429885234441db839b10760edc01b8cf1087e0fb4687443f8ba6527400f8464885333c41db8037089a3bbc3b587fd07f2345c2be83f10e220fb4687937d0ba62c1400d84291a2a0e2ca258ce91a1a028c5b08061015e131c205850d0392236c29b94c488531c44237863b0c721b0c5b643f1876e0e6c41d43b7806e100c6854097876e025c675411b8c96046c21443e7880600da1efc48d0e120f9a1dfc3cd0926512a096c5d10d71025e290851f1d9d00de0968d1919e20f7c01b80971a220efc68584570f0e33da04bc44b2a22342a01bc3df025a33c468c80371a16012c1f88d111e6a2084407923d08f633dc33f81e91a06025c68794a1057e239a1f8c3df025a33c401b8d0b0096118c1d4403787be346401b8d17025a33c41f88cfd07d60c8c6878cf70632027c5488d0700fa13f21f8c12d19e20f7c01b83f11a2d10e61f58d0f013e1cb4084810b024e13821f8c04907d6343c04f82bf21d5) (ReplayFast.packedGroup 6 0x3d3c04685c505010e7e1c587fb0eca1ff443183d3073d132e7c383dd1cee0c547da925927f625521eec3dd098b3dfc1898f8687bb04c47c98d6f071620043bc8f871d4a23b479c8f9f15460c847da865301a60f7424c8d6c89732bb47bf8fb5062a3e1a1cfc04d0d5614fc18a839f1efe579c7d743f79f26123473b8121047606448b1883f1f5e0fdc6f588850a921e52226c44d26f63e4a258c48d1f6912ae2bd859707ad124e0988f8704d6248a246c3211f0d11b654b93a91f3d09fe1898f7e820f3e1c083827f1f0d041e021846d1f5e4fec0838deb07f63eca23ec0d3159509fe236865308de09fa236c3211f6911a622d82a4873f1bbc7d9832d85824a1217fc5590a961802126c0b7017201c20ffc57507ad06beaf681531d1d046e582811b00420c9499b81af0d1247841a98f86835f4cdc03e811b004246fc0ff80851f1612cc0d78fbf063e0c8418a8ee91cf63e041328b89240d06be2b5824d1cf60c74774411ba66e46fc0ff8375160a03d40d7811b17b630045ff85b106a640641929138835f46fc03e83751a8a07fc582832529d61cc40d78abf15822acc5c8861d158616c43339087298a42320d7c325160a1bec037821d0a6a210c43a81af06a63024602839f09de0cb403881ef86da2f4a0d7cb050df601f410e8535045a0c9403f808500de547491f84b302b607bc1a3846706fa06bc17f87030421119e116865906da14a43e341ef829a07bc5e3446589c204240944463ab223bd204cc09910ce19c440c4457991a3562209c41304ce4d5222ac59907ad10a603988ca863310a433180fb1bea0c646e444298e3e3542211c3870e6615a2209c599062d0fbe0a9837b105907660e681d904210f7673b832112460c4c7da8acb1efd07b62a6854507ad06ee10e874b0a6a211441793470f1a1a348f883d10c5503fe0f681f503ee01d407f81bb02f90ea655f89ef155a4a9c55e43a7919622e41eb42a98c7e04ac26584cf0416447c30f404b926e42d42a583a70a8e2ebc8de82a9009624da154c10b021228ec09484e111820cf413741b18e5a4454154807f0361012e0258baf0d3a0e5c42f43a7926e012c04b80cc873b066c08842a9899e133439c809f1fda23520d3ce95073a4072003c1a701ba001c5b18276834f104c8e34007800e03741ee8f26800f001c34e8b7d2526069c03093610a96100c2f084230a8a150c1e38491092e126415480dd08510aa60738061008a3cb4154865f036210541b89459012a1e82003c40301ba0fbc00383a70a860ea400683c9091630dc22b43ef87de11b406e84651e450fbe22a90b50a8630bc231846501ba0fbc78e446588aa42d42a1840308ea11b461780dd28c6119423383ef20c1119e85a854308c5119606e90b528c6150c19183ef1d56118e7a689df22123e4222bceb31e420c8c83944558806037423a846d0853518c1fd8b80834f069c24d8423a6c2150c9c244138af2165c85983d7001a12649b343dd880641fc1ee847507d70c8c75c43dd874e0ea40038543001a4e2483843d7804a170a1e0d2fb08250ef61ee88ca87772a8c13643b39b763a6c1fc8eb8873b0c8c783437380fa006c2a1854d07ad0d7616084b8862f0094304430d89de22aa16dc6670831043e1c38205021d0b4e169805314e10b4e6a894851a610abe3fa8cb6855b08541a9959c8557009431f42a5887a2e2487d41d5857647920d6c04d06ba35b20aac1910b7504b625d8094821f0acc16d410380fa054c111815481372c1404d8025112d01a60968a20806f28cc510812d145d00960d682a5004a00f40ea80370b722c140818317063a01a41b9830d1ef600841d9406980d200dc21488a90b7a1704087410380d200dc21488a90b7a1704081810fa88e043a081c2a5004a00f40ea8069006e17042dc8b0506e6040c01088eb07660b4a081ce73062239c2012c2a503aa009421488a90205075621488a903aa3c9c03483c108a90596069944682070fd479140698852040c0b2811e806f00dc01081d5004a10a41c7403783aa10a445482a5006e01a41fa8f2680d310a44548037004a3c8a01bd35b054a0ab420e80690f6a0aac1fa83eb0f5620740128429020616f42e081d50b720abc24084b509621d6c3098483006e0e742118a6e873b123c401801707790abe03482a5055a1ed41fa80250852040c2e081d5071e21ac6d0875b079e12cc245904c855b0a942e0802503aa01a41ce844307ea2c1400d87f1195241e2155c069054a0fd4152806907f200941568e3280d30754012907705560a940128429020607542dc8b0500360abc22883f70f6a11541dd812128aa22343cf8069008e1e2a22ac1d51d710eee21488a903aa2c140b282a106322e946ff42af83aa41fa155c1d5064641fa152c1d508520a944548f1107760c747f942a58b720aac22a8457077600e42e082af11d6118c1d98131004a10a42de85c1054a1a021d9cb05003618943758a7b0b8a0eca231c5c105a5115e21488a91e15115621488a91e160eec2148323206d0f06012842903aa0c7449942af877610a445484551dc10aae1dd842911520754582829b00420abc1558e550781115618e8f84878304c44b2889112dd0eee21481ad1d360ab621488a9160a05941508ba4835b10a41dd80258b821084214802508de11c4454817a804b00942e0875b10d6))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac26d8bf881c7038c03483530cce1d0c01091bf145e086c03a85890f262f0c5f886a302ea047403894cb17620ac45a4411d8042038c8df8a2f00ea01a41a986670e86036409a8181030a56d42d2811d0bc21a6a071c06906a6199c3a180d902ee00848df86eb01c601c410a9159026a51a437b93b317ee08b45f89545261e05d4294829c81c72c14034835301b205dc01091bf0446038c5ff894d0376061c5f9817506da2e24233835704be2a92071c06906a6199c3a18021237e1bac081887b10ea1edc1b68bcf0da244e4379406981b200848df8069180a1d140718bc7219e2ed45cc860d1466008460084ef03dd038e0108c0102ee0cbc0ae834d03d6038c91f824f00de239206cd2e901b107be10e94e9108620440f7806f02261794056865521a907be58286eb0236180c2f28da481b301cc3ac912304061bac1be863d01b201d499b801b004201c409a8ab902ee56fc5e1834d24e606bc7478789109e4b5c24c877b077a20ac6c08bf11b120f3490740d9a66e2ae4010807100e61bac0bb8a2f1576163c7e887590cf20df2034c025160a00845198075056201c409a806919822f9c12684fb01b21e72034c0212b7e3002016c02100d20084a7e868f155e0b6c9a28bc9026a00b20f5ca3318022f1c56086fb2a7d073e19b800f291a07aa0c3cbff10e23012086c021006d0396192818700e62264127940100fa2c1499b80e5237e53ac3a080211506038c822932281cb4cdc039889900fa2c1419b8021039e44a4132837509c22acc46b8073113209648f280e5280201f419b8021045a04340948a8313b5073e03e8021266e2b04561818700e64794146881483630ef496f88ca835b1b141de86bd097d0436453855f09c204320c3c073280200840c39337178d061e03994010d4e008403e8a83155e0c948df8bc9246a2f0a091c6f500f1041e2f287450cce048c440862d0e46041a091c6670e521c9463b86ae820f451c37941038cce195a016c37b0059038e6008bc70df6549c0ae841b108a01c43f2833305ea07ba065d4b117d90236010802e8113163448640798aee0f5a017c0790112116c017808d004a21847c980cb1f6a07c433a91248197032c269408d811a032e01780790112116c0d681b100f2022422d802f035a3ed47c380cb04ce0c542348f7e81973e7c03c808908b600bc0d68fb501963e4c2b781071ade00cc7c381231f621aac1c2889d090605dc21d8ae512e900be03c82bd12ee0af403c808908b639dc0838f8704fe10f42458f9f090635bc0bc802f030e2a5c3b983590ec6099c8798f38811301e404489770206022608380891f6a02ce13b802501c502260598faf0112073a0d6c1230359073e03c8461024602349bd8f93061611440e7408d820e09da044c107004a02240468fb501c71b0c2bb8c70811b02244308f931f5e1144071408990c23e4c03c84611f5e02247da84510119073e7da81ad8ca206b20d8c4b900f1038e7c3807908c23b8c19889c8819725dc03cc07901963ed423980e308de040e5749377071d038e03c80cb1f6a11dc15e40cb89a6198403c844301ba12c473b808d820e02347d88f870af63e4c6b7831504ce3dfc0128f3905120c14128407980f214240658e770362073c2f08955110a038c08141cf9f66032c92c8e768363032c44f8e76819712c403ccfad039e01e4065844d1ced032e23f8f93088a3ebc0269259156e079c06540799f0e3b8c0d88e7700f21b0c2bb92f506223dfa03cc07908fe3e4a0e7c1cf1cee11fc198c30b0d863e1c54686530d063dfc18893f91dc50c2e7c9810706163ec20e7c1cf0d864dd432984c4839f041c7d881cf1f260c2e0468078839f4dec0d8c1310579061e2368d6e820f041c1d681b11f69041e7c381871cee09fc0c38e7709263e4c08380788363061c2468e76830f01040c8815506ea061c7da81cf08ea3e4c7c381b100f1073e0e7815506ea01e461b8f92839f01040c8815506ea061c7da937b1f0e06c61fb83151efd061e582839708ee35147c9807927e616140a987cb06f647ec7db91550a4e1aa4360850082ab06440a7c0410116064400c8041029d039e238815480f30af40c381e3030e09dc1cd82bd1a8a01042db80e7039e01e40d885d3071d073e0c884710ec21b1a0c3c27707360af40c894f315d1039e1cd82bd00c209bc2d18e2d185e06449da818701ce0e3c4aa8471039e054215ec9231f0d061e551848f0b4630bc716823d00c201040c893b501ce0aec57583810f22201c0c38ae8851315ec1358a97051215ec7c98597185e0c5c1eb90fb1f6a1a9c3628fad096215bc2258e77009a497c09092c912020d54141859b06163e9414d8f9310e61efc8ae8f4f12ea0af4892430b809a497c09092c90a762bb448082830c8e15542cd8623081e19bc03c86e3039e1bac9ea425180aa3ec47c3803304a23ed484d8f7f06620c2c3de877700f605dc23b83ee86174bcc2c5860884a301547d88f870af600cc2b780150eea1fe440090af0ef201ec1a680551f624bcc128858b07ae318c62f84a3254e3182182cf391f2635bc019832f051200543fc90af14a64bcc7cf858b06090a2654b88f1122502366b7823b1f2616941c587f90f7e0f7473b804d09963dfc0908f871d4a3ce41cf8fb527e61614329909b28320a6c14485ad082e09741c083550616) (ReplayFast.packedGroup 6 0x2f445e283b90f3653241798bb3059a0bf207bc09300e2038e1bd8c0725d20c3460240b1823a2f72049c093146201f455f80e3064a4564603409381262afc10c800b129e252ca2b822b226e301437d87310eaa301c8e984f3108a2104421887d226244b443a8bdd09362fccaf089810cce0d3c8b992d90b8e4b4c9a58bc50e4a1b2c5fc85ab0b5e05a48fc94c92a8a1e94108824f17661f1406a82d501620a02049c4f10016024c0af8bf30932024c0fa817701ea06e460288ef16a9024e0bb80f50372024c6028b55108a1e341564093843201cc5ee80750a5e21144218847109a1e34896860701fe05f40e280f7077e0f7c1c18bc501262eca005cbeb00161a9c071945725d228c4a068abe80172fac60286fb09d2253c4a5815b00fa44dc518875517ba087c603933b0cca1164589884510861c8c36586cd0da21f7443e912d231e2f442d585af06da1e9c2a080710f561f5c005813f0266071c5c682390655056e6028beb09d22afc0ad8a31064a22ac603415b980a2afc4368beb180a13a455f821d0a62211443e878d0df60d4c33591710276121c3d481af0d62056c7478bf300de0894a79868b069206246c3424186f6301a01eca17007a548a110c0cf12b5034610b80b701a1079e333888e822f1d1c08b92dc839b1b0c18b86f50b2a164c1d0414990fa0eda0a3c90f00ed05060a08149028e08840e683db0f9107360e6814106ee0db40f3822724be151c3cb41cd84420ddc0e6819103ce09044e3925e8483089c0f3c37703ce0dec0a481471932009430181e3111908d61588a36814f00c4053423180420952114c0210451088e1be86e709cd08561548f7528f508063268cee83ff080c10789fc80571fccac8802b1ba502ee1268a330176286a0fbca33069e28820f8c55323a607dc3f3884283df13bc971417f909e01042184129843213cc2f388170e4a376205fc2ab0bf204ac926837711d6448c05f8201058205fc13b851516c6256a068c5e511c5030e06183751a8a042c03f81090252156c08d40c38186030408d40c3807e034415c83751a8a00fc06184f91cfa0d1a061c24306ea09bc2b181ef007e351403f82630a861534061807d266e332c25941ef807e03440858109084505b601f809f0e5a03441ba810900fe042c0f78d4504de0a7c15c856302da0b3c16f416d82da15342aa896905ee27a20b6c02907ca197c7f6816d071107be085824108c905460a8872d02160dd404f8d4508ca0a7c47f415187c60dd480583e3048616940258151021601fc77b826f138638b41b88415010627e20a8c3e30096090c0f78fff00fa2c140178021201a24e47f5844307d20544804867512c107be02585e112e1072e190831f1cb50436446937d12b5011e47e902a8083004c017402da82e5642009c02d009a004c020826d04ee011cad08599004a3564a57810c836332dc53582e71865011e020804d04ee004c1368257005a011c00781b103da38320d8c02d008e0134163804104ee09b42cc80130b7e06c42ec823e836301040268013005a011c13682570361004e0e581870025072e92280128363003c706414bab22299c07d843900570c546e34013808e01040268277002609b42cc81ff009e22340d8800d04c600b416382d703da00ac0a5875283630de4016414b897a052c0b589e48057003c9014013805a0dac00883070082013413b8025001a09b42cc8263059200b4010804f008e00ac007801304f20b1c0cc83c50362072c178952b03de03ec1888df883df349c6c8841d0f561efc15180af1b39072e0f781cb1af60c446c241cb8396385470f85730f31072e0e585710ae6026481b41cb848a072c3d580af0f7e0a8c81241ef9e2e3bcc52b82f51491072e3cc83ed015e412a009c041009a09dc006826d0b32098c010804f008e004c1e28ed71eca37746b18f690ae603ec3cc41b1910e0752009c041009a09dc006826d0b32098c02382d721ee01040268277001a09b42cc826300220c1c020804d04ee16fc009802d050e1b5413682d9036213040e58599008e515c3ac81530e7e11c436f81f1030606d41da81ef087d07c60c181b5076a20e40f7c07514ce0c620e5c377005906c61438956805b00b49ad8147226e49143aa8603009e011c0e5402d80e60134020827704da00942cc802d021a35640d841cb94ee22320d8c073005a04348df804f008e051625e888c821b1d647e888bd06c608d2016c041009a09dc136859900e6004c007800d04c600b4891820503620b7a016c041009a003413682770b32098c072810d0e821d5401680250026003c1be92c9028a1a0c0e5402d84da093c13b80250b4a46fc010836d15060f9c0a681eb005a1bda086c00d0082013413682770b32098c07291bf00e60084023800f070e081416f81ef03e20d7c086887915060c620f8c00f1c26009403986e1052d07be13b836f03da0a5a0ddca35158606ec5f041cb8042054c065836d1fba094c5ce8069146a06ee603850f1811061e3af823129e6148a0c2c021173d00f6ac88a16806b061401e80351c2906165648f0a81df03bc20583410791060e23181ca82cf174c30286010e1e059a0c0c36b06f223420bac46f0ce90476034802e81c72c1499b8c0481b3060c99d4069804201a4071866706a61edc06c91bf22b201c40bb82b1229612cc25a872f2916)) (q (ReplayFast.packedGroup 6 0xa07fcc9119020de409a807501fe08c45e64167837a059c07e81bf8e9a142a09cc13925b2059e62c8135069a3a3a09cd1d310821fac86f82f326861f3464041299572515c0de92e901fa29cc509874d027229e4279812906d6036c52c412981fa2ae49748a73142604e453c8129145104e61b792e928ae059c0fd90cf0271059e9749457059229640a9892506f228a4010827b02720de47e88e6301a620cc0bd4139837a292c1a6816681fb076409c84a903ae024c0ea8b8711c229d405a82171612262c0e3834d18da433c0fd80d7194e01d407e87810efe1e3489692ff037d07660eb81db03aa2e1c4708a75012602d401080cf1b6a07540ec8cc90346054a0edc1d91992076c0d18b0883b70754ade41d9998a07545c388e114ea075c057809282730764375813903ae076492281d5170e024c4708a75015e33120ecccc9198e07543aa91371612054c4c583531d1d075e0eb83791991075e0ec86eb027207545c3924503ad07660ea8b8706f22ae466481d7998a0dac96c8c8e8273075409c868302a6262c75d41d583aa0ddc5f541d580420a6c1bd92130c060dec112912302721a0c7df41c782a6262c74741c5828245f20d7d0250b663cfa0d5c73908124f844de419f80c209ca0c4c60f14fe135a0b7c2d300a620f41908e51079e393a0b5c6d90dae1dbc0ef416782a6249474741618fb6208a0adc87f196104fe09f85171af904fe1e783d31fa904be0128096825742141dd4099804a0262079c0f3040d03362ba834b03ad025e8df812b06ea00fc0668375012d04ae1358269005e04ac09790b1111a44841ba945729662c5426385db058e10a2097c12b0b7e42c42fe812e825742c40958575046e04be086895b06f2059a095c02f04d20dd48589121170604ac0978b1509662e24220412f86ea52ca095d0b104d622341ba801b03220a6414a40f391123712057c4f303e1005e6d180fb01d50036006801704c21b4a051c4d5221e27340518ab0810b182c3a6883080b70174a2b805d1dee02146c780af1e4a010c0458a6125d2016a057c0851b1e0c740a78b9a80bb02146c7805d1dee0c7419083131e4a51cc23e89f080bb05545cd405b9b1e02143348b9b004e008403980710d3e04d44f78aad249a0b9c0494027810a006c6c7813f004e010c13280af0256448444680a3098e2c540738ef702b651cc2c2846f09921f2c369805b0316020449d802901e604bc20681c90d09016e19c844100ba016c36e91bf13c9039e07393b482b73bdc1908b9a82570b0401340af804e0b0431f4027827e02146c78f251dee056c31f812b02aa09bc0b080531b1e017c31f85f90bee0214013897d229e256c10a927e804f18fc2f885f90256006c0e48705004e096c4fc86730ca6194405782a712b60ac41048be282c317e40428d8f014652cc4ad8161229e11bc9b884a90a7105860298ef682b73bdc792813f010a363c0ad815502c2028c4ad817500a505866c7815b04de02140aa8f251dee014c09f8085003615f40ba895b021a174c1f281db0dfa1c1c24492fb012a14120adc13f010a363c89082c70146177c4d48e0c827f02146c7803f012e2032099c10508f1030e084810b0ab6049c061408580fa363c08d93371a8a01fca7591bf0e62021425a84b30ab605bc21740ab92e60b1a042c07d096612d46c78a61294a0c040998d45057602140399287027e237c24a80ab085619b2042c2c100fa12cc18080851a8a04fc46f8918827f1cc439b873b0d4607541f0413380fa0c044468e7d2acd04c63ac8e8081ef037407b82bf2531041631381018042002a07bc26b20fe00bc010800b0c4e41f2071c1d9109d03660908475162205040ab409381c6036404980b1157e4cdc1a98c04812703dc07180b1157e024c5f9800b199628c45ee807502c21e3c303810081ef2ffc07184f101262fcc0588abf02be04d459e40e380e2038c9748c0481c701c40718bff06f6301c3a180b1157e024c5f980f7199628c410d81e717b903de0588353157d038e120874b01622afc0498bf30f72211443e81a481b708748e0912f263102c60588beb01b601c49228bff06da0dec5e884eb180d036e03e80d9946206e4067824d001637aa06ac4fb0fa502c62528bff01262fcca2b8c050df602c403e8a31043e002c99d8845108e1f9443e860701b22f1420f806f020a035406b80db04ae2eca06cc34f1d1e3d4c95b40b1828201c40988bff00fa28c4253846108e21bec0cf8bf90dce142c5e8409381262afc058849f17fd02c606c8beb01c601c40498abf0162515c60240b18162024c55f84ed00fa28c410f8983108644b4a66924681c70dec058cc07016201c40498abf00fa28c4005811681b3024c24d8abe8163024c55f814100fa28c410f816b0016126c8be8beb00de51d44238607020a03540d584eb17a1024e04980b101c62ffa058c0930ebe125c1bd849d016253ac51840b197d6301c602866517ba05dc07a80750d0604ec1a98ebb274a19ea049c0930162301a049c07101262ffc06c8beb064a4e5c51840d9864a03dc04980d881ef0d4c24c8c0481b328c45ff800b09321bec06c8bdc8127125c0bb815300e204d4665800b1462033c1268db480173704049807106f6301c3a3800b01ee2afc03e8a310936087c99d8bf310821fac9749137180a0db439884270d1a) (q (ReplayFast.packedGroup 6 0x3c2c13b8061010900b6004802f005a00948df80be805b3fac016806d00ae0024040836b013a3c2c13780392742085201cc02f00420d5c65f86a70d423f44044941900723a6a040c02d00da09ac7858083063a053c74d402da37e00241bb837900da020c00d8081226e515c043836b0e5e027478580bd028e219c01640bd80b6056c092868308de117c818891b03690276004802f04ca0b0413582bf05663cfc81a90331c2a11ac7b2406d80da027405e8feb01c3020c0e6903706420c5474d8fcd110a048409e888c817b3c2c03680e11fd5029e46581ec813b01b48108d9101323fac81b809d063e3c2a04ec009005e099c16182b71e7e38547b280fb0d4901b600482d1005e40cc6c890210012008481a8b01112602f470a82bf1e15015e02b92fb05924084004802f004201b4133826b1e7e0e446c882330f761f0c3ea809d056a449c0d7409d805e029c70a406d8012015c15f90210592015c02d90330b1a00240178e15013a099479f8233215e2164938806c813b40cc0048057204200bc6c8889300db0b0481a4057a042020c01780211e1603c40bb806d00ae40cc2cf8d911fd6021618e93b51d35015e7f58f0b010a03c40368177013a40840178021022a364402b87a3039a55b208acf0b010a0b24041801b001200bc010803f04d23cfc142859100b213dc79e81d50072063474d40f1813a020c00480f10ece00fc581826905722a22078cfeb1e1609dc070c1cd046102a60a08640813b3c2c01a8e152042020c04e827702aa03c204ec02f0592008404e40a781f60baa04ec085048a1eac3d790af0faa08cc1758f3f01f609a46c840858ada15c40424089a04240cc02d8088810700241bc822d06ee00bc9129337199653ac1b5872f013a0dd46a2808316020b140d08ec9123203845588adf0865020e7f5807d160a554c25980830f8d0276004809d29d61cc47f59225045a3c2c0898947225209b40608649068a0e04108409d8012366400482bf006200bc1ba903304ca3cfc00490351c2a11ac1598f6480630b04004c009266e00bc0188207013a09946c88209206a160408a8009005e081c04e82650062082481a8feb0042515c05389ee801302a4004411581f6455c70a40a9805e00c44c74009815200bc103809d04ca36440188209206a160481991bf022a44dc92c835d0e1e23e409285ff188600240c241158042024c05a88d70b6201d451940b5849e0084458825707cd029e92c80b4813b029c04e80a9806208244d09034814f04540188350813b04540188277160a0552018c02f004200940498031015240d42f28143013a0dec59481e9051502760a184d5015240d40178021004a024c2f2809d1eca1724018820704ce3c2c7f582691b22029c3d587bf00e246fc0d68e15051603ec554916916521f643aa8843226e44b498c89ee835b02a481a82071fd609a40678953064a187411680b5118246020a1c0a9111a050c1bd8325019d050e054802f111a0fc404f90350042009404985e50062081c7f58269165218748c080b4815302a4012860322160dec192822081530094872409d804a250c01880a9040e16641349121013a0fc40d6807d1e8a08ac0a141ad806202a48908f1b040e099c08acf0b01e308447f540e5955a1da44f74031805e081c1338f0b1fd609a46c880a7004a08f4039802104ae03c497d82370062250c4b981ad1505029e053831f0ada021681b8099206900c6017807305be083c1028f65046e081c1348d9101e2408402b838d25f6039416482671e1600c47f5802500421eac3df885b010a02d40098ae1022a47241718e14810b008404989ef156a46fc0428abc846f081c017826904b23fac1338f0b00e608e416f80e911f2004c49382368473081c12b8feb04ce3c2c16b822b0b4208de0e6959081e303c4115802f00e603c410282df040e095c07282691b223fac0108237016a228c70a80fb0b1d08de0178073040a0b7c072820704d236447f582671e1600844f780fb1c2a228c108c31d1d3503c6478802f00e603c416f8211046e0d9495a4237840e096440140f1840e0964078880283ab3c2c0178feb063a3a6c00981d5042b0c447e64207842a073410a82071fd63c2c118c31f206d086e1ba826c842b08244579034840f0094135857b042a081c1d29034842b36442bd8f3f005e01cc7b282dd0596455c01780211c2a0a2c42b42078412099c2f08911040d08262f0802f206618fc082420795c644820f8c9d906420c5473841e7858209ba0edc219060507662898b830e2e1cac01288fa83af0ebc06e829483ab0484493827d1511071e0f6829282cf0c3c16e41478eb21d5427241298c8a051a07fc723154102d66c881791d3500b601680528007515c55c84ad25d2515c0a98129157206f40c480fd00062e1409a8e8f069a31ac5c490cf194a093c0fd883700ea48b2001c12901fa2ae4a2b81bd25d20624001836f06d603fc05a95ed17de252408e86be816b03f455c92e90252515c0de818900060dbc1b580ff0e9a008490f80b5246632aa07fcb8b00e24c14878400381fa054c0018b6701fe2e2c09cc6d103dd03fe1bc807116e21d340de933b2a7e49845ab90cf03f5000e07e8697037a1d6409c816706ae437c1e182f31976211442088470f1a1fac30380ff033a0d6c36487250e7e18840fd82e701ae) (ReplayFast.packedGroup 6 0x36eca7f81791b7600e41cd80b2816b00e41cd84710167496444640abab46026201cc0ab1c2a00e406e8dcc809f013c06c40399c7200e451340ab88063852053c031005d0276003860281370e6c003857d06f60432043c0070c7d01fe1558007810e026400380251b1e075c5ad807e81330074017408796c6001c017801d004a016a003c5a7010e38b4003811f2982079a043c5a71c5a021c2d3820d12a1022639f848f033d021e036811e80ff026413b407d80b6007202ec31d1b7500c601480310236044a01ec013070100c6014811b0052254c11689470a521be471688c102224cdc1928b05003a24dc8c0819b00ba55e4272816e803b007403e8b0500420c9499b91bf0052024c5598be117be029c5ed401d803a00c49748ab911924d6c010803d144a2acc5ed80712b7e2f8201ec01d006200f4891821325d22ae4012809b11924d6c00d836b0d26242c31f86610bc2100c321828f0a2623cc589861a807b448c10188c90eba009400d8fd10d321a8458d8653007a1b3c31f403d80e618f40ac40318842007603f8031004200f400e836b06de0db4456401da37e00f403f8031003a00845328c6117b632c46428377016500f603f8031003a2ae49748a6518c200f45ba815d069a0224642407f803a433c04e403d80420dac5ed4031803a01fc010950715662bdc867836b157202aa00ec07f003a00c404390cf06d602ac0188087219e007401e8c6518c629241a99529108a210c3c6912d014e319c1bd883516a5029ea94884310ea211443e83530cce0f2c3138418807b14ac00e8031010e433c1b5803d043a01fc0ae834d208a32d4534808916f20dec09c85ce811304d407c403d9912411462b4031803a01fc01088b115662f7c86788c6803b4ba403f80b506f20dac00e8ae715364b6457d401d816a021c867836b06f24ba4053801d16a62ddc5b78b6516f60d34305874d05ea1b449608fc1086e2dca00ec0b5010e433c1b5837900fe00740448c66803b04d4891820504061d64974815d069a04dc747800302fe038c96b801d093200f407682c1021e0afc1338030816b4ba403f80211162024c5598071219e1d3420d8bb8814f01fc01080a71162024c55992b917462ee48df8bdb016a1d34974841b00e1029e03f80871746472c05380bd15720ddc5328af7212231846428b7502ba0d3407c40bd814e021c8e58ba300fe0ddc05591bf14ca31846428cb1016729345ba40ab836e0de41bf40a7810e06648e5807f014e27dc573821f06ee0de454d82b30a4a2bea053c087033209e495c824f23962e8c0538a4914ae05741a682f506660ddc1bc87e3141e29ac3f69252814f021c5d191cb0a5601fc053837906ee29f2053c0871746472c95c824f014e0ddc1bc80ab108a1e343f280b318ce02245a940b382ba0d348b892952672000c17a8499190502ae295828f2281029e6318c872af632d49748379055e2dda043c08706f206c2043c087013b46fc059408786ee02ac1b592d9014d01fe04391370eaa4914a2b8021013a22c45ed8a2517c22f7c5d1807e813b021c89b8755248a515c1bb836b013a02f45d18199030209e415980bf196e319c0e08c8a817f086405f8c89084e315a05fc4f303b502f60d880a725b202aa04eccaf14ca10941738ba31859021e89b8755248a515c043837706d602740d880a701564b64059ccaf14ca0b9c61640ab941e2ddc1738b40814f321c52b82e7183902761bb875506d6056c3a082c9219e060421282190a6a211442087e5102602745358cb718ce328c645945f069e0cd45369514813b08642138089a5b2315a043d245226e1d54a2b802111622f6c5128be117be433c03fc21f084e2ee2032cf091d1d00a6014806f02260afc014806f04ee0194014806f243246f40ca9109266e07b454f4065848600a4037806500fe3b6c716407f843609c2032c02900de48641218065001203d414d85730f320304063905107ea26d404384c700fe3fb41f280a704ed01fe4a2822f0c86414c18f8ff680cb46f413b402980520024032809d2526117400493610b062d8c06e803900fe001c04480ab07d641fa055c03900120374a3182ed02520b1a044cdcd1e4e0fec791407f96fa0022032c08900530e6c04e8065007e042c084807f018e030405580b3047a0994014812702d902ce1ba826f057e0192055c37501560afc13740ab858a031c03f823d04ca030c0ca406580ca0dd41cd826f0166274c76480aa81670e6c582829b22421cac4ad85cd13361c5c20e88190f5a1d94059857d139e1aac9b589cb1d9238b2059cd4507360a6c21a8e2d00b61ed46658b0c80cb08ec02189b3058208ec1cd84e1224202cc0d08ec9153e153403240b3860201f466594eb266e0cfa04ecd990166044c6d38d991aaa01f41918d4109fa2f02044c04b0011021e07a8f230f324132042c54f0b324fd2041c5e50c61007e00f89ba8103404c7c48627202901b620181d680af03ac01740399d9a0022018d00d1b0a402c7fb88931c0d00b62bc845480133fac0168f0b00720022016cfeb005a00c4070402d801200b415582c100ad00b601680579e1600247f5803986d60c7c18e8311206e3a6ca0c8fcc805b00bc0168b01001200bc01c809d1b2203ec15f8e14807346fc004837706f2020c5478a19150e4b641b58a5c805b00c47f5802d0106)))) (q (q (ReplayFast.packedGroup 6 0x112434b8aa300da01f2019c023000e00ca011c13100460de400389d08263008c1608007052a055422b8276804700bc09886bd0d8a0de400380228263059400e806d00b62a8c0b9813082cb09bc002827482931d0c3468149034903c6078891482c3001414a40a7a9e6223201cc0a7007100de053803682bb029c5bf415b814e56220acc0a70311000e05380028037006c0b5414f814e053a0aac0a702a9054605395a8828f029c0c24143814e07da05dc0a7017504fe05381ba827b029c0f54137814e0ea2099c01b077904a60538350824f006c0fc4125814e079208fc0a72a41046e053893e8233029c4424115814e1d9a089c0a71749044605387de821f029c594410d814e2c0a085c0a72ae904260538aa881f3029c0e140f78036228207ac0a70d2903c600d876c81db006c36f40eb814e52e2073c0a72ab9039605394b281c3006c17d40d9803613e2067c0a7019d03360538a008193029c51c40c7814e28a2062c0a71469030e0538a2e8183029c4f740bf814e28ca05ec0a7144102d60538a468167029c51140ab814e27d2051c01b09bd027e0538a088137029c50f4097814e291204ac0a7147d023e0538a048117029c4fb4089814e2892043c0a7149d01ee0538a2c80c3029c521405d814e28aa02cc0a713fd015e0538a0280ab029c52a4043814e27b201ac0a7141500a60538a408037029c00d400d8052074a002c02f008600a4002808b00c209ac00e8baf00b5001689b87550326448c021800b065a00145ad914f11190016021832d0016099489b873123f21d54922819322464d6c13581910052015407b805706420c540068167005e0c84105935b000a00e41bb836b06120c1c434854f2b9e00d46de8e611d8e39ac2e4808f04523a9c0b083f31d5d00d619086ab2a622e8466e92d919390036159800d006a07c202bc043065a002c5d78b8280ab099489b873123f21d549ad818b032200a400d893b0cba1c6c1b0837d058203dc0f8935b0316197489b87550052006c49d871b06fa0b0407b82b304ca1cc48fc836104d60644002c0551d1e0c6c7e28fc71eaa001479d405586420c547448e5f1cca00147434049a10a2a8c1374031827e3f3c7e583d11aed002e15f805126ee00c4024800b29a25524494403ba03a041480d400b857e00c47f1800a806b3a1c0828e8880170afc005826522ae15149bb823500924fec018802f006a03dc1c9816700732ca43338184806b0afc13291570a8e15142f5804927f600c40ef92e9137e0e4c0d980c880170afc01880cf047600c49fd8049057e08d444293770bd601448ab8543006a002c0f48039013e03ca01cc2bf006218a2005c6f92a3e02b401c81dd03d2192400588c500424ba48df836d22961cc4541802112ba095c86581850902111c1a982e90809002e03980210016073c04f88c11652098c19e91bf02662694ad4403980e6008400580ad01920eac03891bf291a56a4594826309e61a8420f818506a6039201ac031057e3f8a018c029045a0e74018403385fe0332018c113005300a408d401583d20542006c5ef215500060008e39001a0734043400180023dcc6e6400d9c0e00046e680b51c0e00e41cd800d111a0054018802900023734073805c801b00e41cd857d001a05d4086400d807200046e6857300620a6c1cd8035002a025c12287ab0ec615f4014801b001a1c4438386fd0be638cc4ad80331baa22cc2448201012a00ba019ce3500720e6c05184010066387c02d80590fed00ce0d58088806300e41cd80310c0618cc388895a806302340498015012e015a00ac03907360734055400d802a00c40008dcd1c0e02d470380011b9a0c446fc805d01a61aec360847721360484354800d0e9218841e340318002373401c839b005e01f40e6958e802b00bc1648039000237342b9839b006a008400a8e1f048a1eac85782331baa007470f803907360f3c924805a802b008401c80011b9a15cc1cd8035048a1eac40e801d0062138c07684830922122c70394cb002a09bcad1805f276a017200ace3100720e6c0e688671c72130c08c93651b7614ec6fc400180720e6c000802f007600540008265005e0084457863f01d6024a00ac0390002026401780310736016c03093b51b76381c1248015064238e418981651bf1005601c800101320e6ca2b80b2800300040e68e388003381c00083211b75000670380390736073471c80010886130c1338315054a37e2000c2670072381c0e68e3904d6349c019804d0af600041cd8dd5023e015400a88010ef201ec1e78e1f11e212ac0cb86c5062a37e40908901060e481c141859b24b2448200ac26b00720e6c0e68e391a4e00cc0008015079e387c2cb84ab0d8a1af492c9121111a3d342eb847128ba25e40de403bab460072000c00106a6381a000c001039a026c0bb8039073600ec05980988077023400081cd1c6a373401c839b006a159c04d82450f5a1d949b58e1f007636ec703831d1b9900ee03080a72769000604d812f1c6a00e471c856f013605dc1cd8e07016a37341328dd50166159418a885910ba37e485787ff007636ec090949708860e8c1a68001018902ce132805b00c200bc0188854813705dc69380b31b9a381c0bc8dbb29e600e41cd831f1c72434c04d888c816b0c7c71c40b39a4e381c0bc8dbb016a05dc6938e0702f2) (q (ReplayFast.packedGroup 6 0x4c01c8019004a007c2e5811f013a073405180a1229653cca1380b10305028e0268019004a061a050c861000e013400c80250d8a051200cc0a101520284a2b8039044e00e402680190541028601180a106ee53cc3bd888c81430ddc085409d825200e68df8119007211d4238809c80ab01541a68043163a4a9c56b409d800e223201cd1bf000a01340098039013a0ddc0a990a7031e515c1c3873104ea12ac54e409d800a524492f403984ce0464002804d113e00740038038809b013423f80f2809b013408380f2809b04bc026408f8bae028a02cc7450bca13ec02c401b80361774076865a8117027456d4033814200ca018c9b901be0c4c0184083820a069a02bc05700c5016606a886f112a479a02bc08d00ae46fc55e40578086015c02c80b9010600bc1bd92e9219e2b0454180f88107010c02c80b900ae087c556860d05ce1c3435b4059811a01643748ac30bca010c10f8343108620441fe83d907fe21044098399155a14ac0038ab30002105407a80eb156a4474a2f83d1168d01661bd80578086033c12680008087038c02191bf00b1010e02b804306f2023c1b592d90155015e07380c10116033407492e900ae16c404140e990de21248df95e300b1030601083770181039e1bd808e81c7023406040e185ce18343e7886f10ee05cc31a40a7825e09b203fc0cb024d01e61bc837b00e101461bc805080ef0acc0b3406780ce04fc08d811325b2055a033c34d028204540aa92d902c1018e046809280834034190907e80573a3c00fc37b21a6029c0a9401984ce09a403f859900f200b40f6816b0032097412b802b058e007c42f90df0baa1e6c00994f3080e12bc03b402b804a00aa00fc01f058d00ae01085a5028e46fc09b835303b10066010826704d201fc0b58019061203844a0802515050066133859900f209a403f812d03da217c01580130082098c00c806700c6038c012818f12f20b1c1b280e8808300b402081d881c314ec209404184ce09a403f859900f205ac25d802104ae09640a580e702860ddc1b582c70c2e0c2416b885f0082038445d414b81f6052c29d82d282e71694127816482e3073442f416d839a05ea03fc07f08ad03f603f80fc820301fc080409380fe024a0a3c07f028d04f603f813c826f01fc09b404f80fe013a0b5c07f10cd05a603f891282c701fc5a140cd80fe03320b0c07f15e1056603f8ad282af01fc63a415580fe2c620a0c07f154d00a603f8028827f01fc62d413180fe3092092c07f1895048603f8b4c823701fc5af411580fe2c82089c07f18f9042603f8c52820f0374094817a81f301fc0128093003a04fc2d8810680a346fc01780f90212014414a410981f204240058294821303e4011810881f300941728ecd0229029e1bd80f92b3e044c0178021004a004c1779427014e014423d8182814f0dec0128007019e029a08ac007014d044e14a80512b3e001c1bd80cf02134a641d98321170503e601187550909000e03f800280ab306c1738054809b03e4011810900462184089804d111a0de40f0404d82260074026802310c20ae40928115015209b427e8562822b0024a2a83f50e6a3682089c11f004a008c43080a6809b209c011804d02322184a2b80a6809b15ec0268119004621841eb84ab0b2a0ddc8df90a703a22a72087c07f000e04ac24e845681f302a408940f3821e049401180f303c603e2087c0231d9a2552084c86112a9041602981cb1e6d03c60788aca81ff1e143ab40f78012361434e83ad02c103a63b886f0819710b43f7802e817b05dc0ac40b189aa088a040c85310bd013e01288be8077001408a403995ba00241e99110804b515c9ad81a3237e00840588039004a001c0278c031802433c3338bc317260d3c1b6803b0d06454422f82230101013e05e84ef004202c43a68039004a00740b2824f04ae14b442288430fca21d40278bc701d2032c24d8bf50d22058c99c8315067503a68f082f8809f1d34296884510fa199c2d8804f0e461ab205ec021016200e40628c091976433c4228bc910fa1a3c1a786b5017716c400e403980424d6c8df81a328ae024c0a3810f02a200e4038836d007a1b44277804f86524c0201cc021012646fc0a880bb021e474c421887509e6051c01c898122e6041407f4025a26e1cbc0d18073023600940b382df04d20964105820f01d223e40e280e100260df4a1f8368807b008412580b2804b00940d1810f237e0084058815128ae051c0e691370e6208ac2d28039017a05c41b9816923f20d1c08482690242013c0098141007a055c03881a908e213cc00e80f7125502f68df8151000e008409886b3203a53544418071109257841b68cbb06861bb405e85e3016504c601081548237515c0d191bf00420094058811b06da48040388131028e054408794d502ab050c1a782e7174d04c6098811b06be0734039885f000a099c1484131823648041b2822b0322209c4bc82a105ae0d1208dc1a3023605041be411ba8ae01cc08d800504ce23e417081c6823704240e684f510bd042689b8731083e09a48fc40bb8432085c06140a589ba486a04ec32115f901f6268900f1f820c6c7474023a37e001e0118007013900ce052811a800f008c003837b006600bc0f980cf00420074000809300e2042405d84f10b621c5c83a4033806605940118007005e) (ReplayFast.packedGroup 6 0x924007800107ae05ac1b5801100f9003e00180dd00060014017801d01162a62001c003039a0a52001c003009609dc001803b02ca008c017804f003a000402d804903fa126c07e807b2bd20102001c277000601141cb8277000601140ad8023058e059442f80330326020c4ca806c8007008c03a40018132515c0008003001e0afc00f81d88007007c0b28001000a000c016937b12c62632016c001003e001406f82b30109000e00080dd02ca0004002801f01be017c7b340018026007c016800f039a0004097826d00d6258c001402d803e008c01e802702ca09dc01f815b0c4e053c0318aa30916258c04780fc803f515c8918205006200b41598065048e005413395b3072e007a016c03100a60dac89182050eb24ba401a85bf014e0134134802d010a04ac3088499116e054c0b840358062014c1b58277021a053c1838b5c80630dac1bc92e91572011c0188267137e1694017806705ce0154021834d006a021c96c80b48063011c1b5816500be3d9c02c8005002600c45ad84d080bf091c12482bf0eb20de40118fd10d421a6412f865301e20e5c34385d7080d011e1b592e900be003c0378269005a3d9c02390cb02fe258c0e6807b000501be053805f86d6008c0b2827701ca017c01d806f058e15342a285d9047e0242016c00f002607340b7806a803f00b400f405585920152032c077003d0006000806481230b243be408f800212da042c3c5003d020e2ab801e80f700044f340758002275a037c2c91c1901b6164845280d7000479940638002267a02cc2c92741014e867801e809f0004a86404d8b52007a020c0011cad00fe0008f04807b000478340398002392a014c0011dc9009e0008ede802b0b7c00f400d80020c9a004c35f09e900060098009039a0004ac6400984860a52000c01300020e6c03780f7075a014a000c01311fe004c000800901a600bc012801d025e003434181650bf6009a006c0010012194caa0802f003a090c014805a8013008c037824300a6020c74780f707ea0c8c80b801507f2383a000c001029e23fa000c10d001248e406980e5000200fc01d80d9024609a42df816880030434004923927fe0d8c069814f0046090c4db91bf001a048c000400d8eb222f4039802e8013053c0298023048601bc747808301ee0c8c1fa901700de03dc1fc800d1c1d00060048007011a00bc049802500e654c4072803b111a448400083f9098e01040e494c4805b0f1402d4029894224ec0778f1e80431fa4070401fa37e00841b7836b009e00a4a2b802d00420dac1b6801f155a2a540ac921f008500b6010836b011a04745d54029803e00a4016401f80420254092803902a20db41b7801f169500e61b58020805b00e46264021807a0084046805928ae00f4010808d00b200b40268063248a2ec2026c0290099018e01e8021011a01649228377005a313c04a812501a22d2a02cc02d155a2b5c02c80390f05016655c837715a24b6454a402da37e0dec1bc80711762024c0df809a8043008402c802d237e313a016c059237e00b202cc02100b204241bc806280b300e42958007004200f43a6808d00b201fc03c84d501b5016601c808d0e9a025c6198bb700ea0ddc5a881351a3a269c0fd849902be311201cc02900720132010c08d237e016401083771761008611291230041016601e91bf00b21b4405e806b03de2d2a035c03d237e016409c80d101290166092808d01260ddc96c8120807b00f461391bf0052308a01ec13101922ae40038c2300b230a4065803d0db6328426a8507167e486c03540599572016201ec03d06f62cfa01ecab91846032401e806b86f22ea202cc059167e0ddc0468ba880b3308c0648131043e1d140dc84f30fb2211442194570f1a44b456392e1026a0e540fa8059015a0d346058fd102fe113c0be405981924d1460e404d8042315201cc02906f20132014c021007201641bb8b5106d630a40ce85e90051018609a83530031016601c8021009f02345db403986f200e41a9837b009e04d400c404f811a01c201cc755226e00e201ec131014a308201cc379007900a60108097011a0de404d4021804200a4046809a8053008403080290bca2bfc1bb809e804300e41bb8021009b02345da4021804200ba01ec08d1559008601c802106ee0402010c03d108a21f405d8020807b087c1a14021807214ac01086670d660d4c1bb8025026d00e610f8039169e04845a085b10cce2a8439493268073087c05b8343015e23644218875022e00e401e8bb506d6309a01ec5e509e6260201cc10106d604c2016c379011a2ec200fc059189d006e10f821d008500660098e8e802316540ff8084801f0374858826d10c215e4858839b0b4a02342cc8267005a00441d88e2d00d607349b486c50096258c42f90a505e6003c049816d003a01cc1ea8001012204cc1d3880b01f64ad401e80ed0fd6441403d400f8af200440168963214a003c13390b1021e21840e6885f0096166401c89410036234c46540118af200b41338599011a218485881cd0d8a012c42f8019003e00e4017801d00e604cc1d380ed215a004441288cd04ae024402791bf022100e6025806d058d007e2bc802d10c2099c0e6885f0032012c35e86c50b3200bc00f807303ae0b1a00fc8b7011e104200cc1cd0b320d7c1e0801b02c6232a009c08d009a))) (q (ReplayFast.packedGroup 4 0x814974804d00020084029802f008a0054004805700460234009874d083600d4065807c800b0234000803b01960142000c08d002600740298027043e0d0c422887d000a00040468023008e00e2002c023001e0014375800725d2019c005802f008a04cc00b4027811a007c016834d1d1e04d402692e906da016200ec02305ce00ba007c08d0046003c029805f043e0d0c422887d0052011c013801d0073040c02d4029811a004c37592e922460134033820509e600a40228015009e0d9c0e44029811a004c0bd8039005211bc025405f811a007c016834d004e017c00e400f804602343a28021003e008c046874505ce038406b80ff001d008e04680628037008c01d806100f1003e031860d001e006c3864001800220a2004c0010011019e000837c80af000402b402b800200aa012c001004900de000803680cb00040ae40638002024a02fc00100d10176000811c80b7000409e405980022e4a02ac0011739013e0008080809b0004038404b800257b2024c0010299011e0008a82808b000403940418002031a01fc001018900f600080c280770004601403580022f22019c001017d00c600080b2805b00045e140238002300200fc001157900460008088801f00045ed400380ba0006009800f00062d6c01182bf00024544446400f8006) (q (ReplayFast.packedGroup 2 0x524a458002800f0024011808d25d201340008043007a1d34003807f06de135406d8030801302340008043007e0174008400180020016012802e8003008c0468005000200243a68cbb0042211402987dd0092011c1bd836f0056013402881350cc201540064009811a006c00f400580460234002874d2246) (ReplayFast.packedGroup 1 0x46fc0028023011a0004021803d000e00cc01b8053070618341a980610032013409d837b22960db4020803f0e5e00c445586d100ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35316 : (runProg 6 (evenMask 217) (s35316,get4 s35316 0) p35316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h40 h84 h88 h90 h92 h94 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R Z7663 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),Z4748,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,Z5413,Z1977,Z1977⟩,⟨(R Z2802 u102 102),(R Z6972 u92 92),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u84 Z175 84),Z3862,Z7838,(R u84 Z175 84)⟩,⟨Z1048,Z4894,Z1048,Z1048⟩,⟨Z2187,(R Z5665 u100 100),Z2187,Z2187⟩,⟨(R Z3013 u90 90),Z7097,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z376 u40 40),Z4120,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1274,Z5034,Z1274,Z1274⟩,⟨Z2378,(R (R Z6267 u40 40) u104 104),Z2378,Z2378⟩,⟨(R u94 Z3210 94),(R Z7232 u92 92),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z589 u44 44),Z4440,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5170,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2574 113),(R Z6819 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3394,(R Z7499 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3701,(R (R Z7734 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z785 79),Z4786,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2104,Z5449,Z2104,Z2104⟩,⟨(R u127 Z2852 127),Z7005,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1080,Z4915,Z1080,Z1080⟩,⟨(R u108 Z2278 108),Z5707,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3062 127),Z7134,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4176,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1304 26),Z5055,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6719 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z7272 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4512,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u38 Z1730 38),Z5190,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2635 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R Z7535 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,Z7764,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4810,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2135,Z5495,Z2135,Z2135⟩,⟨(R (R Z2909 u88 88) u104 104),Z7033,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z276,Z4020,Z276,Z276⟩,⟨(R u94 Z1120 94),Z4950,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2318,Z5834,Z2318,Z2318⟩,⟨(R u108 Z3109 108),Z7167,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z486,Z4296,Z486,Z486⟩,⟨Z1387,(R Z5092 u100 100),Z1387,Z1387⟩,⟨(R u49 Z2524 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z7358,Z3264,Z3264⟩⟩,⟨⟨Z693,Z4648,Z693,Z693⟩,⟨Z1809,Z5347,Z1809,Z1809⟩,⟨(R u84 Z2691 84),Z6900,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3519,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R (R Z7802 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z960,Z4848,Z960,Z960⟩,⟨(R u108 Z2166 108),(R Z5613 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2965,Z7065,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),Z4064,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4988,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2354,Z5963,Z2354,Z2354⟩,⟨(R u127 Z3163 127),(R Z7205 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4332 u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1479 94),Z5125,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2541,Z6784,Z2541,Z2541⟩,⟨Z3317,(R Z7433 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u94 Z713 94),Z4712,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1918 u102 102),(R Z5381 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,Z6944,Z2753,Z2753⟩,⟨Z3572,Z7629,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z4753,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2015,Z5417,Z2015,Z2015⟩,⟨Z2806,(R Z6978 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u84 Z184 84),Z3868,Z7850,(R u84 Z184 84)⟩,⟨Z1057,Z4899,Z1057,Z1057⟩,⟨(R Z2214 u44 44),(R Z5670 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3017 u90 90),Z7105,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z380,Z4128,Z380,Z380⟩,⟨(R Z1283 u90 90),Z5039,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2386,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2386,Z2386⟩,⟨Z3215,(R Z7237 u92 92),Z3215,Z3215⟩⟩,⟨⟨(R u108 Z595 108),Z4456,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1659,Z5176,Z1659,Z1659⟩,⟨Z2593,(R Z6826 u92 92),Z2593,Z2593⟩,⟨Z3432,(R (R Z7508 u88 88) u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,Z7744,(R u65 Z34 65)⟩,⟨(R u79 Z789 79),Z4792,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2109,Z5453,Z2109,Z2109⟩,⟨Z2874,(R (R Z7009 u40 40) u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z239 65),Z3966,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1088,Z4919,Z1088,Z1088⟩,⟨(R u108 Z2287 108),(R Z5772 u100 100),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3080,Z7144,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z449 65),Z4254,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u26 Z1311 26) u30 30),Z5076,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6727,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z7277 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4568 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5315,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2653,Z6873,Z2653,Z2653⟩,⟨Z3467,(R Z7544 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,Z7768,(R u65 Z67 65)⟩,⟨(R u84 Z903 84),(R Z4828 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2143,Z5501,Z2143,Z2143⟩,⟨(R u49 Z2920 49),Z7038,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z294,Z4034,Z294,Z294⟩,⟨Z1129,(R Z4956 u100 100),Z1129,Z1129⟩,⟨Z2330,Z5851,Z2330,Z2330⟩,⟨Z3124,Z7171,Z3124,Z3124⟩⟩,⟨⟨Z498,Z4300,Z498,Z498⟩,⟨(R (R Z1392 u92 92) u95 95),Z5097,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2528 113),Z6746,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z7394,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4664,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1815 u100 100),Z5351,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6905 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3531,(R Z7577 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,Z7814,(R u65 Z129 65)⟩,⟨(R u84 Z1006 84),(R Z4866 u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2171,Z5628,Z2171,Z2171⟩,⟨(R u26 Z2980 26),(R (R Z7075 u40 40) u104 104),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4092,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1198,Z4994,Z1198,Z1198⟩,⟨(R u38 Z2359 38),(R (R Z6003 u40 40) u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3175,(R Z7213 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z544 79),Z4348,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1499 u95 95),Z5135,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2545 49),Z6792,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,(R (R Z7454 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u94 Z717 94),Z4728,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u38 Z1929 38),Z5399,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2769 38),(R Z6951 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3579,(R Z7644 u92 92),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R Z7677 u92 92),(R u65 Z21 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4760,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z2024 u104 104),Z5437,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2834 127),Z6992,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3876,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1070,Z4903,Z1070,Z1070⟩,⟨(R u108 Z2224 108),Z5692,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3037 63),(R Z7112 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4144,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1290 26),Z5047,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2395 u102 102),(R (R Z6631 u40 40) u104 104),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3220,Z7255,Z3220,Z3220⟩⟩,⟨⟨(R u108 Z606 108),(R Z4476 u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5181,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,(R Z7523 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R (R Z7750 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4796,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2115,(R Z5471 u100 100),Z2115,Z2115⟩,⟨(R Z2882 u40 40),(R (R Z7016 u40 40) u104 104),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u38 Z256 38),Z3980,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1098 u30 30),Z4940,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z5784 u100 100),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R Z3094 u44 44),Z7151,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z459,(R Z4274 u100 100),Z459,Z459⟩,⟨Z1343,Z5082,Z1343,Z1343⟩,⟨(R Z2477 u44 44),Z6731,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),Z7289,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4584 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,Z5323,Z1765,Z1765⟩,⟨Z2664,Z6884,Z2664,Z2664⟩,⟨Z3493,(R (R (R Z7549 u40 40) u88 88) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R (R Z7780 u40 40) u104 104),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z4835,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2153,Z5506,Z2153,Z2153⟩,⟨(R u113 Z2946 113),Z7044,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4046,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1153,Z4962,Z1153,Z1153⟩,⟨Z2345,Z5864,Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R Z7190 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z507,Z4304,Z507,Z507⟩,⟨Z1404,Z5101,Z1404,Z1404⟩,⟨(R u113 Z2532 113),(R Z6752 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7409 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4680,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1828,Z5360,Z1828,Z1828⟩,⟨(R u113 Z2731 113),Z6915,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3545,Z7596,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z146,Z3832,(R (R Z7821 u40 40) u104 104),Z146⟩,⟨(R (R u84 Z1019 84) u88 88),Z4882,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u108 Z2175 108),Z5640,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2992,(R Z7082 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),Z4100,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1208 u20 20) u32 32),Z4999,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u38 Z2363 38),(R (R Z6075 u40 40) u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3198,Z7218,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),Z4358,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1534 94),(R Z5150 u100 100),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2550 49),(R Z6802 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3341,Z7464,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z728 15),Z4736,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1933 38),Z5404,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2783,(R Z6957 u88 88),Z2783,Z2783⟩,⟨Z3595,(R Z7649 u92 92),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R Z7685 u92 92),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4765,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,Z5441,Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6998,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1075,Z4909,Z1075,Z1075⟩,⟨(R u108 Z2271 108),Z5703,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3051 127),Z7128,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4168,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1297 26),Z5051,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2400 u102 102),(R (R Z6651 u40 40) u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3224,Z7263,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z619 15),Z4496,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5186,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,(R Z7528 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z7755,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4801,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2130,Z5490,Z2130,Z2130⟩,⟨Z2886,(R (R Z7021 u40 40) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u38 Z263 38),Z3992,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u94 Z1110 94),Z4946,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2300,(R Z5788 u100 100),Z2300,Z2300⟩,⟨Z3099,(R (R Z7156 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u26 Z473 26),Z4286,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1366,Z5086,Z1366,Z1366⟩,⟨(R u108 Z2493 108),(R Z6736 u92 92),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3254 127),(R (R (R Z7313 u40 40) u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,Z4632,Z671,Z671⟩,⟨Z1787,(R Z5342 u100 100),Z1787,Z1787⟩,⟨(R u84 Z2680 84),Z6891,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3500,(R Z7562 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R (R Z7797 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u84 Z949 84),Z4842,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2159 u44 44),Z5591,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2955 113),Z7050,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4060,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1168,Z4979,Z1168,Z1168⟩,⟨(R u38 Z2350 38),Z5870,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3152 127),Z7199,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z511 u90 90),Z4318,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R Z1469 u30 30),Z5121,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2536 113),Z6762,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7425 u92 92),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4696,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1871,(R Z5377 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2739 113),Z6933,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3563,Z7611,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3858,(R (R Z7829 u40 40) u104 104),(R Z164 u20 20)⟩,⟨Z1023,Z4888,Z1023,Z1023⟩,⟨Z2179,Z5649,Z2179,Z2179⟩,⟨Z3003,(R Z7089 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z359,Z4112,Z359,Z359⟩,⟨(R u26 Z1241 26),(R Z5018 u100 100),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2367,Z6155,Z2367,Z2367⟩,⟨(R Z3202 u30 30),Z7225,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z579,Z4366,Z579,Z579⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5155 u100 100),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u113 Z2570 113),Z6809,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,Z7488,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z734 15),Z4743,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1943 38),Z5409,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2794,(R (R Z6964 u40 40) u104 104),Z2794,Z2794⟩,⟨Z3632,(R Z7657 u92 92),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R Z7665 u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),Z4749,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1990,Z5414,Z1990,Z1990⟩,⟨(R Z2803 u102 102),(R Z6973 u92 92),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z178,Z3863,Z7839,Z178⟩,⟨Z1051,Z4895,Z1051,Z1051⟩,⟨Z2189,(R Z5666 u100 100),Z2189,Z2189⟩,⟨(R Z3014 u90 90),Z7098,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z377 u40 40),Z4125,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1277,Z5035,Z1277,Z1277⟩,⟨Z2380,(R (R Z6323 u40 40) u104 104),Z2380,Z2380⟩,⟨Z3211,(R Z7234 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z590 u44 44),Z4444,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5171,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6820 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R Z7500 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,Z7739,(R u65 Z30 65)⟩,⟨(R u79 Z786 79),Z4787,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2105,Z5450,Z2105,Z2105⟩,⟨Z2855,Z7006,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1082,Z4916,Z1082,Z1082⟩,⟨(R u108 Z2280 108),(R Z5767 u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3063 127),Z7136,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4180,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1308 26),Z5056,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6721,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7274 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4560 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1736,Z5191,Z1736,Z1736⟩,⟨(R u113 Z2636 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R Z7536 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,Z7765,(R u65 Z64 65)⟩,⟨Z864,Z4811,Z864,Z864⟩,⟨Z2136,Z5497,Z2136,Z2136⟩,⟨(R (R Z2910 u88 88) u104 104),Z7034,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z284,Z4024,Z284,Z284⟩,⟨Z1121,Z4951,Z1121,Z1121⟩,⟨Z2319,Z5839,Z2319,Z2319⟩,⟨(R u108 Z3111 108),Z7168,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z489,Z4297,Z489,Z489⟩,⟨(R (R Z1388 u92 92) u95 95),Z5094,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2525 113),Z6742,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R (R Z7370 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4652,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1812 u100 100),Z5348,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2694 u100 100),Z6902,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3521,(R Z7574 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,Z7804,(R u65 Z126 65)⟩,⟨Z969,(R Z4861 u100 100),Z969,Z969⟩,⟨Z2167,(R Z5614 u100 100),Z2167,Z2167⟩,⟨(R u26 Z2969 26),(R Z7068 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4072,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1185,Z4989,Z1185,Z1185⟩,⟨(R u38 Z2356 38),Z5967,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3164 127),(R (R (R Z7208 u40 40) u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4340,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1480 94),Z5126,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2542 49),(R (R Z6786 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z7444,Z3318,Z3318⟩⟩,⟨⟨(R u94 Z714 94),Z4716,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1919 u102 102),Z5393,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2756 38),Z6945,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3574,Z7630,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R (R (R Z7670 u40 40) u92 92) u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z4755,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2016,Z5431,Z2016,Z2016⟩,⟨(R u63 Z2814 63),(R Z6979 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z189 u100 100),Z3873,Z7851,(R Z189 u100 100)⟩,⟨Z1058,Z4900,Z1058,Z1058⟩,⟨(R u108 Z2217 108),(R Z5671 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,Z7106,Z3018,Z3018⟩⟩,⟨⟨Z390,Z4130,Z390,Z390⟩,⟨(R Z1285 u90 90),Z5040,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2387,(R (R Z6543 u40 40) u104 104),Z2387,Z2387⟩,⟨(R u94 Z3216 94),(R (R Z7250 u40 40) u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u108 Z600 108),Z4460,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5177,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R Z6827 u92 92),Z2594,Z2594⟩,⟨Z3433,(R (R Z7510 u88 88) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z7746,Z35⟩,⟨(R u96 (R u79 Z790 79) 96),Z4793,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2110,(R Z5466 u100 100),Z2110,Z2110⟩,⟨Z2877,Z7012,Z2877,Z2877⟩⟩,⟨⟨Z244,Z3974,Z244,Z244⟩,⟨Z1089,Z4920,Z1089,Z1089⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5773 u100 100),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3086,(R (R Z7145 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),Z4256,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u26 Z1313 26) u30 30),(R Z5078 u100 100),(R (R u26 Z1313 26) u30 30),(R (R u26 Z1313 26) u30 30)⟩,⟨Z2454,Z6728,Z2454,Z2454⟩,⟨(R u63 Z3242 63),Z7279,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4572 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5317 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2655,Z6880,Z2655,Z2655⟩,⟨Z3488,(R Z7545 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R (R Z7769 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u84 Z906 84),Z4831,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2144,Z5503,Z2144,Z2144⟩,⟨(R u49 Z2932 49),(R Z7039 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4036,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1130,Z4958,Z1130,Z1130⟩,⟨Z2342,Z5858,Z2342,Z2342⟩,⟨(R u63 Z3125 63),Z7172,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z500,Z4301,Z500,Z500⟩,⟨(R Z1393 u95 95),Z5098,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2529 113),Z6747,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),(R (R Z7399 u88 88) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z702,Z4668,Z702,Z702⟩,⟨Z1817,(R Z5353 u100 100),Z1817,Z1817⟩,⟨(R u49 Z2717 49),Z6907,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3536,Z7588,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,Z7817,(R u65 Z130 65)⟩,⟨(R u84 Z1012 84),(R Z4867 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2172,Z5634,Z2172,Z2172⟩,⟨(R u26 Z2981 26),Z7079,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4094,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4995,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2360,Z6019,Z2360,Z2360⟩,⟨Z3177,(R Z7214 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z545 79),Z4352,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5136,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u49 Z2547 49),(R Z6796 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z7458,Z3324,Z3324⟩⟩,⟨⟨Z719,Z4732,Z719,Z719⟩,⟨(R u38 Z1930 38),Z5400,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2773 38),(R (R (R Z6952 u40 40) u88 88) u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3589,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z7682 u92 92),(R u65 Z22 65)⟩,⟨Z758,Z4761,Z758,Z758⟩,⟨(R Z2025 u104 104),Z5438,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2837 127),Z6993,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3877,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1071,Z4905,Z1071,Z1071⟩,⟨(R u108 Z2225 108),Z5694,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3045 127),(R Z7115 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4152 u100 100),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1291 26),Z5048,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2396 u102 102),(R (R Z6639 u40 40) u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u94 Z3221 94),Z7256,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u108 Z609 108),Z4484,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5183,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z6842,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3439,(R (R (R Z7524 u40 40) u88 88) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R (R Z7751 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4797,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2116,(R Z5472 u100 100),Z2116,Z2116⟩,⟨(R Z2883 u40 40),(R (R Z7018 u40 40) u104 104),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z258,Z3986,Z258,Z258⟩,⟨(R u94 Z1107 94),(R Z4942 u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5785 u100 100),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R Z3095 u44 44),(R (R Z7152 u40 40) u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4276 u100 100),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1362,Z5083,Z1362,Z1362⟩,⟨(R Z2478 u40 40),Z6732,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),Z7290,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4588 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1770,Z5324,Z1770,Z1770⟩,⟨(R Z2669 u20 20),Z6886,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3495,(R (R (R Z7550 u40 40) u88 88) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3771,(R (R Z7781 u40 40) u104 104),Z88⟩,⟨(R Z940 u20 20),Z4836,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2154,Z5507,Z2154,Z2154⟩,⟨(R u113 Z2947 113),(R (R Z7046 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4048,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1154,Z4963,Z1154,Z1154⟩,⟨Z2347,Z5865,Z2347,Z2347⟩,⟨(R u63 Z3137 63),Z7192,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z508 u90 90),Z4306,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u26 Z1410 26),(R Z5117 u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2533 113),Z6756,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),(R Z7410 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z706,Z4684,Z706,Z706⟩,⟨Z1834,Z5361,Z1834,Z1834⟩,⟨(R u113 Z2732 113),Z6916,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3546,(R (R Z7598 u40 40) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z156,Z3842,(R (R Z7822 u40 40) u104 104),Z156⟩,⟨(R (R u84 Z1020 84) u92 92),Z4885,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u108 Z2176 108),Z5643,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2994,(R (R Z7083 u88 88) u92 92),Z2994,Z2994⟩⟩,⟨⟨Z349,Z4104,Z349,Z349⟩,⟨Z1235,Z5000,Z1235,Z1235⟩,⟨Z2364,Z6107,Z2364,Z2364⟩,⟨(R Z3199 u30 30),(R (R Z7220 u40 40) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),Z4360,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1535 94),(R Z5151 u100 100),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2551 49),(R Z6803 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3351,(R (R Z7471 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z730 15),Z4738,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1934 38),Z5405,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2788,(R Z6958 u88 88),Z2788,Z2788⟩,⟨Z3596,(R Z7650 u92 92),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R Z7686 u92 92),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4766,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2083,Z5442,Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z6999,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,(R Z4911 u100 100),Z1076,Z1076⟩,⟨(R u108 Z2272 108),Z5704,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3056 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4172,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1298 26),Z5052,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6713,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),Z7264,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4500,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1712,Z5187,Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6854,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3454,(R Z7529 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,Z7756,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4803 u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2131,Z5491,Z2131,Z2131⟩,⟨Z2896,Z7023,Z2896,Z2896⟩⟩,⟨⟨(R u38 Z267 38),Z4000,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u94 Z1111 94),Z4947,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2312,Z5824,Z2312,Z2312⟩,⟨(R u108 Z3100 108),(R (R Z7157 u40 40) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u26 Z475 26),Z4288,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1367,Z5087,Z1367,Z1367⟩,⟨(R Z2504 u104 104),Z6738,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3257 127),(R Z7320 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z676,Z4636,Z676,Z676⟩,⟨Z1788,Z5344,Z1788,Z1788⟩,⟨(R u84 Z2682 84),(R (R Z6894 u40 40) u104 104),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3501,(R Z7563 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R (R Z7799 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R u84 Z950 84),Z4845,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z2163 108),Z5595,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2956 113),Z7051,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4061,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4981 u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2351,Z5871,Z2351,Z2351⟩,⟨(R u127 Z3153 127),Z7200,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,Z4320,Z512,Z512⟩,⟨(R Z1470 u30 30),Z5122,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2537 113),Z6763,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z710,Z4700,Z710,Z710⟩,⟨(R u38 Z1873 38),(R Z5378 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2743 113),(R Z6934 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3564,(R (R Z7615 u40 40) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3859,(R (R Z7830 u40 40) u104 104),(R Z165 u20 20)⟩,⟨Z1025,Z4890,Z1025,Z1025⟩,⟨Z2180,Z5650,Z2180,Z2180⟩,⟨Z3005,(R Z7093 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z365,Z4116,Z365,Z365⟩,⟨(R u26 Z1242 26),(R Z5020 u100 100),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u38 Z2368 38),Z6203,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3203 u30 30),(R Z7228 u92 92),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z586,Z4368,Z586,Z586⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5156 u100 100),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2571 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3378,(R (R Z7489 u88 88) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z735 15),Z4744,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1944 38),Z5410,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2797,Z6967,Z2797,Z2797⟩,⟨Z3633,(R Z7658 u92 92),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R Z7666 u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z744 79),Z4750,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2001 u40 40),Z5415,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2804 u102 102),(R Z6974 u92 92),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u84 Z179 84),Z3864,Z7841,(R u84 Z179 84)⟩,⟨Z1052,Z4897,Z1052,Z1052⟩,⟨Z2204,(R Z5668 u100 100),Z2204,Z2204⟩,⟨(R Z3015 u90 90),(R (R Z7100 u40 40) u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z378 u40 40),Z4126,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1280,Z5036,Z1280,Z1280⟩,⟨Z2381,(R (R (R Z6375 u40 40) u88 88) u104 104),Z2381,Z2381⟩,⟨(R u94 Z3212 94),(R Z7235 u92 92),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z591 u44 44),Z4448,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z5174,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R u113 Z2576 113),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3397,(R (R Z7502 u88 88) u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,(R (R Z7741 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4789 u100 100),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2107,Z5451,Z2107,Z2107⟩,⟨Z2859,Z7007,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1083,Z4917,Z1083,Z1083⟩,⟨(R u108 Z2281 108),(R Z5770 u100 100),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3068,(R (R Z7138 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),Z4184,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u26 Z1309 26) u30 30),Z5073,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6722,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z7275 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z643,(R Z4561 u100 100),Z643,Z643⟩,⟨Z1758,Z5192,Z1758,Z1758⟩,⟨Z2647,(R (R Z6867 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3463,(R (R (R Z7539 u40 40) u88 88) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,Z7766,(R u65 Z65 65)⟩,⟨(R Z887 u20 20),Z4812,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2141,Z5498,Z2141,Z2141⟩,⟨(R (R Z2911 u88 88) u104 104),Z7035,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z285,Z4028,Z285,Z285⟩,⟨(R u94 Z1122 94),Z4953,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2326,Z5847,Z2326,Z2326⟩,⟨(R u108 Z3114 108),Z7169,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z492,Z4298,Z492,Z492⟩,⟨(R (R Z1389 u92 92) u95 95),Z5095,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2526 113),Z6744,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R (R Z7380 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4656,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1813 u100 100),Z5349,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R Z6903 u88 88),Z2700,Z2700⟩,⟨Z3525,(R Z7575 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,Z7807,(R u65 Z127 65)⟩,⟨(R u84 Z999 84),(R Z4864 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2168,(R Z5615 u100 100),Z2168,Z2168⟩,⟨Z2977,Z7069,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z334 79),Z4076,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1186,Z4990,Z1186,Z1186⟩,⟨(R u38 Z2357 38),Z5979,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3165 127),(R Z7211 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4342,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1481 94),(R Z5128 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2543 49),Z6790,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R (R Z7446 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z715,Z4720,Z715,Z715⟩,⟨(R Z1920 u102 102),Z5394,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2767 38),(R (R Z6947 u88 88) u92 92),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3575,Z7631,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3658,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z4756,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2019,(R Z5433 u100 100),Z2019,Z2019⟩,⟨(R u63 Z2815 63),(R Z6980 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z3874,Z7852,Z194⟩,⟨Z1063,Z4901,Z1063,Z1063⟩,⟨(R u108 Z2218 108),Z5683,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3024 63),(R Z7108 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4132,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1286 u90 90),Z5041,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2390,(R (R Z6575 u40 40) u104 104),Z2390,Z2390⟩,⟨Z3217,Z7251,Z3217,Z3217⟩⟩,⟨⟨Z602,Z4464,Z602,Z602⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5178,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6828 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R (R Z7511 u88 88) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,Z7747,(R u1 Z36 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4794,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2112,(R Z5469 u100 100),Z2112,Z2112⟩,⟨(R Z2880 u40 40),Z7014,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z247,Z3976,Z247,Z247⟩,⟨Z1092,Z4937,Z1092,Z1092⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z5779 u100 100),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R Z3092 u44 44),Z7148,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4264,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u26 Z1314 26) u30 30),Z5080,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6729,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),Z7282,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4576 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1762 u100 100),Z5320,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2659,Z6881,Z2659,Z2659⟩,⟨Z3489,(R (R (R Z7546 u40 40) u88 88) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R (R Z7778 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),Z4832,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2145,Z5504,Z2145,Z2145⟩,⟨(R u113 Z2940 113),(R Z7041 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4040,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1133,Z4959,Z1133,Z1133⟩,⟨Z2343,Z5859,Z2343,Z2343⟩,⟨(R u63 Z3126 63),(R Z7188 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z503,Z4302,Z503,Z503⟩,⟨(R u26 Z1397 26),Z5099,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2530 113),Z6749,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R Z7401 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4672,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1821,Z5356,Z1821,Z1821⟩,⟨(R u49 Z2719 49),(R (R Z6910 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,(R (R Z7590 u40 40) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z139,Z3830,(R (R Z7819 u40 40) u104 104),Z139⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z4879,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R u108 Z2173 108),Z5635,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u26 Z2984 26),Z7080,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4096,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1204 u20 20) u32 32),Z4997,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2361,Z6031,Z2361,Z2361⟩,⟨Z3185,(R Z7215 u92 92),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z550 79),Z4354,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5137,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2548 49),(R Z6797 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,Z7460,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),Z4733,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1931 38),Z5401,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2775,(R Z6955 u88 88),Z2775,Z2775⟩,⟨Z3591,(R Z7646 u92 92),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R Z7683 u92 92),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z4763,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2027 u104 104),Z5439,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6994 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3878,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1072,Z4906,Z1072,Z1072⟩,⟨Z2241,Z5695,Z2241,Z2241⟩,⟨(R u127 Z3049 127),(R Z7116 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,⟨(R u26 Z1292 26),Z5049,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2398 u102 102),(R (R Z6643 u40 40) u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u94 Z3222 94),Z7257,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z612 u92 92),Z4488,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5184,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6846,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3445,(R Z7525 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R (R Z7752 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4798,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2121,Z5484,Z2121,Z2121⟩,⟨(R Z2884 u40 40),(R (R Z7019 u40 40) u104 104),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z261,Z3988,Z261,Z261⟩,⟨Z1108,Z4944,Z1108,Z1108⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5786 u100 100),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R Z3096 u44 44),(R (R Z7154 u40 40) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u26 Z471 26),Z4282,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1363,Z5084,Z1363,Z1363⟩,⟨(R (R Z2479 u40 40) u44 44),Z6733,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),Z7291,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4624,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1785,Z5325,Z1785,Z1785⟩,⟨(R Z2670 u20 20),(R Z6887 u88 88),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3496,(R (R (R Z7551 u40 40) u88 88) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,Z7793,(R u1 Z91 1)⟩,⟨(R Z941 u20 20),Z4837,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2155,Z5508,Z2155,Z2155⟩,⟨(R u113 Z2952 113),Z7047,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z4052,Z300,Z300⟩,⟨Z1155,Z4964,Z1155,Z1155⟩,⟨Z2348,Z5867,Z2348,Z2348⟩,⟨(R u63 Z3140 63),Z7193,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z509 u90 90),Z4308,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1447,Z5119,Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R (R Z6757 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7411 u92 92),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4688,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5374 u100 100),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2733 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3547,Z7602,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z159,Z3847,(R (R Z7827 u40 40) u104 104),Z159⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z4886,(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R u108 Z2177 108),Z5647,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2997,(R Z7085 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,⟨(R u26 Z1236 26),Z5001,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u38 Z2365 38),Z6139,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3200 u30 30),Z7223,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4362,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1536 94),(R Z5153 u100 100),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2568 113),(R Z6806 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,(R (R Z7472 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),Z4739,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1941 38),Z5406,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2790,(R Z6959 u92 92),Z2790,Z2790⟩,⟨Z3613,(R Z7651 u92 92),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R Z7687 u92 92),(R u65 Z27 65)⟩,⟨(R u15 Z765 15),Z4767,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2084,(R Z5444 u100 100),Z2084,Z2084⟩,⟨(R u127 Z2849 127),Z7000,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1077,Z4913,Z1077,Z1077⟩,⟨(R u108 Z2274 108),Z5705,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3057 127),Z7131,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4173,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1302 26),Z5053,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6714,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z7265 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4504,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1723 38),Z5188,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2633 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,(R Z7530 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7758,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4806,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2133,Z5492,Z2133,Z2133⟩,⟨(R Z2907 u88 88),Z7031,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z268,Z4004,Z268,Z268⟩,⟨Z1112,Z4948,Z1112,Z1112⟩,⟨Z2313,Z5828,Z2313,Z2313⟩,⟨(R u108 Z3105 108),Z7159,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u26 Z476 26),Z4290,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1381,Z5089,Z1381,Z1381⟩,⟨(R u49 Z2511 49),Z6739,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,Z4640,Z689,Z689⟩,⟨Z1789,Z5345,Z1789,Z1789⟩,⟨(R u84 Z2686 84),Z6898,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3505,(R Z7564 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R (R Z7800 u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R u84 Z951 84),Z4846,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 Z2164 108),Z5596,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2958 113),Z7052,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4062,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4984,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2352,Z5872,Z2352,Z2352⟩,⟨(R u127 Z3154 127),Z7201,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4322,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1471 u30 30),Z5123,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2538 113),(R Z6781 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7431 u92 92),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4704,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1897,(R Z5379 u100 100),Z1897,Z1897⟩,⟨(R u113 Z2744 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3566,(R (R Z7617 u40 40) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z172,Z3860,(R (R Z7831 u40 40) u104 104),Z172⟩,⟨Z1037,Z4892,Z1037,Z1037⟩,⟨Z2181,Z5651,Z2181,Z2181⟩,⟨Z3008,(R Z7094 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z374,Z4117,Z374,Z374⟩,⟨Z1261,Z5032,Z1261,Z1261⟩,⟨Z2375,(R (R Z6207 u40 40) u104 104),Z2375,Z2375⟩,⟨Z3208,(R Z7229 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R Z587 u44 44),Z4424,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5166,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2572 113),Z6815,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R Z7491 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z737 15),Z4746,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5411,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2800 u102 102),Z6968,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3637,(R Z7659 u92 92),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),Z4752,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2002 u40 40),Z5416,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2805 u102 102),(R (R (R Z6975 u40 40) u92 92) u104 104),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u84 Z181 84),Z3866,Z7849,(R u84 Z181 84)⟩,⟨Z1053,Z4898,Z1053,Z1053⟩,⟨(R Z2212 u44 44),(R Z5669 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3016 u90 90),Z7104,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z379 u40 40),Z4127,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R Z1282 u90 90),Z5038,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2384,(R (R Z6423 u40 40) u104 104),Z2384,Z2384⟩,⟨Z3214,(R Z7236 u92 92),Z3214,Z3214⟩⟩,⟨⟨Z593,Z4452,Z593,Z593⟩,⟨(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),Z5175,(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96)⟩,⟨(R u113 Z2577 113),(R Z6825 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3399,(R (R (R (R Z7505 u40 40) u88 88) u92 92) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7742,(R u65 Z32 65)⟩,⟨(R u79 Z788 79),Z4791,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2108,Z5452,Z2108,Z2108⟩,⟨Z2872,Z7008,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z238 65),Z3922,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1086,Z4918,Z1086,Z1086⟩,⟨(R u108 Z2284 108),(R Z5771 u100 100),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3071,Z7142,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u26 Z1310 26) u30 30),Z5075,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6724 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),(R (R Z7276 u40 40) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4564 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5314,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2652,(R (R Z6868 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3465,(R Z7542 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,Z7767,(R u65 Z66 65)⟩,⟨(R u84 Z902 84),Z4826,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2142,Z5499,Z2142,Z2142⟩,⟨Z2912,Z7036,Z2912,Z2912⟩⟩,⟨⟨Z287,Z4032,Z287,Z287⟩,⟨(R Z1125 u88 88),Z4954,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2329,Z5850,Z2329,Z2329⟩,⟨(R Z3119 u92 92),Z7170,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z496,Z4299,Z496,Z496⟩,⟨(R (R Z1390 u92 92) u95 95),Z5096,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2527 113),Z6745,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R (R Z7381 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4660,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1814 u100 100),Z5350,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2705 49),Z6904,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3530,(R Z7576 u92 92),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,Z7813,(R u65 Z128 65)⟩,⟨(R u84 Z1000 84),(R Z4865 u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2169,(R Z5616 u100 100),Z2169,Z2169⟩,⟨(R u26 Z2978 26),(R Z7070 u92 92),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4084 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1192,(R Z4992 u100 100),Z1192,Z1192⟩,⟨Z2358,(R Z5983 u92 92),Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R Z7212 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4344,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1482 94),Z5131,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2544 49),Z6791,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,Z7450,Z3321,Z3321⟩⟩,⟨⟨(R u94 Z716 94),Z4724,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1922 u102 102),Z5395,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2768,(R Z6949 u88 88),Z2768,Z2768⟩,⟨Z3578,(R Z7643 u92 92),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z4758 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2022,Z5436,Z2022,Z2022⟩,⟨(R u63 Z2826 63),(R Z6981 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1064,Z4902,Z1064,Z1064⟩,⟨(R u108 Z2223 108),Z5690,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3025 63),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4140,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1287,Z5043,Z1287,Z1287⟩,⟨Z2393,(R (R Z6603 u40 40) u104 104),Z2393,Z2393⟩,⟨(R u94 Z3218 94),Z7253,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u108 Z604 108),Z4468,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5179,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6839,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,(R Z7522 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R (R Z7748 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z793 79),Z4795,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2113,(R Z5470 u100 100),Z2113,Z2113⟩,⟨Z2881,Z7015,Z2881,Z2881⟩⟩,⟨⟨(R u38 Z251 38),Z3978,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1095,Z4939,Z1095,Z1095⟩,⟨(R u108 Z2291 108),(R Z5783 u100 100),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3093,Z7149,Z3093,Z3093⟩⟩,⟨⟨Z455,Z4268,Z455,Z455⟩,⟨Z1341,Z5081,Z1341,Z1341⟩,⟨(R (R Z2476 u40 40) u44 44),Z6730,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),Z7287,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4580 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1763 u102 102),Z5321,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2661,Z6883,Z2661,Z2661⟩,⟨Z3491,(R (R (R Z7548 u40 40) u88 88) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R (R Z7779 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z917,Z4834,Z917,Z917⟩,⟨Z2146,Z5505,Z2146,Z2146⟩,⟨(R u113 Z2943 113),Z7043,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4044,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1136,Z4961,Z1136,Z1136⟩,⟨Z2344,Z5863,Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z7189,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4303,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u26 Z1398 26),Z5100,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2531 113),Z6751,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7404 u40 40) u88 88) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z704,Z4676,Z704,Z704⟩,⟨Z1822,Z5359,Z1822,Z1822⟩,⟨(R u113 Z2727 113),Z6914,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,Z7594,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R (R Z7820 u40 40) u104 104),Z141⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z4881,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨(R u108 Z2174 108),Z5639,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2986,Z7081,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z344 79),Z4098,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1205 u20 20),Z4998,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u38 Z2362 38),Z6035,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3194,Z7217,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),Z4356,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5149 u100 100),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2549 49),(R (R (R Z6799 u40 40) u88 88) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3335,(R (R Z7461 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z727 15),Z4735,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1932 38),Z5402,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2781,(R Z6956 u88 88),Z2781,Z2781⟩,⟨Z3593,(R Z7648 u92 92),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R Z7684 u92 92),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z4764,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2028 u104 104),Z5440,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2841 127),Z6997,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1074,Z4908,Z1074,Z1074⟩,⟨(R u108 Z2269 108),Z5702,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3050 127),(R Z7117 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4164,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1296 26),Z5050,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2399 u102 102),(R (R Z6647 u40 40) u104 104),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u94 Z3223 94),(R (R Z7258 u40 40) u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z618,Z4492,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5185,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6847,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,(R Z7527 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R (R Z7753 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4800,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2125,Z5486,Z2125,Z2125⟩,⟨(R Z2885 u40 40),(R (R Z7020 u40 40) u104 104),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u38 Z262 38),Z3990,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1109,Z4945,Z1109,Z1109⟩,⟨Z2295,(R Z5787 u100 100),Z2295,Z2295⟩,⟨(R Z3097 u44 44),(R (R Z7155 u40 40) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z472,Z4284,Z472,Z472⟩,⟨Z1364,Z5085,Z1364,Z1364⟩,⟨(R u108 Z2492 108),Z6735,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3253 127),Z7292,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4628,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,Z5326,Z1786,Z1786⟩,⟨(R Z2671 u20 20),(R Z6889 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3498,(R Z7556 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,Z7794,(R u1 Z92 1)⟩,⟨(R u84 Z948 84),(R Z4839 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2156,(R Z5588 u100 100),Z2156,Z2156⟩,⟨(R u113 Z2953 113),Z7049,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4058,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1167,Z4965,Z1167,Z1167⟩,⟨Z2349,Z5869,Z2349,Z2349⟩,⟨(R u127 Z3151 127),(R (R Z7195 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4312,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1468 u30 30),Z5120,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2535 113),Z6760,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),(R Z7424 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z708,Z4692,Z708,Z708⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5375 u100 100),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2738 113),(R Z6932 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,Z7604,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,(R (R Z7828 u40 40) u104 104),(R Z162 u20 20)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),Z4887,(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨(R u108 Z2178 108),Z5648,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3002,(R (R (R Z7088 u40 40) u88 88) u104 104),Z3002,Z3002⟩⟩,⟨⟨Z356,Z4108,Z356,Z356⟩,⟨(R u26 Z1238 26),(R Z5017 u100 100),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u38 Z2366 38),(R (R Z6143 u40 40) u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3201 u30 30),Z7224,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z565,Z4364,Z565,Z565⟩,⟨(R u96 (R u94 Z1540 94) 96),(R Z5154 u100 100),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u113 Z2569 113),Z6808,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,Z7485,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),(R Z4741 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1942 38),Z5408,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2792,Z6961,Z2792,Z2792⟩,⟨Z3620,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3699,Z7733,(R u65 Z28 65)⟩,⟨(R u15 Z767 15),Z4784,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2087,Z5447,Z2087,Z2087⟩,⟨(R u127 Z2850 127),(R (R Z7002 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1079,Z4914,Z1079,Z1079⟩,⟨(R u108 Z2275 108),Z5706,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3061 127),Z7133,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4175,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1303 26),Z5054,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6718,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),Z7270,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4508,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1729 38),Z5189,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2634 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R (R (R Z7532 u40 40) u88 88) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,Z7763,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4809,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2134,Z5493,Z2134,Z2134⟩,⟨(R (R Z2908 u88 88) u104 104),Z7032,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z275,(R Z4012 u100 100),Z275,Z275⟩,⟨(R u94 Z1119 94),Z4949,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2315,Z5833,Z2315,Z2315⟩,⟨Z3108,Z7162,Z3108,Z3108⟩⟩,⟨⟨(R u26 Z478 26),Z4292,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1382,Z5090,Z1382,Z1382⟩,⟨(R u49 Z2515 49),Z6740,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7355 u40 40) u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4644,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1791,Z5346,Z1791,Z1791⟩,⟨(R u84 Z2688 84),Z6899,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3517,(R Z7566 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R (R Z7801 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R u84 Z952 84),Z4847,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z2165 108),(R Z5610 u100 100),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2961,Z7055,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),Z4063,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4987,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u38 Z2353 38),Z5959,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3162 127),(R (R Z7203 u88 88) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4324,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1478 94),Z5124,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2540 113),Z6783,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7432 u92 92),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z712,Z4708,Z712,Z712⟩,⟨Z1913,(R Z5380 u100 100),Z1913,Z1913⟩,⟨(R u113 Z2745 113),Z6943,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3569,Z7628,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3861,(R (R Z7832 u40 40) u104 104),(R u84 Z173 84)⟩,⟨Z1046,Z4893,Z1046,Z1046⟩,⟨Z2182,Z5652,Z2182,Z2182⟩,⟨Z3012,(R Z7095 u92 92),Z3012,Z3012⟩⟩,⟨⟨(R Z375 u40 40),Z4119,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1273,Z5033,Z1273,Z1273⟩,⟨Z2377,Z6219,Z2377,Z2377⟩,⟨Z3209,(R (R (R Z7231 u40 40) u92 92) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z588 u44 44),(R Z4432 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5168,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),Z6817,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,(R (R (R Z7494 u40 40) u88 88) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z741 15),Z4747,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5412,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2801,Z6969,Z2801,Z2801⟩,⟨Z3639,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35316 ok35316)
