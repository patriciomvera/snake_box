import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s37655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 134148204101668) (lf 57349)) (node (lf 10773348927598900822020) (lf 864793393975787578) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 972888033719779464) (lf 9150566940944269787182) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584161893) (lf 891817741928415288) (lf 7584161893) (lf 7584161893))) (node (node (lf 5033271307) (lf 3424599) (lf 101167015591986) (lf 5033271307)) (node (lf 1974417) (lf 1008919579315667022) (lf 1974417) (lf 1974417)) (node (lf 63228026200147) (lf 7527172402059630149686) (lf 63228026200147) (lf 63228026200147)) (node (lf 1657395039200723052) (lf 76974940848136) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1728659) (lf 3539327) (lf 1044936275868319800) (lf 1728659)) (node (lf 66524279136309) (lf 7379562399781945344016) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384969) (lf 9150566950839874437184) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554793) (lf 118756383326216) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569869) (lf 1080971123422527516) (lf 118760544075846) (lf 51131384569869)) (node (lf 1614019) (lf 7527136358968959959068) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450662432) (lf 105012487553032) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1958111) (lf 801731996492808228) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335431) (lf 3391803) (lf 9002812839971183280166) (lf 1335431)) (node (lf 3825524745) (lf 1116994973108994106) (lf 3825524745) (lf 3825524745)) (node (lf 113813212455051) (lf 8855274923874838855732) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117020816129425608) (lf 1004411581708681284) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9887797112474035109892) (lf 3375457) (lf 118759201898546) (lf 9887797112474035109892)) (node (lf 133602945179827) (lf 1008923977362178134) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610195) (lf 864793388674187322) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315731) (lf 1098953083654012936) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838659603) (lf 837759150552727568) (lf 972888576092618812) (lf 5838659603)) (node (lf 16711688377) (lf 918813494458548240) (lf 16711688377) (lf 16711688377)) (node (lf 121510733439131) (lf 1117002666804412488) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812229816) (lf 76969840771084) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 778273) (lf 107214061338670) (lf 118761349382226) (lf 778273)) (node (lf 8412634141899923931268) (lf 8043699236229295472668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 1044940126038065160) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 11945787428) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122437) (lf 3227973) (lf 9002893904764476096550) (lf 1122437)) (node (lf 10994736881380117200906) (lf 1008911876090232867) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710733) (lf 9150485879449511854132) (lf 59928551710733) (lf 59928551710733)) (node (lf 1126030764498567338) (lf 1044943978019749958) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301739535) (lf 3309933) (lf 1098979471933276216) (lf 5301739535)) (node (lf 64324987412517) (lf 7084252365015470014480) (lf 64324987412517) (lf 64324987412517)) (node (lf 103366625961301253300994070) (lf 1080966172667183162) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712114357) (lf 7231925392399170682888) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416376969) (lf 1008913528579162128) (lf 1098999263142838332) (lf 12416376969)) (node (lf 1126004372998078634) (lf 6641611578635998052380) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 51133398294557) (lf 1008918473160163404) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250203) (lf 828739304498331660) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564823) (lf 900827139937992756) (lf 9003002015344788996178) (lf 1564823)) (node (lf 127007083520135) (lf 9150593952646429409308) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852597349) (lf 108864469516324) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 491556) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 101166478721066) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 1080973874818842696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879339946054) (lf 8265105214304626065460) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449927727) (lf 15571083368) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035172900632860393480) (lf 3408249) (lf 115461069619256) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 7527082309176361648144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882133) (lf 8855355995265201438784) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880247) (lf 1098953083654209544) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 900827138327379996) (lf 127556503011396) (lf 6107144219)) (node (lf 1564847) (lf 8855247889082935050268) (lf 1564847) (lf 1564847)) (node (lf 14832738461) (lf 1008923970718318676) (lf 14832738461) (lf 14832738461)) (node (lf 1007727) (lf 111060070252556) (lf 1007727) (lf 1007727))) (node (node (lf 1319057) (lf 878307492667850806) (lf 1319057) (lf 1319057)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118569510) (lf 12819152934) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440927) (lf 14093533220) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548869) (lf 3440943) (lf 7231889380094826070054) (lf 548869)) (node (lf 6912663591) (lf 918836589504331834) (lf 6912663591) (lf 6912663591)) (node (lf 1044953874296242312) (lf 7527091336166825705524) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584161865) (lf 14966784056) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476770955) (lf 3277145) (lf 9002839868166017318962) (lf 11476770955)) (node (lf 32439284441139) (lf 1117005970372755534) (lf 32439284441139) (lf 32439284441139)) (node (lf 102157552558725185994768402) (lf 8855337975369133785142) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952553) (lf 747672307484622856) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161240211) (lf 112161125400643) (lf 909834881834975292) (lf 14161240211)) (node (lf 4362543157) (lf 7896071233846752313360) (lf 4362543157) (lf 4362543157)) (node (lf 16711950553) (lf 7600977402648716738632) (lf 16711950553) (lf 16711950553)) (node (lf 136905775456441) (lf 134149546344456) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280076) (lf 878300895061114926) (lf 8117513257211776352326) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 8043645193033766928412) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 860288693024784392) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105473) (lf 11140382756) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3277117) (lf 7969822193439333613606) (lf 1597579)) (node (lf 7046897701) (lf 918839882200645667) (lf 7046897701) (lf 7046897701)) (node (lf 120410416439435) (lf 7600923348458071916596) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449976939) (lf 13154115652) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940485) (lf 3490145) (lf 9003001997752602951730) (lf 9731940485)) (node (lf 133603213598867) (lf 1008926176385433690) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133264076869) (lf 9150449853951027707962) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306159701) (lf 747672308961034248) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237139) (lf 864770297789153296) (lf 14496235580) (lf 1237139)) (node (lf 67624059232307) (lf 963849490866536464) (lf 67624059232307) (lf 67624059232307)) (node (lf 120410684874907) (lf 8265123239698251857992) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 747674507984289804) (lf 2056315) (lf 2056315))) (node (node (lf 778255) (lf 1008901984982138926) (lf 127557845188696) (lf 778255)) (node (lf 47834058006599) (lf 927827290783072284) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 122604942032908) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 1044932977064558628) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1613957) (lf 3162439) (lf 118758396592166) (lf 1613957)) (node (lf 12550758539) (lf 1080969474624847936) (lf 12550758539) (lf 12550758539)) (node (lf 59929625468941) (lf 8043699249423435006004) (lf 59929625468941) (lf 59929625468941)) (node (lf 1639371844329750628) (lf 1004423676739420234) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9731956871) (lf 3441009) (lf 7969876246530466807864) (lf 9731956871)) (node (lf 64325524299813) (lf 7895909104260166680592) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415315) (lf 7527172407557188288576) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 828737102253850632) (lf 2023543) (lf 2023543))) (node (node (lf 1515681) (lf 1116999919636250640) (lf 108864805060676) (lf 1515681)) (node (lf 35738222026781) (lf 8264925057125391384604) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555702301) (lf 8855401037858544992332) (lf 53332555702301) (lf 53332555702301)) (node (lf 17248985309) (lf 76973062193164) (lf 17248985309) (lf 17248985309))) (node (node (lf 8191210140627507527822) (lf 107214463991860) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 810743596075876398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 778276) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 7248248868) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1140924421) (lf 3408207) (lf 1044928579018129450) (lf 1140924421)) (node (lf 11745419407) (lf 112155823800387) (lf 11745419407) (lf 11745419407)) (node (lf 131405532717255) (lf 8855446060660679245876) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 16376389748) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971768328) (lf 3506553) (lf 12348915768) (lf 1224996691971768328)) (node (lf 101717107859607) (lf 8855247882485865283600) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 8855365002464456196160) (lf 53332287332425) (lf 53332287332425)) (node (lf 9150697582724241866934) (lf 7969876220142187741192) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 918841536836894748) (lf 8117513256112264724548) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 7527091322972686172188) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778327) (lf 1080983764853276756) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 115458116829196) (lf 2105595) (lf 2105595))) (node (node (lf 15100813457) (lf 927841589735833654) (lf 15100813457) (lf 15100813457)) (node (lf 12101532535098123517960) (lf 8855337970971087274030) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638257831) (lf 882798991828877354) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 884772) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 6789203551122010554406) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 107214866645050) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033081278475) (lf 9150404814656219037748) (lf 50033081278475) (lf 50033081278475)) (node (lf 136904835915977) (lf 990896933730746424) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 3473755) (lf 1044932977064640562) (lf 11476885643)) (node (lf 32439284424723) (lf 123151745450019) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605092909203) (lf 981884780365381686) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 74770817515528) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147990675) (lf 123156241842243) (lf 990899676335603772) (lf 12147990675)) (node (lf 106115288719541) (lf 9150449830861283524624) (lf 106115288719541) (lf 106115288719541)) (node (lf 51133398278219) (lf 8265060189303468556360) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238745) (lf 8560262102494514708488) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805813389) (lf 864786796906020910) (lf 120959835799626) (lf 10805813389)) (node (lf 97926681115943860034904130) (lf 7527172387765978988572) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876645) (lf 909832137216704520) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 1098969576328445988) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1089541) (lf 3408193) (lf 11140562982) (lf 1089541)) (node (lf 1333122666856742920) (lf 927847087293972544) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 8634058123378647646346) (lf 8265006135112823734324) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960491) (lf 972885278027612228) (lf 7449960491) (lf 7449960491))) (node (node (lf 10537246853) (lf 3195235) (lf 891813885987225656) (lf 10537246853)) (node (lf 8929061900174174208146) (lf 1080987066810892384) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12544200349672429731908) (lf 7600977394952135344186) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 66528305913909) (lf 8560036922513145774088) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 918841536031588368) (lf 16375513148) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 8265105194513416765456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 9150593976835685220424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 93467883945996) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319055) (lf 1116988376039227438) (lf 14764834908) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 981870486714220572) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 1044957718492545036) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 909828284765110308) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 8117513239619590307878) (lf 9597689991)) (node (lf 1400973) (lf 1116998268757762112) (lf 1400973) (lf 1400973)) (node (lf 121509793800333) (lf 927840484922605620) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639371844329701452) (lf 14497079384) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 13892706443) (lf 3539313) (lf 9002893914660080746552) (lf 13892706443)) (node (lf 16443154611) (lf 9150287701274697891856) (lf 16443154611) (lf 16443154611)) (node (lf 9076798002144061571270) (lf 8265042170506912530496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986896951) (lf 8117396129536604045320) (lf 7986896951) (lf 7986896951))) (node (node (lf 1777849) (lf 878300893853155356) (lf 111063828348996) (lf 1777849)) (node (lf 1423171021246464028) (lf 6862999529118679597084) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 12839366271999406604316) (lf 9150593979034708475980) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 17181917404) (lf 107761535320076) (lf 17181917404) (lf 17181917404))) (node (node (lf 6509830173) (lf 1008905283517022260) (lf 6509830173) (lf 6509830173)) (node (lf 48933166964805) (lf 819750795330633774) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 120959097602084) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 972885277557686308) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110510650499207) (lf 3162451) (lf 8560172049193664806954) (lf 110510650499207)) (node (lf 8781505959233624260750) (lf 1008918477656555596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999912930287337614) (lf 7527109351664846848054) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 1098997069152944216) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 3309947) (lf 8560235107285029503032) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 8264961079325340647440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103972048137830297584173128) (lf 1008911876090396736) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528305946681) (lf 9002893888271801679880) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111123) (lf 107212853379100) (lf 972885278900027460) (lf 14698111123)) (node (lf 17248559289) (lf 7379535384781250838556) (lf 17248559289) (lf 17248559289)) (node (lf 1827031) (lf 1117024657037197396) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 9396125708) (lf 2105535) (lf 2105535))) (node (node (lf 319523) (lf 963877534855512118) (lf 319523) (lf 319523)) (node (lf 128107668906183) (lf 927837186387722286) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 1004403883919212594) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 1098993765584617508) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 97867675353126) (lf 1335429)) (node (lf 8486322024707295297670) (lf 981891933633462330) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 837768492375031860) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905372803273) (lf 122609103093820) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 15944059559947) (lf 3244381) (lf 7748515314347014651954) (lf 15944059559947)) (node (lf 92487031319406406334308386) (lf 131954482479188) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1089990970752647314) (lf 9150593966940080570422) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662547) (lf 972852292208590856) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147990661) (lf 878297594512916496) (lf 13288128572) (lf 12147990661)) (node (lf 136902151184567) (lf 8265042144118633463824) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 963880277192114248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 1044909887589253128) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990879889489084556) (lf 927848737299611694) (lf 7969939306820854759498) (lf 990879889489084556)) (node (lf 125907840344261) (lf 9150485866255372320796) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 945860934235734024) (lf 942187) (lf 942187)) (node (lf 2105585) (lf 1044928579017981988) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 107763280150566) (lf 2483134469)) (node (lf 32438747488267) (lf 963875884313002048) (lf 32438747488267) (lf 32438747488267)) (node (lf 59928551710789) (lf 900818887158333492) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 13289119814) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3539303) (lf 972878680487854136) (lf 1171471)) (node (lf 31339638579237) (lf 1117024662070427760) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 8855355991966666555450) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114419) (lf 7231889363602151653384) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429905047) (lf 963877532305375248) (lf 990910671452045372) (lf 14429905047)) (node (lf 138001260109995) (lf 9150566924451595370512) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555817045) (lf 8265069198701746569292) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056411) (lf 7453313345080875483148) (lf 2056411) (lf 2056411))) (node (node (lf 1269903) (lf 837768497676632116) (lf 16375513196) (lf 1269903)) (node (lf 127007486189767) (lf 8265105201110486532124) (lf 127007486189767) (lf 127007486189767)) (node (lf 1597603) (lf 105015708942372) (lf 1597603) (lf 1597603)) (node (lf 3318163) (lf 990893079265738788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3490121) (lf 1044926380263669798) (lf 11208351879)) (node (lf 61026049810471) (lf 109964249694280) (lf 61026049810471) (lf 61026049810471)) (node (lf 120960038027404) (lf 981883680853753908) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584211023) (lf 14967079004) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3309941) (lf 9002902921859335503928) (lf 7600842263877932630150)) (node (lf 30239992635415) (lf 8264925050528321617936) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 918839882737614912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 891787497708158984) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139145) (lf 878304192388087836) (lf 909834884116725828) (lf 14564139145)) (node (lf 516143) (lf 810733700471226396) (lf 516143) (lf 516143)) (node (lf 14832853197) (lf 1080977167783460942) (lf 14832853197) (lf 14832853197)) (node (lf 1056887) (lf 882782500026875916) (lf 1056887) (lf 1056887))) (node (node (lf 1319069) (lf 1116991674574110772) (lf 1319069) (lf 1319069)) (node (lf 48933166964745) (lf 9150422825756193669166) (lf 48933166964745) (lf 48933166964745)) (node (lf 134155989721284) (lf 801731999512805414) (lf 134155989721284) (lf 134155989721284)) (node (lf 3440925) (lf 13288128548) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13490069641) (lf 3391829) (lf 134151828045866) (lf 13490069641)) (node (lf 16174817455) (lf 1117004870861127756) (lf 16174817455) (lf 16174817455)) (node (lf 1728595) (lf 864791189650931766) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 6124949611188743929864) (lf 1974385) (lf 1974385))) (node (node (lf 5570453523) (lf 3408255) (lf 8560262128882793775160) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 837748701165731856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 8855401031261475225664) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643749955258445950812216) (lf 111059801817096) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618171440365453450) (lf 981891931620196380) (lf 1044942872938086468) (lf 8043618171440365453450)) (node (lf 565315) (lf 8264979100320919928860) (lf 565315) (lf 565315)) (node (lf 12987084341976450695256) (lf 9150593986731289870426) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056383) (lf 8560280119092047478796) (lf 2056383) (lf 2056383))) (node (node (lf 1400995) (lf 1008913531129298998) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 981880382318870574) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642343) (lf 11946156082) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457321) (lf 1044956066809085988) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 6567806593440074252326) (lf 90117)) (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 9150593962542034059310) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8121032805) (lf 1004413779926663224) (lf 8121032805) (lf 8121032805))) (node (node (lf 5033517067) (lf 3490135) (lf 7748461271151486107698) (lf 5033517067)) (node (lf 16174817425) (lf 1080977171206242382) (lf 16174817425) (lf 16174817425)) (node (lf 50033483997203) (lf 900819986669961270) (lf 50033483997203) (lf 50033483997203)) (node (lf 1657395039200723048) (lf 8117197971152999383048) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013723795) (lf 105564055560256) (lf 9003056044246666379320) (lf 12013723795)) (node (lf 4362543159) (lf 7527136352371890192400) (lf 4362543159) (lf 4362543159)) (node (lf 16711885015) (lf 8855446067257749012544) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554777) (lf 120955406614536) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10478020867438799962124) (lf 1116982328255512604) (lf 127556637229126) (lf 10478020867438799962124)) (node (lf 1630403) (lf 7600923335263932383260) (lf 1630403) (lf 1630403)) (node (lf 141302345474265) (lf 860280996443275272) (lf 141302345474265) (lf 141302345474265)) (node (lf 1958079) (lf 91263491948580) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597575) (lf 3440955) (lf 828753594928267302) (lf 1597575)) (node (lf 7046897703) (lf 1116999922454822970) (lf 7046897703) (lf 7046897703)) (node (lf 129207314784459) (lf 9150422829054728552500) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621465800) (lf 909834883244310596) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9731940491) (lf 3408225) (lf 127555295051826) (lf 9731940491)) (node (lf 102816485367955) (lf 1080981571400237142) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995625029) (lf 7896071256936496496698) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 6272640657369000624136) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175943) (lf 878304191582781456) (lf 990902974870536252) (lf 3691175943)) (node (lf 1116998273120780468) (lf 8265060158517142978576) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 138003542139083) (lf 8265105225299742343240) (lf 138003542139083) (lf 138003542139083)) (node (lf 9187586568371679461560) (lf 9395535884) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 221207) (lf 963877534318641198) (lf 127557442535506) (lf 221207)) (node (lf 1026930679425286276) (lf 8265060165114212745244) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876163) (lf 1044909887320743944) (lf 1876163) (lf 1876163)) (node (lf 17249018049) (lf 945853783786012708) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 108862791794726) (lf 13221568645)) (node (lf 12550791339) (lf 1008911880586788928) (lf 12550791339) (lf 12550791339)) (node (lf 59929625468997) (lf 7600977391653600460852) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722712141) (lf 13556768842) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3154239495) (lf 3342701) (lf 7453367412465659838520) (lf 3154239495)) (node (lf 33538930286629) (lf 7379400270195359711248) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 1116994970223018042) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641205941) (lf 97865662087176) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14563860617) (lf 1080953530431176720) (lf 127550597431356) (lf 14563860617)) (node (lf 1126004372998078618) (lf 7379481341585722294300) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398229021) (lf 1080976068271833164) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250171) (lf 882782497342455820) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826967) (lf 918841538447507508) (lf 1098993765584830546) (lf 1826967)) (node (lf 118211393151111) (lf 9150666010240467468316) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047258181) (lf 108858027065380) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 118753161871396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 882798990016872490) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 1117002671837872200) (lf 11745452199) (lf 11745452199)) (node (lf 12322848423038629232654) (lf 9150548929844295155764) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449731119) (lf 884831) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224988445433233416) (lf 3424633) (lf 118759604551736) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 810727103401459728) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 9150503900445091135552) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 7305793433487435923464) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107127827) (lf 918820090991108124) (lf 13154222148) (lf 6107127827)) (node (lf 1581121) (lf 9150395794262824747036) (lf 1581121) (lf 1581121)) (node (lf 1008927827197264028) (lf 1080981565829988436) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 974959) (lf 7748542315054057996300) (lf 974959) (lf 974959))) (node (node (lf 1581217) (lf 900827140072210486) (lf 1581217) (lf 1581217)) (node (lf 57730333745161) (lf 9150449847353957941294) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 11140849702) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 14496235556) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 90119) (lf 3457327) (lf 93469628776486) (lf 90119)) (node (lf 100617059360903) (lf 918841538850160698) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 819754093865517108) (lf 1663051) (lf 1663051)) (node (lf 8121032777) (lf 945860937456959544) (lf 8121032777) (lf 8121032777))) (node (node (lf 13624254603) (lf 3359067) (lf 11945869362) (lf 13624254603)) (node (lf 30240126951443) (lf 117660831105108) (lf 30240126951443) (lf 30240126951443)) (node (lf 102158438002440724053245970) (lf 9150485880549023481910) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541480) (lf 765686706262540296) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161436819) (lf 13086916643) (lf 13153894460) (lf 14161436819)) (node (lf 66524816023605) (lf 8043645186436697161744) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885001) (lf 918844280784126024) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283625) (lf 7969939270536971042824) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361549) (lf 819750800632234030) (lf 8560262136579375169606) (lf 10537361549)) (node (lf 46734412161093) (lf 8265006121918684200988) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564941984) (lf 882810539452432392) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034801) (lf 972868784883023908) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335443) (lf 3309885) (lf 828753598149492774) (lf 1335443)) (node (lf 7046733833) (lf 918839888039215168) (lf 7046733833) (lf 7046733833)) (node (lf 8634058124478226456770) (lf 864790090139303988) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255283307) (lf 14966882372) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537279629) (lf 3514795) (lf 1044932977333436466) (lf 10537279629)) (node (lf 6863008549520194945170) (lf 1080983768276009050) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672078421) (lf 7527172404258653405242) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306159669) (lf 91268592222216) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1237127) (lf 878307490117713936) (lf 14764703804) (lf 1237127)) (node (lf 33539064422427) (lf 1008885487811330064) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003407855771) (lf 8855419050058031251528) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332443) (lf 91268860657676) (lf 8255332443) (lf 8255332443))) (node (node (lf 86441664369572614215221262) (lf 1008913530592428078) (lf 14496399448) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 8265069172313467502620) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892547) (lf 1004403881369075724) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 1098976173398310948) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3211591) (lf 127554489745446) (lf 1105927)) (node (lf 15772115115) (lf 1080971125838446656) (lf 15772115115) (lf 15772115115)) (node (lf 121509793849541) (lf 8265060178308352278580) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429734148749317144652) (lf 1044946177043005514) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11745239183) (lf 3457393) (lf 8117450199120411656248) (lf 11745239183)) (node (lf 11363716799950966136882) (lf 8043483056850111528976) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804250415303) (lf 900825484228100160) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 7231952413996934955016) (lf 8121147495) (lf 8121147495))) (node (node (lf 1777825) (lf 783715955829489692) (lf 7969885260326791331908) (lf 1777825)) (node (lf 33539064504349) (lf 8855220867485170778140) (lf 33539064504349) (lf 33539064504349)) (node (lf 51132995575837) (lf 9150548943038434689100) (lf 51132995575837) (lf 51132995575837)) (node (lf 140754267570396) (lf 1098955282677465100) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 1318945) (lf 963877534721294388) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 8264952088618760306734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 1826852) (lf 7315693605) (lf 7315693605)) (node (lf 3408145) (lf 134148203708452) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4899086345) (lf 3457359) (lf 93465736609834) (lf 4899086345)) (node (lf 16040452263) (lf 112163272949836) (lf 16040452263) (lf 16040452263)) (node (lf 113813078204559) (lf 9150593965840568942644) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 1044950569250971730) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956877) (lf 3539321) (lf 134152767569976) (lf 9731956877)) (node (lf 135802102669479) (lf 9150395787665754980368) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 9150512907644345892928) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 8117450172732132589576) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 927831143905607708) (lf 945863681135755332) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 819740899725983772) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 778319) (lf 1117012562409111636) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 118756651761676) (lf 2105591) (lf 2105591))) (node (node (lf 15101075617) (lf 927848737836482614) (lf 15101075617) (lf 15101075617)) (node (lf 119310502125765) (lf 9150485876150976970798) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 11409285162) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 16375513124) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 801731997163995174) (lf 1106053)) (node (lf 1035927981531652258) (lf 963872585778118714) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385855918146) (lf 7084387492795500675124) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136905372803301) (lf 1044940129259290680) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3490139) (lf 1098976173398392882) (lf 13624369291)) (node (lf 63225878470707) (lf 123156241842260) (lf 63225878470707) (lf 63225878470707)) (node (lf 1089990970954113218) (lf 1008906378532257846) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 882780298319003656) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286277) (lf 734172510832263184) (lf 1044942872669356092) (lf 1286277)) (node (lf 12416639157) (lf 7527172381168909221904) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978123) (lf 8855355999663247949896) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641238713) (lf 8560280116893024223240) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14832378013) (lf 878307492130979886) (lf 127556905664586) (lf 14832378013)) (node (lf 97926681079912863791333380) (lf 900805693018800156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 12818907144) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 828755793682972708) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 872488965) (lf 3440961) (lf 1044926379994873894) (lf 872488965)) (node (lf 1333122668064718856) (lf 927848738507571264) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 8634058124478159274122) (lf 8855301945472603127860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266891) (lf 1004421477313478724) (lf 8255266891) (lf 8255266891))) (node (node (lf 13758472325) (lf 3228003) (lf 909828284765143096) (lf 13758472325)) (node (lf 8929061901273685835922) (lf 1080987068958376032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544308438262711230546) (lf 918836584202731578) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13724918087124272316468) (lf 747672312182259720) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429642899) (lf 927831143100301328) (lf 972892974139195452) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 9150548910053085855760) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 9150666034429723279432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13946292525157864652858) (lf 801717703512834060) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 1564833) (lf 1116999921649516590) (lf 134155183489116) (lf 1564833)) (node (lf 98531217821732469624815622) (lf 1008892084881096732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 105014769303588) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 12348489764) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 3375433) (lf 9002956955159259398182) (lf 10134560903)) (node (lf 1392780) (lf 1116999922857476160) (lf 1392780) (lf 1392780)) (node (lf 120960038027460) (lf 8265069185507607035956) (lf 120960038027460) (lf 120960038027460)) (node (lf 1957999) (lf 14496292952) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3178869) (lf 108863999754296) (lf 11745222791)) (node (lf 16443187381) (lf 7084333429808762830864) (lf 16443187381) (lf 16443187381)) (node (lf 8191327264458147414166) (lf 8855337980866691924032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 8560117987306438590472) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458889) (lf 819744752848519196) (lf 7748542345840383574084) (lf 12416458889)) (node (lf 532543) (lf 7084360458003596869660) (lf 532543) (lf 532543)) (node (lf 123709890977997) (lf 9150666036628746534988) (lf 123709890977997) (lf 123709890977997)) (node (lf 16779215068) (lf 7748515293456293724172) (lf 16779215068) (lf 16779215068))) (node (node (lf 4362346513) (lf 1008905279020490804) (lf 4362346513) (lf 4362346513)) (node (lf 57729259987013) (lf 837765193840148526) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 127556167467044) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 990899676335603748) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13490004103) (lf 3195219) (lf 111062083518506) (lf 13490004103)) (node (lf 1581231) (lf 1008918479804039244) (lf 1581231) (lf 1581231)) (node (lf 1071978770998050958) (lf 8264979114614571089974) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 127556167499880) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3416479) (lf 945857084065988664) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 9150404794865009737744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 1080969471202066496) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66527500640313) (lf 108860778528776) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 963859940924637212) (lf 8560280149878373056580) (lf 12550627467)) (node (lf 17248559265) (lf 7527109337371195686940) (lf 17248559265) (lf 17248559265)) (node (lf 1827023) (lf 8265123247394833252438) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 134149814779916) (lf 2056439) (lf 2056439))) (node (node (lf 352291) (lf 981884785264377910) (lf 352291) (lf 352291)) (node (lf 119310502125705) (lf 8265069182209072152622) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 122607492366386) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 990910671452045348) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 8117369124431514189862) (lf 1597573)) (node (lf 3825524773) (lf 1008908582051905594) (lf 3825524773) (lf 3825524773)) (node (lf 99740291233317385788735498) (lf 7896044232040197341236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150666052579048063176) (lf 778300) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 15944059559941) (lf 3277149) (lf 7969876243231931924530) (lf 15944059559941)) (node (lf 92487031319405306755432466) (lf 136352529055828) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 9150666024534118629430) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 990866690986508296) (lf 16443662515) (lf 16443662515))) (node (node (lf 98966516678788) (lf 810737552788455440) (lf 1044943972181000252) (lf 98966516678788)) (node (lf 16711622839) (lf 8855337954478412857360) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357895706) (lf 981894675970031688) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136904835801273) (lf 9003056017858387312648) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 270363) (lf 95663149137955) (lf 8117513259410799607882) (lf 270363)) (node (lf 112713432342661) (lf 7600977378459460927516) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 945830694914506760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105569) (lf 828760191729549348) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 7748515307749944885286) (lf 4630618117)) (node (lf 58827831894059) (lf 963877535526600768) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 7896107282434980642868) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 13288333382) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973579) (lf 3178861) (lf 990893079265771576) (lf 1140973579)) (node (lf 64325255864371) (lf 6420169578360718196752) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106488855) (lf 9150503897146556252218) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641320629) (lf 93467615510536) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237129) (lf 981874338628845584) (lf 1044953867785797692) (lf 1237129)) (node (lf 138001260109979) (lf 8855446040869469945872) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817037) (lf 9150512914241415659596) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056379) (lf 101164465455116) (lf 2056379) (lf 2056379))) (node (node (lf 1564827) (lf 878304193998700596) (lf 8117540285406610391122) (lf 1564827)) (node (lf 113812943986823) (lf 9150548916650155622428) (lf 113812943986823) (lf 113812943986823)) (node (lf 8929278100447367282850) (lf 122607894986788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3482023) (lf 1044936275599491108) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3539273) (lf 9003056034351061729318) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 963880284506996808) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 990904631520952460) (lf 1008905279020630068) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584210991) (lf 15570108479) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3342709) (lf 111063023042616) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 9150368766067990708240) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 7896125303430559924288) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 9127297032) (lf 16712130775) (lf 16712130775))) (node (node (lf 972878685320429704) (lf 864776894657355804) (lf 115461874925636) (lf 972878685320429704)) (node (lf 1581247) (lf 7896017197248293535772) (lf 1581247) (lf 1581247)) (node (lf 14832853149) (lf 1117005965339295822) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 7453376395475658784780) (lf 1056879) (lf 1056879))) (node (node (lf 10805813393) (lf 1116999922052169780) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 7379562416274619760686) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1004403883113906214) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 13556596772) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900799099506311300) (lf 3424597) (lf 1044928579286925354) (lf 900799099506311300)) (node (lf 16174669969) (lf 113262784577614) (lf 16174669969) (lf 16174669969)) (node (lf 50033618231379) (lf 8265006136212335362102) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 6789032397843495747592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237139) (lf 3441023) (lf 9002983986652628320312) (lf 1237139)) (node (lf 1515577) (lf 8043618164838932889616) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 9150548936441364922432) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643491687329514818043960) (lf 7969903241739952013320) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1286173) (lf 1008895937198424092) (lf 1098986069003436100) (lf 1286173)) (node (lf 581699) (lf 8855274910680699322396) (lf 581699) (lf 581699)) (node (lf 12986944728738600517664) (lf 9150666044325327929434) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023663) (lf 990868891083964428) (lf 2023663) (lf 2023663))) (node (node (lf 1466531) (lf 1080963977066709046) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 1008901980485746734) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161895) (lf 14966734898) (lf 7584161895) (lf 7584161895)) (node (lf 3506473) (lf 1098999263142838308) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 6789167522324991524902) (lf 155653)) (node (lf 3691372583) (lf 900822190994817082) (lf 3691372583) (lf 3691372583)) (node (lf 8560262138234951729288) (lf 9150666020136072118318) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 12819300408) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3178841) (lf 8560118010396182773810) (lf 9597722763)) (node (lf 131954281660560) (lf 1080977173353726030) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033618214931) (lf 7896107283534492270646) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657395039200706664) (lf 8559919828922833928200) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161207443) (lf 109964249595939) (lf 1098979471933669432) (lf 14161207443)) (node (lf 66524816023607) (lf 7600923328666862616592) (lf 66524816023607) (lf 66524816023607)) (node (lf 136904298930377) (lf 9150593972437638709312) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775554745) (lf 127552476479496) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10478164982626875817996) (lf 1116999920441557020) (lf 13288439878) (lf 10478164982626875817996)) (node (lf 1663171) (lf 864776895999770652) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 860285394489851912) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1827007) (lf 882796790993436708) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1204363) (lf 3506491) (lf 7231952430489609371686) (lf 1204363)) (node (lf 7046750217) (lf 900825489529700416) (lf 7046750217) (lf 7046750217)) (node (lf 120410282221707) (lf 7379562419573154644020) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117024664621449416) (lf 1004413780731969604) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10537246859) (lf 3440993) (lf 134152364916786) (lf 10537246859)) (node (lf 102816619585683) (lf 1117010368419266646) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045651) (lf 8265006138411358617658) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 6567788562548890320904) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659591) (lf 864770297587589136) (lf 111057922768956) (lf 5838659591)) (node (lf 1531963) (lf 8855355968876922372112) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 8855401035659521736776) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302006923448) (lf 1044912086343516172) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 221199) (lf 981880387217866798) (lf 14093746258) (lf 221199)) (node (lf 1026932878448541828) (lf 8855355975473992138780) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876131) (lf 105012488142856) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 972875381952888868) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1155205) (lf 3293509) (lf 111061815083046) (lf 1155205)) (node (lf 11745452171) (lf 1008911876090257472) (lf 11745452171) (lf 11745452171)) (node (lf 51132458639373) (lf 918833285667848244) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722662989) (lf 14966931530) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5301985295) (lf 3285391) (lf 107764488110136) (lf 5301985295)) (node (lf 64325524332597) (lf 7526974222785304559632) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215052822) (lf 9150593969139103825978) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443547829) (lf 7969795155348894924808) (lf 16443547829) (lf 16443547829))) (node (node (lf 14564139159) (lf 1080971122617221136) (lf 1099005860212703292) (lf 14564139159)) (node (lf 1126004372998013082) (lf 7527055294175667142684) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555767885) (lf 1117004865827668044) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846119099) (lf 909804095509331980) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564815) (lf 927840490224205876) (lf 1098997064119713880) (lf 1564815)) (node (lf 8486466157489772093634) (lf 7084360467899201519662) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047258149) (lf 111063492804644) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 120952453562404) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3342667) (lf 11408998442) (lf 1122313)) (node (lf 11745452175) (lf 927853686511222860) (lf 11745452175) (lf 11745452175)) (node (lf 12322920488879339945998) (lf 8265123228703135580212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 1826924) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224996691971784716) (lf 3449251) (lf 120958627840056) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 8043591143241168617488) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 927847081992372288) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 107761266884616) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 918823944650850332) (lf 134153572876356) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 6863008536317934354460) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 794719) (lf 1117010363385823316) (lf 794719) (lf 794719)) (node (lf 909407) (lf 8117477196528920117260) (lf 909407) (lf 909407))) (node (node (lf 1843361) (lf 918834390481076278) (lf 1843361) (lf 1843361)) (node (lf 12101532526851584983048) (lf 900815588623450158) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16577798375) (lf 14966636582) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 14764703780) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 8560054953404329705510) (lf 155655)) (node (lf 127005875364007) (lf 927843788759089210) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 8264961099116549947444) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803303) (lf 945857083193573432) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476787339) (lf 3391835) (lf 945853783786094642) (lf 11476787339)) (node (lf 63225610018867) (lf 119857706909780) (lf 63225610018867) (lf 63225610018867)) (node (lf 102158438020456222074355730) (lf 918834385179476022) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 801715503818375176) (lf 1990771) (lf 1990771))) (node (node (lf 1286291) (lf 117660831105059) (lf 945863679390810172) (lf 1286291)) (node (lf 8120639541) (lf 8265006115321614434320) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867454570696) (lf 7896125307828606435400) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141303956283609) (lf 8117513223126915891208) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14832345243) (lf 878301994572759086) (lf 115462277578826) (lf 14832345243)) (node (lf 55531042086981) (lf 8855301932278463594524) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909216) (lf 882780300131205128) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034785) (lf 990883183660941348) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597587) (lf 3350935) (lf 9002839861568947552294) (lf 1597587)) (node (lf 7046897673) (lf 918839882200670272) (lf 7046897673) (lf 7046897673)) (node (lf 8043708269824413548682) (lf 7896071253637961613364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742795) (lf 945863680263340100) (lf 7315742795) (lf 7315742795))) (node (node (lf 112710479126669) (lf 3539297) (lf 9003056040948131495986) (lf 112710479126669)) (node (lf 8929061901273753084066) (lf 1080983770423492698) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610181) (lf 8855337977568157040698) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306045013) (lf 7969741112153366380552) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1499287) (lf 900827137522073616) (lf 15570108476) (lf 1499287)) (node (lf 67624059232299) (lf 1080943082922999824) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029675210) (lf 9150566955237920948296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332411) (lf 8560036924712169029644) (lf 8255332411) (lf 8255332411))) (node (node (lf 1319067) (lf 1080959579020197934) (lf 134154915053656) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 9150512887853136592924) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892515) (lf 9396019212) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 101159096746020) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 11140956198) (lf 4764803079)) (node (lf 15771984011) (lf 1116998268757737507) (lf 15771984011) (lf 15771984011)) (node (lf 112713566560397) (lf 8855355988668131672116) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639371844329750604) (lf 14093639762) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 13892722831) (lf 3482023) (lf 8560172056890246201400) (lf 13892722831)) (node (lf 12416622771) (lf 8264843985735028801552) (lf 12416622771) (lf 12416622771)) (node (lf 135804116164807) (lf 7896107289032050409536) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 101164197019656) (lf 8121147479) (lf 8121147479))) (node (node (lf 1515657) (lf 878297595318222876) (lf 8560181070686570725444) (lf 1515657)) (node (lf 35738221977629) (lf 9150368772665060474908) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839366271999406669900) (lf 8265123241897275113548) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 17181917428) (lf 7305793435686459179020) (lf 17181917428) (lf 17181917428))) (node (node (lf 2214830097) (lf 981891933230809140) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 8855247898978539700270) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 115461539381284) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 13153894436) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9740205138888510980100) (lf 3490127) (lf 1098971775351881770) (lf 9740205138888510980100)) (node (lf 96218744414351) (lf 963882483530252364) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717199) (lf 9150666023434607001652) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 1099000918718709842) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956873) (lf 3187075) (lf 7969939296925250109496) (lf 9731956873)) (node (lf 100617327796375) (lf 7084369458605781860368) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 963875879145603136) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528306077785) (lf 8560172030501967134728) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698127515) (lf 927848736091652124) (lf 8117540277710028996676) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 8264961085922410414108) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1843423) (lf 1080987063388209236) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 120955675049996) (lf 2105583) (lf 2105583))) (node (node (lf 1335331) (lf 107214598209590) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 918829987132964910) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1044940128319766570) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 972892974139195428) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 7231925408891845099558) (lf 1138821)) (node (lf 1035923583015338118) (lf 963877535123947578) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 7379535397975390371892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789388489) (lf 1098983324787834936) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624500363) (lf 3539291) (lf 7305793456577180106802) (lf 13624500363)) (node (lf 63225610002451) (lf 123151745450051) (lf 63225610002451) (lf 63225610002451)) (node (lf 981902380672499858) (lf 1080963973643927606) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896691) (lf 909801896485879816) (lf 16577896691) (lf 16577896691))) (node (node (lf 1482909) (lf 878287698908119056) (lf 107759387836476) (lf 1482909)) (node (lf 136901614297269) (lf 7896107262643771342864) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608357357961290) (lf 9150503904843137646664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905641107641) (lf 990866692060708872) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 121506840682637) (lf 918829992434565166) (lf 13556875338) (lf 121506840682637)) (node (lf 97926681115941660810297348) (lf 8043681221830785957916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 9127583752) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 93462515236900) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 91266713354278) (lf 2483101701)) (node (lf 1333122668064702472) (lf 105564055699520) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 1679437) (lf 9150449850652492824628) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 1044942878508122180) (lf 7181262891) (lf 7181262891))) (node (node (lf 13758603405) (lf 3309923) (lf 12348522552) (lf 13758603405)) (node (lf 1482805) (lf 1117015863829921888) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230532) (lf 7896125300132025040954) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 112434528969722038816768052) (lf 9002758780282980319240) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 927848735286345744) (lf 990907372917112892) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 8265123208911926280208) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 927853679062138956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056435) (lf 97865930522636) (lf 2056435) (lf 2056435))) (node (node (lf 1826977) (lf 819754099167117364) (lf 15570141288) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 1080949679992766492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 105015306240036) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 945857082320945188) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 8560262118987189125158) (lf 11208302727)) (node (lf 1433647) (lf 918844288233209928) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 9150512901047276126260) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211051) (lf 14967046232) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706439) (lf 3195253) (lf 8560181064089500958776) (lf 13892706439)) (node (lf 134152768102578) (lf 783705505637187600) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798002144061571222) (lf 9150485886046581620800) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 9002839845076273135624) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942537) (lf 878301993364799516) (lf 7969903274725300846660) (lf 14563942537)) (node (lf 516155) (lf 7379508363183486566428) (lf 516155) (lf 516155)) (node (lf 15101305051) (lf 963883575726997582) (lf 15101305051) (lf 15101305051)) (node (lf 17181868252) (lf 8117450174931155845132) (lf 17181868252) (lf 17181868252))) (node (node (lf 6509830161) (lf 1008913530995081268) (lf 6509830161) (lf 6509830161)) (node (lf 40136939708425) (lf 8264979110216524578862) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 12818677796) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 1044942872669356068) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9731907717) (lf 3227987) (lf 118758665027626) (lf 9731907717)) (node (lf 1433745) (lf 1080976071694614604) (lf 1433745) (lf 1433745)) (node (lf 1071978770998018190) (lf 7379562420672666271798) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 1099005865245966440) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3359103) (lf 9002956965054864048184) (lf 1204243)) (node (lf 9076653869361651925142) (lf 7084387473004291375120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601495457864) (lf 1116998268757901376) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 113643749955258445950943320) (lf 7969885227341442498568) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111115) (lf 963877533110681628) (lf 990899677409542212) (lf 14698111115)) (node (lf 1153027620231119008) (lf 837755298235498524) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 9150566962934502342742) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 8117513225325939146764) (lf 2056431) (lf 2056431))) (node (node (lf 417827) (lf 981891933365026870) (lf 417827) (lf 417827)) (node (lf 128106595147913) (lf 9150512897748741242926) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 882803389875388466) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375401) (lf 1044953867785797668) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 8560090982201348735014) (lf 1138823)) (node (lf 2617548809) (lf 1008913531397734458) (lf 2617548809) (lf 2617548809)) (node (lf 120410416455883) (lf 8043618184630142189620) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465828) (lf 1826876) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42333143965709) (lf 3342685) (lf 9002893911361545863218) (lf 42333143965709)) (node (lf 102816619602099) (lf 981902379597906006) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076883) (lf 7379562422871689527354) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880275) (lf 1044909887320260616) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 819744752043212816) (lf 13556596796) (lf 1237015)) (node (lf 12953526453) (lf 9150485859658302554128) (lf 12953526453) (lf 12953526453)) (node (lf 121510733439179) (lf 1008916274136907848) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360920) (lf 747674506507878412) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270359) (lf 95668451049518) (lf 945866979670638666) (lf 270359)) (node (lf 1026932878649893058) (lf 918820091528314908) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892581) (lf 972852292678778888) (lf 1892581) (lf 1892581)) (node (lf 2105537) (lf 97860561813540) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 8560172046994641551398) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 981890282822516800) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59929625469003) (lf 8265042163909842763828) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 14966898758) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 3244397) (lf 1044936275599523896) (lf 1140973575)) (node (lf 33538661834789) (lf 6641530507245635469328) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 981886979388637242) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662517) (lf 8560054936911655288840) (lf 16443662517) (lf 16443662517))) (node (node (lf 1515671) (lf 981891930814890000) (lf 118754504278076) (lf 1515671)) (node (lf 138001260044443) (lf 9150593946049359642640) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555816989) (lf 963882476215369804) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 7748461250260765179916) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826971) (lf 864790095440904244) (lf 972892975481421906) (lf 1826971)) (node (lf 127008023060679) (lf 8265123215508996046876) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 14965768228) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 101162317971492) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3162443) (lf 801734196187250730) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 981894683016511560) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120960037978252) (lf 1080962874132299828) (lf 120960037978252) (lf 120960037978252)) (node (lf 7449960495) (lf 15570821224) (lf 7449960495) (lf 7449960495))) (node (node (lf 9346855575561) (lf 3252619) (lf 7969903268128231079992) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 6862999522521609830416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 8043699256020504772672) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130743) (lf 972852292208787464) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 864780749122306076) (lf 118760409858116) (lf 1269787)) (node (lf 1564859) (lf 8043591149838238384156) (lf 1564859) (lf 1564859)) (node (lf 15101305037) (lf 9150593980134220103758) (lf 15101305037) (lf 15101305037)) (node (lf 1056863) (lf 108861046964236) (lf 1056863) (lf 1056863))) (node (node (lf 12953329821) (lf 837769597188259894) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745221) (lf 7527136368864564609070) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 1004410480183771174) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 972888576092618788) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3359063) (lf 828760191998033970) (lf 1138699)) (node (lf 1581201) (lf 963883583041880142) (lf 1581201) (lf 1581201)) (node (lf 63227757764691) (lf 8855301946572114755638) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577380161132323242088) (lf 630578718649188360) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1269907) (lf 3473791) (lf 8560280143281303289912) (lf 1269907)) (node (lf 35737953558581) (lf 8264979093723850162192) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272279) (lf 8265123235300205346880) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445145505848) (lf 8560199052099731406856) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237069837) (lf 1008913529384468508) (lf 909835983628353606) (lf 51129237069837)) (node (lf 614467) (lf 9150422815860589019164) (lf 614467) (lf 614467)) (node (lf 106390194929471084095537184) (lf 9150666047623862812768) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023647) (lf 1044912086612508684) (lf 2023647) (lf 2023647))) (node (node (lf 3557072901) (lf 1080971125167358006) (lf 3557072901) (lf 3557072901)) (node (lf 128107668906121) (lf 1080959575597416494) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121032807) (lf 105015708975160) (lf 8121032807) (lf 8121032807)) (node (lf 3522857) (lf 127550597431332) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 765703200144965670) (lf 286725)) (node (lf 3691307015) (lf 900827140340645946) (lf 3691307015) (lf 3691307015)) (node (lf 1044953874296258696) (lf 7084369478396991160372) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8121098345) (lf 12348809272) (lf 8121098345) (lf 8121098345))) (node (node (lf 10403029131) (lf 3211609) (lf 828760195219259442) (lf 10403029131)) (node (lf 1466419) (lf 1117005968225271886) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222141603906) (lf 8265042165009354391606) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194345) (lf 630578721870413832) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 112163272884259) (lf 891820483057057852) (lf 12013756563)) (node (lf 8120639543) (lf 864770298930003984) (lf 8120639543) (lf 8120639543)) (node (lf 15101272265) (lf 9150666030031676768320) (lf 15101272265) (lf 15101272265)) (node (lf 136905775456473) (lf 9127690248) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10478164998020239958042) (lf 810743601377476654) (lf 134153707094086) (lf 10478164998020239958042)) (node (lf 1728707) (lf 7896071240443822080028) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764448) (lf 801715506838388744) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 9445859000902036996286) (lf 909818389160312868) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3178813) (lf 101166210285606) (lf 1335435)) (node (lf 3825508361) (lf 900827140743299136) (lf 3825508361) (lf 3825508361)) (node (lf 129207314800843) (lf 7527136372163099492404) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 13154902084) (lf 1925227) (lf 1925227))) (node (node (lf 13758472331) (lf 3473761) (lf 9002983983354093436978) (lf 13758472331)) (node (lf 133603213631667) (lf 1008926174237950042) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 8855301948771138011194) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 6789149491433807593480) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 864780748316999696) (lf 14093533244) (lf 5838921751)) (node (lf 33539064487979) (lf 9150503874056812068880) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139035) (lf 9150548940839411433544) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854496202495295672) (lf 6789149493632830849036) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 188431) (lf 981891932828155950) (lf 120960775323736) (lf 188431)) (node (lf 1630279) (lf 9150503880653881835548) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 105012755988492) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 990889780730806308) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 115459861659686) (lf 13221601413)) (node (lf 15772016811) (lf 1008913531800387648) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 7896125296833490157620) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144652) (lf 1004418179181199434) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956875) (lf 3375473) (lf 7748515317645549535288) (lf 9731956875)) (node (lf 64325255864357) (lf 702640712344371216) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 9150666026733141884986) (lf 119311441748167) (lf 119311441748167)) (node (lf 1117027414004498612) (lf 8560090965708674318344) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1319049) (lf 1116982327450206224) (lf 7453376426261984362564) (lf 1319049)) (node (lf 35738222026805) (lf 783712102706954268) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 8265105227498765598796) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846332125) (lf 9395732492) (lf 16846332125) (lf 16846332125))) (node (node (lf 1826959) (lf 927848737702264884) (lf 1044956067077619804) (lf 1826959)) (node (lf 7896134315035445444742) (lf 7527082325669036064814) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852630117) (lf 1564708) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 127550328635428) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1140924423) (lf 3359055) (lf 972870983906459690) (lf 1140924423)) (node (lf 16040452267) (lf 112161125466188) (lf 16040452267) (lf 16040452267)) (node (lf 12322920488879339913230) (lf 9150566944242804670516) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 16375513183) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971784712) (lf 3473785) (lf 127555697705016) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 8264952072126085890064) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882121) (lf 8265069192104676802624) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577650871) (lf 7748515291257270468616) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 918820090991370268) (lf 7969939303522319876164) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 7084369465202851627036) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778331) (lf 1008926169741606996) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 909804097791148044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12953329809) (lf 918841538581725238) (lf 12953329809) (lf 12953329809)) (node (lf 12101532535098123534344) (lf 8265042160611307880494) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638257863) (lf 860288695306485802) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 15570108452) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 765703203366191142) (lf 155659)) (node (lf 127005338427527) (lf 927848738104918074) (lf 127005338427527) (lf 127005338427527)) (node (lf 58829979639883) (lf 8855256909476329340980) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789404873) (lf 972882535221231672) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624270987) (lf 3440987) (lf 990889780730888242) (lf 13624270987)) (node (lf 63225878454323) (lf 119859854393428) (lf 63225878454323) (lf 63225878454323)) (node (lf 120410953375891) (lf 9150503894947532996662) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 828737101985251336) (lf 7852679251) (lf 7852679251))) (node (node (lf 1482899) (lf 119859854393379) (lf 972885277557686332) (lf 1482899)) (node (lf 8120705081) (lf 8855301925681393827856) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 8043699260418551283784) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 9002956938666584981512) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572230797) (lf 837765199141748782) (lf 118760812511306) (lf 121506572230797)) (node (lf 46734412128261) (lf 9150449837458353291292) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 891817738707189768) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 91266713174052) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 882796790993616934) (lf 7158066364012550996100)) (node (lf 1333122668064718884) (lf 918841539252813888) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 8634004080183119200394) (lf 8043645206227906461748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 1004418178778546244) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758505101) (lf 3162467) (lf 882806686598266936) (lf 13758505101)) (node (lf 8929043885775664726162) (lf 1117012567442522202) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045637) (lf 9150485882748046737466) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306044981) (lf 8117315064743311228936) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1761431) (lf 918823943845543952) (lf 884796) (lf 1761431)) (node (lf 32439015923739) (lf 1116971880478834704) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 8855446071655795523656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255266875) (lf 765688906493804556) (lf 8255266875) (lf 8255266875))) (node (node (lf 1319063) (lf 1080971124630487086) (lf 127558113624156) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 963856087936303132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 1044940126306500620) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 882806686598234148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 134151559610406) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 1116998271643877440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793849485) (lf 9150503893848021368884) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639370194860933196) (lf 14966997074) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 11745222795) (lf 3506545) (lf 882806689282687032) (lf 11745222795)) (node (lf 134702591025331) (lf 8855139796094808195088) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164759) (lf 8043681241621995257920) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147447) (lf 7969822176946659196936) (lf 8121147447) (lf 8121147447))) (node (node (lf 1777801) (lf 810737553593761820) (lf 891820485607211076) (lf 1777801)) (node (lf 1423172670715281460) (lf 6715425576528734748700) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 105180088500219139439820828) (lf 8855446073854818779212) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 140754267570396) (lf 7453367388276404027404) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 4362346525) (lf 1008905279020367907) (lf 4362346525) (lf 4362346525)) (node (lf 1646665) (lf 9150395804158429397038) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 115455096930340) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 945863679390810148) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9731907719) (lf 3539279) (lf 107763548586026) (lf 9731907719)) (node (lf 131403384971431) (lf 981896882039767116) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770998051014) (lf 7084387493895012302902) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943791) (lf 1044953873624399960) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940489) (lf 3219847) (lf 8117513249515194957880) (lf 9731940489)) (node (lf 135801968418983) (lf 8043600150440423374864) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769417) (lf 981890277923520576) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306077753) (lf 882780301003620360) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 89620667334684) (lf 8560262135479863541828) (lf 12550627475)) (node (lf 12953526433) (lf 9150404801462079504412) (lf 12953526433) (lf 12953526433)) (node (lf 1827035) (lf 1117015860944044116) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 127552744914956) (lf 2105567) (lf 2105567))) (node (node (lf 303139) (lf 963870386754863158) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 9150503890549486485550) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 860288695843356722) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 990907372917112868) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 7453286337776762372134) (lf 1204357)) (node (lf 1035927981061849222) (lf 981886984287633466) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 7527109350565335220276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899593) (lf 1099000916973879352) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 3178845) (lf 107764085456946) (lf 1155085)) (node (lf 63225878437907) (lf 123158389325908) (lf 63225878437907) (lf 63225878437907)) (node (lf 1089988771729391762) (lf 1116992771199762486) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846332147) (lf 9127100424) (lf 16846332147) (lf 16846332147))) (node (node (lf 1482885) (lf 783715955024183312) (lf 1098986069003108412) (lf 1482885)) (node (lf 12953526455) (lf 8043681215233716191248) (lf 12953526455) (lf 12953526455)) (node (lf 104575551798932480008470554) (lf 8855365006862502707272) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956185305) (lf 9003001974662858768392) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14832345229) (lf 918841538044854318) (lf 134153975529546) (lf 14832345229)) (node (lf 97926681115943859833552900) (lf 8855337961075482624028) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 14966390792) (lf 942183) (lf 942183)) (node (lf 2105593) (lf 11408850980) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 1098969576328626214) (lf 4630585349)) (node (lf 1400875) (lf 107215269298240) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 7527172400960118521908) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 1099000917779185732) (lf 16040943819) (lf 16040943819))) (node (node (lf 7526974222789667537028) (lf 3342691) (lf 945857082320977976) (lf 7526974222789667537028)) (node (lf 33538930286643) (lf 1117015865977405536) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 8265060181606887161914) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 765686707470549000) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14429642887) (lf 107212048072720) (lf 1098993765584617532) (lf 14429642887)) (node (lf 102816351084699) (lf 8855419019271705673744) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 7896134317226884448332) (lf 1810525) (lf 1810525)) (node (lf 2056427) (lf 7231952416195958210572) (lf 2056427) (lf 2056427))) (node (node (lf 1269911) (lf 878301994975412276) (lf 134155988795496) (lf 1269911)) (node (lf 118211393167559) (lf 1116978477548601372) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990819) (lf 122607492284452) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 972878680487821348) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3457353) (lf 8560280133385698639910) (lf 13355786375)) (node (lf 25841409253391) (lf 927851487487967304) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713499443340) (lf 963869282075836468) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211047) (lf 14764728412) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892968591) (lf 3277173) (lf 891813888537444408) (lf 13892968591)) (node (lf 1499191) (lf 8043564121643404345360) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 7600977398250670227520) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130803) (lf 882780298319200264) (lf 16712130803) (lf 16712130803))) (node (node (lf 14564139169) (lf 837759151358033948) (lf 8117477227315245695044) (lf 14564139169)) (node (lf 516151) (lf 7527082315773431414812) (lf 516151) (lf 516151)) (node (lf 123709890977949) (lf 1008919572671791182) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056891) (lf 8560172032700990390284) (lf 1056891) (lf 1056891))) (node (node (lf 6510092321) (lf 1080962877555081268) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745223) (lf 8855274920576303972398) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 134155384815652) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 1098986069003108388) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13490004101) (lf 3277139) (lf 127554758180906) (lf 13490004101)) (node (lf 1974447) (lf 1080976073842098252) (lf 1974447) (lf 1974447)) (node (lf 8781650092016033906830) (lf 7527136373262611120182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 630578717038575624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422740499) (lf 3383707) (lf 8117540271112959230008) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 7527109330774125920272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987498056) (lf 8265105220901695832128) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113643749955258445950943288) (lf 8560181037701221892104) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698373275) (lf 981874339434151964) (lf 9003002007648207601732) (lf 14698373275)) (node (lf 1597507) (lf 7896044218846057807900) (lf 1597507) (lf 1597507)) (node (lf 53332555800609) (lf 9150593984532266614870) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056415) (lf 945832894810177548) (lf 2056415) (lf 2056415))) (node (node (lf 1368227) (lf 1008906383028650038) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 963865983540953134) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 1004413779524010034) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 1098997064119549988) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 801732000385220646) (lf 1204359)) (node (lf 7046750245) (lf 1080966176089964602) (lf 7046750245) (lf 7046750245)) (node (lf 129206509478091) (lf 8264979113515059462196) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080992019110461640) (lf 134155384815676) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 111062620389426) (lf 9887797105876965343236)) (node (lf 100617462112403) (lf 1008923975214694486) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972369477) (lf 7527136375461634375738) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880243) (lf 74774038741000) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175955) (lf 878301992559493136) (lf 945866977925742652) (lf 3691175955)) (node (lf 16711622837) (lf 7600977371862391160848) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 1080973869248577608) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360888) (lf 828739301008506892) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270351) (lf 95663149309998) (lf 990902975944425546) (lf 270351)) (node (lf 918844288368394372) (lf 7896125283639350624284) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925349) (lf 990896930509520904) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 882803388063301668) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 882796793678037030) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 981891934036115520) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132458688525) (lf 8855337974269622157364) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 990900776048754758) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3260781) (lf 101162318004280) (lf 3154255887)) (node (lf 64325524299827) (lf 6715317483540607893520) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151174) (lf 1008908577555513402) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712114405) (lf 801715504489578504) (lf 16712114405) (lf 16712114405))) (node (node (lf 1777815) (lf 1008895936393117712) (lf 1098997064119550012) (lf 1777815)) (node (lf 855786745484361882) (lf 9150666003643397701648) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 51133398294605) (lf 981896874993287244) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846315707) (lf 8560117989505461846028) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237135) (lf 878307492533633076) (lf 990907373990936658) (lf 1237135)) (node (lf 118210990497927) (lf 8855446047466539712540) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 107764957872164) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 1098979471933243428) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3195211) (lf 828755793951522858) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 1008916280780783688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1695823) (lf 1116991671688134708) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 15570108511) (lf 7449927759) (lf 7449927759))) (node (node (lf 10035172900632860393480) (lf 3375481) (lf 909828287046959160) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 7084360451406527102992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 8265060184905422045248) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880279) (lf 1044909887320457224) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 878307490923020316) (lf 120959433146436) (lf 3959660571)) (node (lf 1564855) (lf 8264952078723155656732) (lf 1564855) (lf 1564855)) (node (lf 15101304989) (lf 981902372551442516) (lf 15101304989) (lf 15101304989)) (node (lf 1007735) (lf 891789699281633292) (lf 1007735) (lf 1007735))) (node (node (lf 15100813469) (lf 864791194952532022) (lf 15100813469) (lf 15100813469)) (node (lf 48933166948361) (lf 864786791604420654) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 1004413778718703654) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 1044946171204288548) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885787659) (lf 3408215) (lf 7305739413381651562546) (lf 2885787659)) (node (lf 1974465) (lf 981897981551394894) (lf 1974465) (lf 1974465)) (node (lf 47834460741651) (lf 9150449851752004452406) (lf 47834460741651) (lf 47834460741651)) (node (lf 1657386792662171752) (lf 7231754255613330292744) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1466515) (lf 3506559) (lf 9003002001051137835064) (lf 1466515)) (node (lf 3825655861) (lf 9150422809263519252496) (lf 3825655861) (lf 3825655861)) (node (lf 136903762043081) (lf 8855419045659984740416) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643749955257345633878072) (lf 115457848393736) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51131384602653) (lf 1080953531236483100) (lf 115462009143366) (lf 51131384602653)) (node (lf 680003) (lf 7379562406379015110684) (lf 680003) (lf 680003)) (node (lf 12987084341976450695200) (lf 1004379691844468744) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 765703198936973348) (lf 2023615) (lf 2023615))) (node (node (lf 6778429477) (lf 1116992774085738550) (lf 6778429477) (lf 6778429477)) (node (lf 1044953874296258756) (lf 1116988373153251374) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66528037642341) (lf 122607895019576) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162411) (lf 1099005860212703268) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p37655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c1d2434386ba0d0a402c82d10094bfe0808498a5fb4bcc97b52fba5f6128c24e8fd0a5f73fb42548fcea5f305cc1a252f780aa085a97ac56f0ae2124a979c5f10bda1e1a978c2430681330e5db8cc3069233d2977c3870202125a976c73b068532ee6718ba7069232ea928c79924a10dd63ce8374a5d70e1c24b52e983c2056a973c12d05ed4b960fb85e904254b8e1ad81e306e9484605f83570cb61e449368683100f484440352e1817e098296fc1db0ac2462a1a2c35d06894b761ae873b0689462e0b581989ef719cc33785ba89eb12e427a4f6583e601fc120458d8f4a16327accf5922de0f6c8a54f5987c20f548c54f4f9e9e3d647aa84391ef53d667a78f65086e3d627b3c3e10b860e527b2c43d1e9f3d9c7b284431e9d4b6e3b987690e494b6609784d4a3fb0df431a91fd25a545d621f843b22e94b5e01d92d0a5ab0d7434b869b06814b4e0f9808304814b462e48396908b227c42252cf835a06dc0ad52cd8d121a1c3c34f179e1a3c5c2538eea9d0f110c2228e86a597228c47987d7030d1ef62f987bca5931de43ba820f04e14b1e275857ca58b0d6c3d481eb06e94b0e3d4858aa5831e743a852bf8cb60d6405f825ea57b15943c8857e8eab02d405580a50eaa016401752bb8b8e00d491f52b98b8e193a95bc5cb0c5e07cc03f8201047e48343f452b5a50e1e5c3c352af8f524aba959c7090e321e1a958c083047d20464768810a55f15b40f5858ca55b0784955c0cd01e54aa695491630b9a46e2954c5c70b92459224dc10b09350b7e1ab82dea54f00dc1c9806d0f831f0441f525d86a64972952c03707254a8e1c1805b01ae0f3210ac1f700c209ac10a52a185c61ef294fc08b08594a76417929b91ee201a94cc1b3038a03ca94bc5650afe061494ac8a3252723cc3eb5291825e056a947c6cf24b54a363c885650cb2119c945c6832513484443352878e6e1cd42dd52858c6e19da941c1f704294a06045842e8f7b07dc3de527fa4aa458c9389150a4ab495421d84391ee149568ca84471ec1411693d927f24aa10e4822821d1fb549fe826927d843a3fa293dcee51e0e10e477c527986b60dd293bc5d30e26187293ac7390ab61d42939c1610a3549c622084391ea149be32d8682a4db196c102826088e715cc06b8472a4d7022c21852699dca3c1c2238e80a4cf499c8b184451ee1499e22184491ea149967b691b1088e457a931c56503ae49742bf9261906e22a645588a8a4bf0d5c181925d83ae0db292dc357040a196c13081a705c1496609681e3062e056a92bc73102ca0cc292ad039043a3f32929c35d0e8649463328786a49f15bc1ae87450f0d4936352810b055d492e34a85bb0db21b1a921c59b2486193a924c16f005d1fae3f587c191de1f02923c2ef0f0d1c9e39d87868e471c9c3b58722917b48d43f647b38f6622f432552458f5a20f2921c8bb11da22ba100c1ef00720802920c62d0c9548fe0f7923d8592080291dc62f0c9548e61c9864f246f210491ac8dd117948ce16486b68f6b1ed446b86b6a4631b9c09c82f4a45f1824325522d83de080242ec85d11da20f2915c01d002a01ea914c14702760722913c5b50b420e9622883a4a44b1b9c09c84d4a44707440d5857d0fbe23dc45052218e021c2c3c3521f808e0e8290ec7390a61486e2b6858ca42f1c1c38b87868ca30e1490b464d8bd20ba402e82168b2319442c8864ca433052409e81c8a42f18fc04a842ea40b0e041fb83a281f703f407d81c888e719d423951cf8ae619d423b439f87020e7a3aac18b032202940e480fb239d1d4e3a987690ea9473e0fb80b7005e062c0c891cea3b707ec16891da801300240019204a42b15cc23951f5a3ce0722428c89f10a11ffe8fa87fea4271d9c34188f5242323dc463520f91da2172424c38107491eb63d68848a3e70e048f9520d91da1ffa905c0250235482600380030c5e08fa903c12f039121de3da8876909717741d847af8f5e212a902c62d082d480e1288f96a403218446e8874a3ff0e041d151fd882e47ee3dc8802a3f3193c8fbc85d23eb23b445d51f38bae0e92431c03500663c8a409c0ff02351ee63dc88629003204c46e8800a3e3040408d51ef81d247b645387cf919a1f3a8f5c133026e00ba8f4c135026200ba8f3c12b025200ba8f2c73902da14c28f1c0bf01cd1ef6030821686d70d4c1b547bb8cb61e442b380bf03aa15fc45088a70f7a1eec44587cf1196146c07284410d0147860468265049d477e16680ff055d2cbe184830d05fe31fa594cb2f1656139459451dda3ba127425490c6a3bb432425190eca3b703fc34d82aea3b306bc0db8198a1bf0764096815aa19f05a40b68430a187433c86f84472185433e220843b219d475e2239108a3a31dc43b7818d03260722849c1b103720662844c4af094643d27cdc3d307c20f7477a42bb9f360aec8444f4ba3a23d2c15b82c31f413d2e84582b91f813cce7998f2105823d2a15dc2bb1f960ae48494fab8ee21da412483449f373e6c16282b705863eaa8eaca6f23a711ec53650c18ee21da40b5834285770aec1638f9ca11343047cdd089057e0b247cd50899f7e0af484450c19f5a41f416090c0a3a342047d982bd2169473e02e81c89aeb35d427584e11ae535d66bc84dd1ae9472e02391caa39b011408d51cb889a0e928e4c1d706d1) (ReplayFast.packedGroup 6 0x1143aa52a78a824cca952c1f72605488e2b29222a4730de491c47bb8a761eea94bc6cd26614a3e275931ea4e70d7c973526783ee4bf2932c1d1252d498e1bc92a6a4bf0c1c947525183ee4d4291fc4eb264148ce0fb930ea3fb159c98551e38f1a4b1a8e4c5cf246545d61a992629ecf499c93249018ade4cd247fc567265923f6220917491f7111c96b48f9806e3d9a47bc73724a123d604191fc91e70d6497048ef86c24bc2476c56d258523961bc92d091bb0de495248d78c6a4ac2466c56724e5212e1bd884a9157173c91f489f8f2a497a1b6c35306d9097e1ac825e848307cc120423f83e608fa20dc37d0835224e0e991e28aff15942bf43ad86f60eb21d9c37b07650b861ab82e084c30d64130425b86b2096a20bc37d082d0b761ab82dc85b70d5c16d425d86b2097211ec1f304790a6e0fa829a853307d414c483b86a647221b4c35306d10d9e1a9836686cb0d4c1b2439386f20e4a1c8c37907210e5e1bc839689170dfc24543af86f60eba1d8c37b07610ed61bd83b4890f0dfc243448d86fe1232244c37f0911145e2b385168a37159c28d44658ad6119228ac5670a291f8641d87e0907320ec41c480f9076203a3fec83b0ff91f4e41d87d2835722ac0d547db91561f6a436c8ab10d9216645588928fa322ac3e8482d915621623f9c82d0fe51f1e41687c68023227c00847c5913e1f12465c8cd119521ae466886a90af233442b480b919a202a3fcc8cd0ff121ee472887a902b239440a488191ca220242ac8e510a92236479888c90f323cc43c482191e62082459c8f711651ede47b87b6911723dc445487d91ee21f2433c8f710cd207e47b881e902f23dc40b48c5918a235a44dc8c511352226462888890532314414489991ba2262430c8dd10c11f0e46e87c2910f23bc44348af91da22ba3d5c8ed0f5521c647688708ecf23f43b348f192021d9a45cc8f90ecd22de47f8766916b23ec3b348b391ea1d9a399c8f10e65178645c85e08b3722cc2cd48b19162166a457c8af0b351f9e45b859a8fcb22d42cd41ab8fca06aa3f1c7e303551f863f381aa8fbf1f840d547b78fbe06aa008c7b700211ec63d880108f571eac00847d78aca15fc45188f30fae4cda91ec1ef0b8e48f29b0c04910910cd61aa833486630d54198433386aa0cca28cc5670a3112fe2b484be898715a426144c18ad21302262c5690989118e2b5846288c315ac23044678ad6119a20ac37d082910661be841888270df4209457d8aca15f22bcc5650af115ee2b2857aa683075c9a0532b86ba4caa1d1c381074548762b7921c8b1b15b42c6437586b60dd297bc1f725ed0e961c083a4a5b315c496c530783f24c1a976c35d25d94b7e05692dea5ff0e1c97f535f863a4b8a950c5f325414d760ea92bca4bb1e5492e52d38c6a4b4a964c0d325914a7e1c2929e89371a9424d526b870a49aa9a5c5cb0401495e1aa9256a5030e149405227808e489a90fc381243d48162ea9204a3cb156c8f2427186c209c223bc57308ed472e1c291ca87430e041d0452d8ade14b21cec381073910ce1c28432885b0e14216442b870a10aa8efc1fb23bd11c62b9847088df15cc23744758ae611d2179c35f05e50bde1af82f685f30d7c17c4493870e124a1a0c35d06810cfe1ae833e842f07dc10b421383ee084a10cc1f7043147860fc91e0855707ec15542af83f60aba24ac387092908460fb821087970e0c1e544d98ae2136226bc57109ad13562b884d485e30d7c17842f586be0bd2159c1fb05650ab60fd82ac856307ec158424f83f2093a1e6c38307990f261c183c8878b0e0c1e243c787060f1a217c385085d10c61c2843089330e1c24c44d18ae21342269c57109a516262b685888a6b15bc29a45318ade14c2297c56f0a5d14ce2b78532a19f0e1486745878ada161a2c2c56d0b09162e2b6858aa6870e0c9a5533b86364d0a982c50126754bd61c392f48b7316e498252258ae24892926c1fb249948c61af92308c9b07dc326535b809247ca9acc0b901e508562f982148fef23943fb48839156220a40cc8e510314d5e46c86b4a6ab05340a88408a6a71ad41ca88d9908a23629a8c059268e4a0a9a7c5f10bd21c7a9a6c1e50a0e056a9a5c0610be60f329a4c1e1014603ac8fa534781a6033c017439586f20e529a2c5ab00464a0a9a1c35f0dba04b417a53418aca1e542be4fab82e63eaa99fd3250d154cf61a4933c892f0e1c24b533d8a8e4c3299dc12f26214ce60e78349266f057c0c3533582ea031c0e453318f1a15a4996847b1116223447b88f3114221fc99892c6a667057c2b4932d08f6222c44688f711e61f5443f818726630674261532f8f1a13ac2a393192597074496547dd90761f72986c1d726194cb60b2873108f61462995c73b06814ca627584e119ed16062b285808747010c1d153278bd21882992c6670cca16ea991c35f025a0bc2990c1d10a8e4c7e2b2878d258e4c7637a931b914a238e47288e2a63315940e885470af94c5e2f4861ca62b1dac3b9874a892f1a9424b53138f321d32988c5710dc60ef426b530f8ae21ef497b86e309ad125e08584969af315042a38d78a61b15943ca857d24c20daa985c16108f6145a984ca530692288a983c3850c7e16ea982c5ab0046085a981c25304c6084c10885a7003a093a980c56d0a0e07943cd8588874b)) (q (ReplayFast.packedGroup 6 0x4df463587952182313c3dd8c6d04ee50b45e7857f22ea02fc45088a725361f3c449822104b64afe11b82528f772bac60890c1189e4afc9d987bb1846502e0ec918aa7674df49cb8c6a8f772bac60890c1189e4afc9be8c6b0f76319c0b693b2a57f4df463585370ab64d7463388a125361eec611816b257e4b723ddd35d1142222c398816527de1eec28d8c5528aa2f3a860d37d18d615843a9845d08b2175c2058c5f0d8e1cd434d86990ea21dbc3cc90c123ca31b46118c670e62059429c851b26ba502644688a2a76707640cc504598222bac13f827318da2f3c82280b5189e4df43ce8c6b287e4b560ea8791285d491e18b92c4a08b09cc5e7827f18da30440ee8aeb26fa1e7463581d50f2250349ae8537263e50d46274c1195d62d8c0e68c11186a4ecc04b8251208a31b43cc8277179e02fca0787c90f961f3c4339293114e491c63593a90a6e15742aa9417189e319c61194290e764b749958c550e9a06e434d8669242a1b1c2cf926aa48f1e54a05857ea08b4ecc1288c11186a2d8c3c9945f25aa313ca098c6b0f365024822875122561cec1a48c22a08b313c5b1879b281215b41b0809715d607342aa8c6702c251841a48c230e764b74995874d02de05cc34d82af016e1b1c01f80470b3e49ac822826b248d51861b5945d8312516e3ed8836a5ab30449d9825128be30d45b180b3014e4b5463593af8f364eba96ac793012e2bac0e689db13b251743a9945b0692308c39d92dd26564b543a881b902de0abc3b6945104e1516e57581cd27b24cc4060853d28b63152a2ec09715d614dc227935d08e6229c62a87cf282b030407253b3982230d45758b63039a4ecc627809d1e8e0d246119463179e02fca0787c90f9e4a6c41a8253046e097c12d8f230eb6086c1b6541395d62d8c04e8c11186a07343ca94150a9231b4a09857ea767304461a8aeb16c60734a2e8c6b27660d24611946128c7090c1295461982230d45b18aeb039a517463593b30692308c39d8795086a2f3c05f945f18da1e64a0587510afe45d42ac88a1114e319c94d888b0f9e0584449822111e6096c3b0866311ea146aa2fc679050951763cd855d0ea611743a885d70e6a1b1aa2dd3a718cd30465758b63039a09fc1398c6d179e0d6405f879d28b631ac96281eb0b161574627809d01ca1f2494d926d062e3042a2dcaeb039a1e44a06940b26b951663d49336a8af4fd41ca537d8f364df2a2ac40b08e5514e09784d8a8a3082ca27c2a5005d51362af9092a81314dc2a19408a897090c96e544982ce05a4017531f8a6e14ec98f54478d324bba3f1c7cf0fc551164468868a88718240359366a88305ac96e543f8a7649d4633543d8bae1b1aa1dc3a708cd50e60b287310f7550de3b587730ea150d605a918b03321d440b494338e6e50c61278252a85f50349ae542d8a76319c3cc9274a3eb30d43ca89db13b214dc0c781950afe229c3e780e5281e02e40608bcf18aa0d842b991f4a8571b7c3c35429881a509e3318464a84b1a7c3c354238cc6097aa10c837115216023dcc7b90fc9507e01d80a0a83b18f4127531fa63e0662a0dc7390aaa1d42a0cc7e92459505e0af83490311504e4538277282550562a4809d039a1e449ae88a70f9e03940d29264a8272f3c3e7940ea823229442a83e6a81f02fc072540d914e232c3e788a1253602fc32d926f11e60894073540b8a6e14f4a04c7510e72319a95fc243046e4afc5e754078f4a162aa02c38b22a1500e2eb91fea40f15c4903540190ae229a9e8c11327a14ffe27e9290a7fb075c99853fba6fe1a029fcc047073d4f5e3c993d6a7ef1e6c2ae9380a7eb1fcc42353f3a3da16029f8d29b0f914fbe398840d0a354fb61238640a7d747a417b53e9818a119a9f3c7450a694f9605480a3005d4f8e36a812709894f8609682f4a72319649c853df8182119c1ed8682a7bb02fc9ec53db808a02da9ecc36b273203929ebd39f11a21a029eac1650e620cca9e9c1650a354f46086802ea79f0a9417853cd8172033412f866318a94f2e2f493c980aa4a0a9e3c5e925054f163d29336a78705b429953c1834a4efe32c8464a77b01ac07353bb8be60f2a9dcc1b901e54ede0f28586a76b08ac78353b3a7164cc29d8c41d0a654ebe2ae93a8a75b172c9a593ab917a193a9d4c1e50b154e9e20e8472a74b0e9c20053a3876e11c2342c77b09ad19fe342875b0cfd4e860e8857ea73f073c9cec79306d54e6e3b08332a7331f4441b53978a8a317a9bec55f26f94e563ca836aa7274a540c453318f2a4cc29c8c0c108c94e3e2e98620a71b232c341538b8a8e317a9c4c0af08b94e1e0c492950afd4e1639c8532a70719641d4846691a320e4468538183d2162a9bfd3710b014df60ef858aa6f74a242335379a61e01ea9bbc47b0a314dd632c8682a6e715fc9b8c8a9119d4dbe43387c8a6db1824937536b8cc6098297bc5e925ed4da63fe88d0a6cf039c9b2d2fd0d054d8e43b8842a6a706fc0ad5351a6ba4d268f680e6a66f141c99ac1e524354cce0ef921aa6630dac41b88a90afd4cb642287e4a64322cc450531f82da319a987c05100a60722985c0110fc947be8f7935ca607039434092fd8fa62342978c66908e94b9e2e69352a5c319a434552d7876e135a968c0c101cd4b1e08586a505614b0e009801f02354ac605493488eab) (q (ReplayFast.packedGroup 6 0x36bc22388dd107a211c3f9934b051e0844109801d0b4e176c12788af0c5e37b214ace711c820f54026803d06be0d842cd8e4b04260d741b085a70bb60a546f68089049d166e7388783038a0d7c1b082130b4e11d49404297852e369c2cd94bb1b15166e2cd94bb1b49166e2cd8d8f2a0a212c3178d829097166c6c78db30d26212a6c7d4bb1b21212e01e8e7106be0d8410882132976212c00e85a71b1e36643d6843107a620f428e83930886367a6d9c59b06f237040fa88b10f5e212e738835f06c2084410994bb009600742d38d8f1b2210bc1e9845f1095166e01e83791b8207d421c862d1b660a3c3f2859b108a48d491783929b8339c41af83610bb6177410c80551b1d36ce21c803d1ce248b43f8884507260f4ca5d8d8e851f0d741af828f051a31c26c1d4bb1b05369e14b94bb1b010a5e0fa8e7106ba0d7c1b0822b0422084c6df8dc11baa012c00e85a70b52176c1bc803707c2093c6d9862f052a3714217845f10961eb43d7883d116223743498da71b990a56317837903ea0d741af843901060e4c41e88af0f560a5c14a8c709b4f0d7c1b08443088e37446d3851d01161264218801f0b4e0862a82c35d06c2540e31f8095049d39d66f0835f06c239d42ce8212aa0353e46f054ff8c6a105aa7ec017109153ee2d3842e9ceb37841af83611092004c1084e7186be0d84737c5f300c20862707ce0f1cea39c43778e6e9ceb1bcc3788e749c1f383c70986ed1c2953e61af836125c953de1f783a2a9eb007405b54c3872e530c423545ba8b6061aa79c5d526c153c62ee83aca9df147493554ed80ae0f2aa75c0830c6a1062a74c0810141539e2eb83a4a9cb1fbc46286b2a9c70fdca70c5d50739537e08586a505650e861fd8043074153762ea83f7243d536e2ea94d9808e2122902c0492409535e91a8648a9ab000c002824110020a6a478c80f11e1534e1938f658c5e3d92a68c1972399533e1ed85dd076701341d954cd8bae0e8aa65c4c725dd532626383f1298f179c1e554c58d2603e424554bf8bae0fe41d148db87f652fa35ac6b511b6530e3f9922ca9830c0c61554bf8baa0e8aa5ec69925fd52ee1af83612973015410854b78cb61a02a5ac79327b3074c9ec54b389221362a12c6a328490c06367828906020b72a58c09d039a0622a57c7a5270152b636684e70de952ae2fb938b0809509e0629426a953023c0428456a8d3075406094690b01529e05681db033152960bb87450a61528e06380c9005d52863d081dea93f01d4037802e95d71e6c575549da7320db2a4dc55d293523b60f588eca9371e6c3a854998dca0be2a4bc53b081a46420efc1df0b1152560f4921aa9271e54a47549183aa5052a47c1d50b01523636a812705c1522e3f987e6a91317441ca51e9a3d200bc14f82f4a7274e4c2be53758c0e4dd2a43c13909b1521636686f8a33f3d3c47e9157088e467aa41c109020a0722a40c60907cd51fe1ae816b039151f60b58344a8f719d406b8474a85b049ca165479856a515415d482186662084418539583ae4e52a3bc73127a551d60b592eca8e71a6c363462582c215040c346238c4616743125471839a1e442a3942ea8df47b4072546d82d6512aa35c24306891f8e3f180e4a8d31194a33c86b114d51961449256a8bf0a24198545581fe0aaaa27c13909ad513609784d6a87f0e1c1c2852ea85b1b5416f5413884a05d4299531f883a4c7a9e6c2b105e94ec60b881c8a71701940735359a6de039a98fc7690eda492629981b924293f263ed882498db080c4794c6b825e4b5a633c1610a31318e0dc85328f73119c23285dd0f72106262fc3a707cd31561018232989f1f1c42348038022200a038d093033201c40794c418ef21d4261ac1df280d01c602080712891308e3a18bcf84960d125b1c041261e00ba4edc043073d276639c93b08f771e949d4449ba06a08747e4425da53609720b3c7bb0936076c4ed89d9015609f413a8281186a2f3c6368b6326fa31ac0eb93590a6e4c7c0cc8c4f0082059c0b49389005e1d4c2eb807123fd2d8e3dd828118da09d45e7827d186a126c05581db01e6424c29b8b6318d6075c9ac4b638f76126c05581db289a03ca24dd38b189e2d8c3dd89db282609f41408c3518da0d243c98c2318aa025c054825101e24b74995815d02ee319c2a1926518d61e6c90d933709fa31041cf8c630936317c1c5847b22b53156a098b630f7609f461a834918461cec1ae828118da09d45e7938b189e276c4ec942d18d615b40f4879b0b16486c2aa8c6718aa03b403a814300de07240b9924898ab1eec07992ab017206e462a8345285208dc437880f279950b60e7854926b1504e9c58c4f16c61eec13e8275050230d45e78c6d039e1e4c9ce8835119649bc3048c41276631ac2a49330a7671e6c99b53978b3e16bc363538b96c61eec9fb8c6b03a202bc13e8275050230d45e78c6d27164d6632d87950f7615fc8ba88a1114e4a6c465926f03c218241118c4104c201e49ac51f58492513a860c881114941167828e97043e3aaa608c5d30d8d2bae2ae858a8f772bac6089045186a074c3dd8097016a313c9be8c6b0f2a43046368277285a2f3c2bf91ed281d43063dd8aeb1822411461a81d30162025c052937d18d647d405a8c4f272e1e540e9917523de089c7f247bb95d6411461a81d31822) (ReplayFast.packedGroup 6 0x33497851e58f3a4d7a2b7c56f23c9565601e8392ab2701fcac8c62f047d563e28e8430ab1b16dc2da91eb005e0efc26b558b81f6046a038c1db00e1562602085d707de47faa27c6e7289d561e2e9871107fa4c9aac2c5e30bca1e1aac1c69b059e1b1a0abc5e902ad0e862ea83a0a43f175490f55818d9e0b7aabfc2432a2d55f62bf946708cd55ee0b68530aaf316ac2d1861aaaef017c1e355758c6e10caab9c5eb079155c602d81c8a53b0d9494e88f2aadf55bcab8956b07b64582ab8d5691dc955beab795691dc555beab59148aadb0f4c7ec556b87c20f548c155699e0a0f4c7794e13851e087c10d8e12aacf509415855658ae603340e455638a7a15f2727c4e51c9d558644c8874a2475584221843922455586888843d2211557e74c8ec5057a3b72aaecc03017e2cf2aadc34706922d7aaacc34706922d6a165c2890595555e31f80950ac2156c21853df8cb2030441b88350fa221b446593df01cd555633685baaaa702fca37935ca2eb1e548ba555181821964233554f83d61ea42c4554d8126149421854c3807a530a9d8c7970e3924060f08901293e15bc9d8554b8e760a741a181b705e1551e0ee9278a9fb19646d8541789ba23fca04857aa5eb07440c451ef839e505a727c78d2909391624a85a129f9357e6af954a9c674bd47274d5f9c664bd4aa38de529ce47bc72c8d5f1c9e14447224d5f9c9e15c42b784b9093a357aaa3d5471ca938ce2fb951f2a8e37941d383ff1bca38cc0a6954caa8712e4a624e338efa17dc3b787251c6639542b88e090de6550c693554d9b9608ac6cb554b8bee35faaa4c87d11bd551e0a88e090452372aa60d4c1181555160008394aa8712e47275541804a10ca6eec5710ae63772a95c2e30645379671e85730ae24d0c6f253ab807e03bc03d4ddb85c60abc00f95009b4f01246d34d7f9bb635fa6f9d3ab05720b0c6f953ab9bfe0af46f852a5829e100a94fc04723fd47be2b78573089a4a7a732c5dd248538ce1eb83d31c6538660ea91ee9bb7376ca958ddf812e094a6edcddb1cca3914220862d2a8239842df93ab1b9639a491e8e1c9bb738647328e610b7e391431684412756372c7308e651c8a18b42208ddf012e376c22b4ddf8b7e15b42b7856302f6377c461864e9bb739949a582b51cc2087c114822b012e01249ad8d970ac21ddc0e181bd0efa046c0a680ff1bb60d0c17a92a4aa8300e46e54e038d9e22ca6efc0390f8e1fcc0508e03010208a410f8ddeaa7f10ec1ee8392aa13075c3ca836d24c24d02627cc4f072535ae6b58d6f0a7a2eda9f9cb990a7a34c2724d51f1c9d391e06081d51c434fcc0734ddd9bba4d0c7104e2faa3e38ba70cce190eee1dbc3a74e2581fe0ac270cce191cb2389497a87771c8e392472784a32a11392621f92f5012e1ddc2b681b5037a15bc71785112a1235342a381991741391e04b84549c4b4bd404b8e471c92389422284a308aa15b40da81bd0ade34fc6a0853d03322e72a9ec2251b2d386604b845926b5380e2e282009bef1a6c07f82d10561377e70c82bd1bbe380c6fb953b85c6476aa9cc6f511c622d2a9bc04f0bbe0ec2a9ac7b110c25352a99d31b0df91f7e44087de883310e4316887510ee2184421841900062392a98c62d087a1444209552f8ae215cca9747b58f6a210aa97c05707de0f1aa96c43b072d54ae2b785732a53025431f8432aa4f1a6c1585525803a10caa91c445072d508e0629422aa4307446d5857e907f13cc443883eaa371e4c32c81d3271b36a41b64db18f224d746d5d3710d051f0e3e187b09b534e3441a4d7f9b62546c6d58da9045605346bf551f8ae215bca8e52f58d324bd2a8ec1010929546e1148da8aa33015c1e353338f364ccaa8bc74502ee0d129ddc0612775545698d86f8aa271e7c39247278f321c9a9dcc1ad277154462f383c8aa1f1e7c38e950d8ef61a2aa84c4790a6e5422a85c7390a5954262968511087e34faa83c63f0861055e1319282828b055c0a281c8a9ab020431694d4aa0b18b420b550185c6085aa77c73b0e9953562208416a90f04bc2695473888e0e4aa30c7730ed648be362874ca3f31b9ca434e75810218b422091f9082d39ce1248173067d081e07c82bd0536081c9164e7185a251ca725c6991c83147497f4e358f2a15fa104c5d1007a48b2103c8110fd107c60f8820704124c2a6f6c1cf28c1378621c862d0c9d003e007829a9bab20e44754851889e53ba415c851105537463c7836c9b9b0d741af835b18e32da463b834918e137162d485a10c41370600b8025016d36fe10d8e049b6713141d384749b5f0a0430f4d9f86c20d6c14248bd917a192a147c28f1b3e1e0c3b895010d160d841ad8da49b4f101c8ff4da5815e0a126d0c32729a9367e6f0950129761e0c3b8836106b64a646ccc68b0509364634c92ea851f3784a7c828e9b1f16bc12747c18f820e526c5c8510fc90a3e73a828f1b1617142e18dbe9b1738d42e88dd2851f39d41478de09b07360c16a4d8581f21eaa6c1c35d06be212e07f82b28bb752dc40388f28b370c0c64b42978a3a124a14ac35d06be0d842cd8210851f0d741af8361051e397414a82970b37007c15985a904250a5e1af836104210a561af83611b6a084402a822b1b090a3e738835d06be0d840fa82971c6a39046e98e7306f252ec6d083d5052a)))) (q (q (ReplayFast.packedGroup 6 0x5b1e1a48a1cad8b1b142ec56c38c7219dab60c7750eda1d3491786bd22295afe3c88daaac4f5994b134da98f2636a49cf56bd8a024a42b5dc53d1a7d589e0f0962701e55ae62758b9cad6f057c6f655f78f06481c29095f6ad2f1e3cb4b836cad6b57743028daaad671814341561d8eea1db4b0e56b18f260db2b57c6cf05b95ab63c98680ad57576c9b8d3710cfd5aa6a10925ca7f71e449fd56a783ae1e542c0926127295a963b6877b2d471b0438f56a18d821c82b4fc8d127395a760d781bf01e55a6e36684be9f930e0c1c08400902b02bc22b46258696495c7e486248597205416556998f1a1394ac68e4eaccf0abc2da91e6a70f1e0c3c08639049e599c04681c8a2b3068c1984f4f83aa4e1a47ecf4f233e23f4224844522b14e1e04e8549270d5a5e6ea86faad2b10347b05693a58e47e2b48c7750eda15843a85311a62216ea5f9c0c1017e2fcab47c80b10355a3601f80b6ad1714fcb06545d82c25172b44cdd529095a1e87386ed21d51bbe87191ad0dde46a2b42c1d70b015a0e070857eac9f1dd4b27922f264954ce3c686cd09ca54ca635c50118d55a060858498acff568c163967da2ca461c1ea8f08ac670a74b198342acf71b3c18295b48bbf013c2ef56218d625882b3cc1d52b79567e3c7959eacef06b42c556758786018ab39d15d235610e48c756718032009c05b566f8776018aa7ac01329e959b63179238abef1dd43bd95f6a52b057c94a566b869632a264ec34b193959a635e82a105a9599e0489658a80350041f356658b5a16cc33b43698f1e0da22d8c3830b61598e85282bd1fd559867e0908b058244c22d8c3850b62597e0668470984330846198ca706962e32b2ec78d0f1e340ab2dc53d1a0156d63c795b4acb318e412751819e0245741ea9180acaf14f42a38d1aacab150467e56539e0245741f091a8aaab174caaa56518bd60f12b11c59d2c45593e35e93128dff582437f564d803a093ab1dc78f0f2634ca666cccd2c76139c2708ccaac47167c33b545d839e0d34a2e9622984359345b08349184159361a6834716f516c62d585b0ac9718dc2175649944e25841a689c0ac8f021c04281c8ac8b016c1e44f9b8d9a0ea47cd84c4ac870a24a1656418806102428083ccab4f55acad3563fa6e2576ab1ec501289958ee66a84df19e9333667d8ccd09da33b2b1cc10f005d57ce27595f2ac6f13940939222ac6b0a749769633836e0bd2990c5652642558a911c53d02c2488ab18c34d0c4958be102948cac570ea4b158580ac5b178c30f562ba8ce4fa2b14c0210791589e08781172945589607f94d0ac47073c1a68368ac030c4cb00562191c61beab0fd5170ac5575e18595d69eab02747aa561d8abe1d42b0dc5a90b5e19dab06c56b27de1cc4b06561985ea0bcc09a92828b6316c433b561782be0d2c0c356158a0a5252b09c16b053a0d0ab08c1f703f60bcab07d31b0df5583644688b8ac17178c30e55558bc6186a88ac6712aa93d268928f49222958261c3838309a1581e0fd83870d4a16eab02c38908ad580e1829596a5d304b418d92e8ac030a849f047598e62059428c46ffa3d6135a37dc6ff0eb21beaaffc4ed19e157f606c81c8abf7074456055f38f1a1ac42a295f28a6715642995295a52a15eaaf0c4d72bc21342afcd1a922ba0f4c8c05445a7de5114a1455f78a6a06dc26c55f5a1ce434c1e990c4abe754542bc55f18c160fa29e1c55b27851f0e3e180a0abdf1e342c055ed853a48c2af5c13905f157a60f58aeaabcf049c26152cba59615fa94ad29525e957967408f6f07c23d428abc53f081a455aaf1c4f9289d578609984989eab0e2c2a58f54abbf0a7497655dd8f221602aedc7910af157662aa853285c320641704f9b834e119a7accf591f35573e74b8fcd07c23f9a861c03d072d3d06ae78f069e73430c7a08f3708723ce2aebc34d2b35177e2ef83b4abab05dc0b78498aba704e417b55d189f61c92a6bd4d70fd9573e8b1918587aa4612070d1ed01c15736144908aab97431476683d521a5572640b82e0ab8f1c6c311522f8eea1db4917400180020e4aae2c30718f9570e02e8216ab830c8431155bfa58e0be2adec78d2b3156ee2ac874aab733f8c7e683df1d2d56de0309282ab6b56cc1b455a39d2e568c7e655b39baa1bf27cdcf111f363ba2ad8c7bd080156be21c88dcab5b48dc47255ab87a23f62ad4c44108c9569e0ac814109ad569627e944cab470f547ec5401a8021602ad0c85711cd567e0eb9598ab3b03fc157559ba682498441d53218e624c82accc4ef2a6754cc2c055978d9e1bf2acac3f500ae5442ac6d31b0b0142ae47188c88cfb229c465867c9e8b0c9c8554f439e8a10e47a14f4988763d22ab5c057079154062d0859d05c6540400f82b28eab07dc3aa42078d26081aa28c1fb28a148e62e49238aa7f1b7cac6529d83a64a72a0bc539282d52ee01d953e8bb7196c2ed53dd83a64f7294bc4e5252d499ea5d9266aad355acab4556383a2558aaa9c1d52aa5530e2e894c2aa5b00eca96472786ba1c9aa91c03b2a4537862e48de0a8530314a1453ef82ca4fbaa07c1d3281d4cc60ea9330a3fb15048fe51e38aca478a936c35924d952ce2e89594a9371b7ca5953ff8e76526a4ecc55913b14d7e0f293fe91f70de447d48f986f223e246bc1f311ad20ee3ca883aa5e3) (q (ReplayFast.packedGroup 6 0x196cb59572583a60daa636d29b18d95c7e0e9879327be0daa130c65b04c2201cb59c78b2d6523c62b583590cc623c41304f9b8cb21e2c30286831192233c4408f9aae37527407256ff83a65a5a7cdc86d1f355b4634c8492ad6b181437e56298b5a58a2b52c4df1535599e03d805100ae11d2adfc1fb025204b4b3355b3878a0f2c02d9214aa8f015c03d5421861e5b42971d5b306d94566024839e967318ec2154b37863a551a40dc833105e206440f915905bd072e39c81cb16161da4971873903962c2c40d832116712bbe3ba87690d15206e577881a95f7183c30a928695df1ce40e5827f1615206e39c81cb1616206c59b4ae58f165ad256bc139289e4894adb95be90371e2c39c8ad70cb61cec57d83550e5247945728b35062e2bbc10286cf0602206c40c880b116a06a49364b3583c60dd258bc6c10ea5072e0e5836305092b2e3c781d724ba13bca1041cb8e7224ec49e87750ed21a2c2fb95f516720c3cb5292870c1e2c5c56587530d4e5bfcb4b81cb03ae162c59a56ff89b613bc2c28b3495971ce43ba87690d1624ec49e95f516721e3c187873b15962beab52c739127a24ec3ba87690d1657d459c878f061e1cec57d85d30ea62b2e29b96a515965bbe1a483672d8320dc3ed9338ad4b14dc9be9175166957d6309860d250d548600e8430a84f04b417c5267a846509c436880ca45f357c7304d2783ca14243d0921a992f179c1fa861e97131e44a90478187065c6a137c26f2dd116c62a3853917110856304867e83cf1dd43c0876d0ef65bfcb77821503ce01bc9178d232d4a0e8c693971f24ce09d414094950b625b04ab9944d2e4657d464b8d232e395c8e6458d1921c55c861a4912ca977170ca5d52978a724a5a97cc24925f159763c5965cabb31ce4aec53e98cc64fa2b0ac7a12c2958063709600a7871ce49e155d38dce574aadbc5f32b6d526e099949aa86b1584a1a4d27829e0852691c7750eda178cb6b874c9a3334646918d3109ba349ab8fc7750eda1dec9f082d10e99325e6668f8d06060c3c2748c96991f323cb8f8ce2991f0c0c1878c8eae3f0c1c63b56d78d8a5b5ab5fd6bf2bb9322e6458307061e31d2814d0f91f6e087c8144c8b99160c0c66a571dae3a08a41118f8aae3b3fd410d9054ae3717ac2dd5719a1ce409c10f8fb2ae2f43a479d844721895c563c6857cae27191c91b8390ae2312b47ef570fa096086c7f3502da05a087c7df570d888a3cea691cd1909d6348a68ccd1d1a42139468c56c1842a5b04077970b83f2094ab84c2332e0f1fdc4194cb999c232e41a48ba4ae0b2a8c556847b15315c0e31b842aae03087c7b756ff829a0852b7ed6f722920f5c8b056fb81220cdc0838178adf33f8c824821f23515bde1e883dd23055bd67b5918f0876457233bc5e30ced5bce94d926cade30edca2756ef80f20852b76ccf1170a14f467756eb895612a48b256e980aa5b8a44cc54d11322102b72c5430a92359ab13cbd317be0d245a353739f9a4ab681c821f22c108561408214a0af5b947c6c303061e326265bc349196d3a6e74d8f8d0456087482b45ed8bda084a639d0231d9208747d64b6d96da0d24639527d8f224dcc3404215842a09d493e4f139e265ac293ec5b1255a589a78cc29d265519f63c8867d0afd3ace7888ead043e3a62758d04d24fa3c1a74fce9f20b23ff410e8f189d3f3ac474f821f1d653ac61158eb0adcf3c4c9ce4f379cf60f8479b56e59a0a0c1c63d56ad895e0e5aa7fc60b0c1235c2789c8d12d593c3e04194fe9d5f12bc2518f0e9d373abc74d821f1e255996792821d1e59079e0f38374a8af089c10e902ca7eb08847c84e799cf2087c74252859e4a089478e4f8d9ff208947c64fdf8412174401e94569f0f127c7f8421585020852769cfdf044a3e1a758cf8f044a3ff210ac215245e3a74360960b05a63a22753c20927ea52ca10ad22f1d3a1b04b0580a9015e212410a92849d3b1dd43b6874c8fd700d403687eb24593a26b328ea71d3a3a241118e8e9d4f3a9c114821b1d613a9e7538ed2842b085420156e38bda4a0ab70cfe908723f6a753c21f1d4d5b7e2ac8178adbb1a4435b4e939faa3e141128e929d473af410f8ea2adb71a3c35b56d9adb23b7c748821f1d515b66b6c8fc7044a3e0ab6cc21d045640cab6bc6c10c415b4e27384ed15155b463039696abef13a46614d2389c2348a942c0af25095556a29850ca50b0a043ba876d250a028c05582750e9a1d442d886c12aaa158cb6896c12c9657dab5bc3492d6d57de05180a901e203acb6995f705a646f2b6acf0104563f8aafbd5f70a195b4e10a9044ada307dc82256cf9e023f8c10e9048a5633aac958528584ea4a12b32d665045a08848255665a1ce08948134eabac3a3aac74b561d8442089c7c452b1a04e3ecc10e8ecca50b1db4078858b0aaa5254b0e80eb0f061dd43c085b104a2028c3a684fd2d9e5b44b3292b105a203ec94256d18cda49acb2f56cf8bd659441e580212d8141168e290449d57086c7555285a65605e2806c60b0c12354a7cccf99044a08ac7bf4f999f32087480651c5a38a08941158f88a38b3f9c10e904aa38711a494251bda3ce056a8bdc49f095a3c3a8b8d1bd22e245ec250916aa37b46f424f84ad238546f68e284a723795b3634786b2ad031a94b4056cb88d2115ab64c30522e9) (ReplayFast.packedGroup 6 0x22c2085c10b244961be21c90dab0db4b1c0b99228a43b156490e413382666172c35c699093161a6046808f0c81619e3bd876d0e49619635c86bf0b755cbe0ec972e819f0d8406780930391618e3ce94eeb0c3431c25090d0b02360447b7585f879a169c219585d8db6135204fc081013d616e66f84eb19b1124606680c7085d0ef61c183bd0266135424885ba8b0b1e6c2ae8584b0b3463c21d8f6a801f0c9c0078240b0af04bc36d850309a961561218270a8130584a0453838182138c9c194672ea5614e0e8853d0afd61462f49806b09f3f041138edab09b0c1c6035411a8225772be9c7972fa55206aee88a510aa5202af7c1d52bdd612e9dd947ab00f04b4ae155eb8dce57aaa67c51d2d0122c6c03934283e701342ee837f006616fc0f9807f0c5e22c43f287af002211fca6758498c76148c21858478c265da2c22c3432a05610ebbd84989673148c59c58418a4a06342b1583f84563b0ac1ec6993077147424c575b8dba5d6ac1cc4e10df960de2a39174a7334e640715835853a4ceab5ac6cd09ce5ad2c19c349273d1ffe32787ff25a55a4eb499230a813074429e92bd281214621cec5d7079e0e7221fc081030210fc0505523895e548aa69d4d3057a48343f4934aa85715c4a154891a84a0aca435c40d0e6205949f7982b1122067c4358464b06309a4941579d80825e72071c0e3033e03a2ba3c78b106620d447188cb2e8e1bf2c17c0c1296960b629d840d30554d6606093592aa160ae2bf94090a3520861a4939f02be2082b1bc78d2c6d60a611082250df9609e26d92aeb04b1cec9605371a6e24d72c11c30f24b9608610280bf0cb623cc9f880e6b03f196cc0ec7911b565d4ac0dc5a70b5e0ac4b0c5813b0263dcac0cc3f913b5605e5178a2b005d60563038232b027459422391b8b023458422391b4b01f111c7f4580d8b4e167c30e580b8b56168c30e58098b5a169430e572d83f25cb2c03d2250f796016a2795b72ba5600e36e82f4b0031b7493957ff86ba0d7c16682aaaffb1c449c755c98082562c0c69228ab3313bc3c6860b060e0814acb959911be0674ae457db8d825f6abfdc62f0c9d5fe646d8e609047113402380b685970b2c4115261aea64984b584c678a82319a43fc88d10fd5fde1b086730f0d4e4e0e89392afeb179c1e257f38f364ea2bf8c50125b15f762ac941282eb05d4bee57b1807e5ec2be7d7cf08e91a5e34b86992af55fbe0bb874506855fb641c836aafd7179ca7652d78db613fc96b57c187fe5f0420357e99baa1bdabf3c5d7073949ae227926aafcb1a6496c57578eda1dacbab57e386420a12bf0c76d08dd5f7e1db8c6b0ef611babeec171005d5f6e3cb831f0e415f66310868aafaf07942c65745ae8a16ea99ac79b26695f5604e8decafa719a4afa8786afa311bc238877b2f9f06fc26c57cd837214d2b3bc7390a69318e23784710eea318a9f3c17727cd57663cd85552cee576239ec73d0e8216eabe5c7390e9d5f2602491feaf8f179436f85baaf8b098cadb57b78ad6159cbdb57c38f421612be0c0431091356e3768d5a91ab00ecbd0885d072518d644388d4883700e445540838ad6159c041863508355efe3cd9494af3f104cbcf854caf7b1e7cbddc6db0e395ee62359644af6f21343d68861107a10540018392af6b13e495757a18ad6159cbd042998d220b0414c454d8ace15942a657b38ace15a43478486aac3159c2b4868f094a5eccab08486af67159c2b284a50a995ec6045802eaf5f021c91457ad803e4baabd5c5670ad2129c34788e526c6121abd4c7ad075d5e9e444884eaf4b02140459214882715ac2b3862d082553c62b5856929e15e8e02183fb00f55e860408414af3f483c44b579d820200ba988c38107324c42bcdc5e729da188436d92d8a5c31e949705799809a0ebabcbc69309195e562b08752af27148424c84950dbe5132bc8c6590a8e2e22ba0c5032e814306aee90c109895e3e2e3864891db1554476578d8d721afc88a578b86be1b743c357898f265cf2a83c0952a0d5e160309784af0f184c30685ba8b171e94334858b036211d2bc2c5f307915e0e37184d6af03169c2cf8620aeff509415646b58b9e1ad2bbec16129615dee350869d0f0d5de636f87870d421362bbbc4a51f9d5dd62538feeaee717a410b46258512189234ac6970d2a1e1ab44c1d30f1e5a241b657718c321a2a9dec1d327794dae062936aaedf198c10288f2aedb07943cd923109fa48942c485552d015dae949883106c95aa60eb96a8aed31b6436b85baaecf0e9ca3d57658f2e078c1909278aec71964340549d83a65272bb0d0ab2d65432687690fb094e4322bafc1d301821e4c32c9366aebb0c7c311575b863649cabacc53722e95d5e1db92d7037e11d2baac6192a255276a4e80e685170a2c16f574f8c225d3aaf0c7390e6a1dcc27f93b10d7e57841de9286aea71e44a475751885211daba7c617250d5d363cb874aae970edca3d48078c0e1e2c05f926f100e49b2ba4c78b291e229445388e311961bd4ba3c7630d055d160138430ae871ae49d857418db6135ab9fc7a10a0a1612b9ec65b017e510ab9dc0472e7317548ff5737878a5944b9ac5ef0f0d5cceac2861a9f37139c7cd57318f4214242c4572f822604341b09347039205a49e8572d83ee09c2b95c2b105755ca602d83c6ae4f))) (q (ReplayFast.packedGroup 6 0xdc01e8e9894771724ad74a3785824b9a519c385070e10dc2519198932f196c32c899721fa2992517c65b0cb22a2487e89b2944f49141ca4a038b92192c91b88dc93c31dcc3b48720937f1e5cb5049938ee61d324afc07b2add24ae0ed8029003651d4adf947e896314eca2242d9896224ac1c08383070a597c5198a03145e0b644af93c3147e1034b98915085b3280c51789bf148e12c41c1892b070a597c519852d1326031433198ad0aca0d642da802d00460e042d5838703a215242bd88a110ce119ca1483a9147e28ec9f395d923f20acc51b815d043227841c587b720720b6484b4a03937e291c258838312560e14b2f8a330a5a264c0628663315a15941ac838710d2294c0568a3f12be14f40e8857b1142219c3db8467023a0ea451d91f909b2278436d9608896326fc523892b005a008c014801b144e12f42589817015a257c0e88a0331a9294e4348a3f125605740b0895f0ac2529a501c023003600b40148a27125612f4258981710d228fc2968993146603144df8a4701b60d641c085ab00f259047e485f709b6142c51b8a5331661e3423d92970a72280c94792df12be488c1c08387024a46942e38eff24c6456a434c559316912f61c183852cbd12c64df8a470aca14b44c98359070e28cc33180c510d228fc2b798b52bb2257c29b8a3702ba0744933857b114a2284451887b10ce1edc949846708ca4dbc51d84bd030a10ec2585267abb206dc51b89bf148e0e0c1c384db09ba5a52434c9bf1466291c29689930a761034a14944510d2219c501888d11424fdc4af9441046e499a9fbc8cd0eae614a4dfc92b0f3626fc5138507292926fec678a3f12564fdc5178383070a0f3cb2f8a33146e1034a02492b8a5a0a14016802300520e0400d8385137e605c4958456ac135664529492b9256008c00d802d005226fcc0b98dd0aba291c2b0895f039a14dc51b852d132602fc04b989d146603943e487cf2536229cbb7857b23c62784b0486dd14a56376011801b005a00a44df98ab302d26fe4df98deabb30e141c39676937f24acaec8a4703aa637429b87990a5a264c2da802d137e28fca14840d288a21a44338a03111a228439d857f0af61d343ab878d119a294c4af86c128ea28dc15786dd2c1126fe0ea8537070a0e1c9f3856f0e72257c51b809d2922280c0af87cb0f9e4a4c453961725ea478c4df93090d824c4aaecc435313a576451958dd886a62d451f989d31ba28ccaec8a46b1c3075407258dfb13a28cab04c4db09ba582451d58dd870a6274a4b8a32b1b702fcc6cc1d528de15fac6bc0b508a959960979664b1ab4dbc51d58d3a4fe634614080b6b13b0e0c1c2989c8a5b09d42965405945e0e041c29405144d633e2aa98b4b19b182434140ad87020e14056856108b5632e3c59366b1931f3c453857ea6cf030432c860726cd631e0f1831706e959961c1838709fa134a52ec385070e281c9f38a5ca50b4a141159664b18b27e48fc8aa0b18747e44f358c187020e1493f491f923e47e449c58bf835a49e2c5ec78d0af213bc272892d26de24e26d5cdab0af162eec5d8ab70f222ae2c5dc78b0f1a2acac5cc1dd06e9464621c91908a5b09cc29658b792aa47e44ba58b5870a0e1ca8558b387060e1c36786cd13c247e451d58b1853a0b52296c2770a5962b62748a36b1570e041c28452ad2b134c51d55d9945e24ac014801b070a4df4aec895f016e28fc04e9694ae630e2c51b4ae589de2b9223fc12108fe130a9b7c383070e2bae097850109a5292e0f297308b0b14142c2452d95d6292c495936f147e14b403598ad144d4dbe5758a4b125643f4519838107064dbc0358a272766291cc5884050bee62aca7e58b18a1628dc5298539315f181ca7e58ad87020e0c7e484030a16602a9b7ca4b21fa28cc06098ad148e4dbc9df886f0fa6039c0e6937d12bd4dbe01680230052006c20698170aba0e041c38ee51dfe3c0c2518a3695d7292c49590fd14660304032852d147e62b4523937d03ca2bac4af8a2f039a1034073936f277d62b62968a3f03aa039c3e788a726ba62ae29c8a368a5b0e141c393c30e72257c29685370ab215545178a473153027470c58a787020e0cc52d80b07fd43f633a8383070a035c23b4ed1a1fa0f8476858a3870e13a427684df156e615c550515787160e041c283a922ae2a72c50c711182150fe0b6943eb13f502c4b8589d8cd211ba9f8d49127e2508aa05d40b03724df454b816d151e0e041c1838508e229eca4b845314d562661c18385017e0304c4c540ba81604544e451cf81ae473ac01c29d3005626e4f691f91515626653d91cf1341502e15a85b50b46502c3638752b12f0b247d2540b856a50fc54785b5005a502c4f682af28ea28443988289070e5d940ec9857146e5cc454582fd068e2a5c36a881b1075502e15a85b5005a4cec158873b28fa0944a0558958dba0bcc9a79618af7b186427f97bcb1270764a3f5891a1d63fac1619130b11f13bc2748cf4ab4356841f3588d89d634bac45c4ef18b5622627e858cb10f0bdcc42c5ef0dce53b2c41c317264556663679598b1030c5cae9587f8f2218142779400b0fb074429e92cab0f713bc3059400b0f314ec2a48545176161de0498432b0eb17bc36d94ecabfb591cafe5873858e0b0c89f4b27964e2c842758b22b0e31e5c39248b188e6) (q (ReplayFast.packedGroup 6 0x3d32884d1d5156d3d7e7af8a5ea1ef0d4c1ac852d1355425605c98989eef138c26e8a589ec71e4c3414f5fb1462a5a7adc6590cb63d4e54090fd13553d3684a915508c229cc26e8a6a94a70e041c183871eb6294c7b184411e9a3d4a7adc383070e3d6c8be843b1eee12e47af50eda1ee137c27390eca1ef29642708d2714c53d3625c8f4c9ec70e041c18385070e43da529c4470872294a7adc38107060e1c8b584b9229d294e1c18385070e3d6c25c8f6288c3136c77d84611542294c4ba84db2665294e2308aa11516136c5298a5b09da349c5524a5387060e149e28aa30fae24e484a8a6d14a629f4bf09336a12b0e041c2845694a7073404e80c101ca1f24c678867153a10349df47d787020e0c84a446195161184143853709d62a945298975211a13ac3eb8aa4a11b5d9416c834d13961b0418f82d488c34154846846114a625d286ed137093e445a529c53709b60e041c28387266615849e18a8b154229b454e84eb154a5d9416c8a5321ba29f4206911f093e4422529c5b509b64ccc55084eb154a5d9416c802d022a272c1a38a1528da51d448282ae88c342348cc846114a5176e2ed916694a73c2c26e8a5312e13c2e4be856114e511868469199244611822edc4e5152d11861c2908d2332499c9e1853709b60e041c384613146137452f8ab7155211ecbb282d927822acc8ce840d150212f44a085db088210e47a945db83a60e149e18aa9081a2a0487e89ab017e196c3c985b5005a4c0c2ed8f130876080c17d8f0b30024fde08a82aea33b0e041c2838722a63d8c223919ca7830e041c1831888c3136c1c0838315362a5c54784e314b25d9418c82d90f2a075c2718a5909b62a6495e88a1114e219c44587cf11964fdca028a7b27821182a02c2d903ae2a6495e88a70f9e0e041c190fd097a268449b865b017e52ac6d853f7881a29ec87e84bd134224dca5b8441281d499e4be84dd12e1466626d879b266625c426f933712c145f61c18385070e467425c917ca11b42348cc84e109ce499c52c52e7863a4b12933d267211a1bac26d92df87020e0c9e298a4a5a70c5c8ef5267a11a4664911c4e523ab138454b5199a11a41548cc8aa109d62a2a8ccc79b2da64cdc52d516faeca0b62846d08d22ab07948aa516da1fa26828aac4db0f36486a876cd27153542360bd90550a6e00b400d8387227a45548769167093e12b4846913705a2046a8b3c4db07020e0c54d8a9709c62964bb282d9080201e49988936a2ab455454d976505b20d241a68a11224227228aac4dd156e5d9416c8349069a287489089d4a27b14dc5528aa12eca0b643eb8349069a28544e591218e76441e3cb86c10e991f5ebb282d90f2a1f5c54e816130f91f5e0e88385070e4f9c3eb8a14a1ef454c25c9146a1db0e041c18387221a12e488350dd87060e14998965f1271426ea2d9724a1330274aa9509580f21002230c51b0a2e1d8425c8460a0ab136c77d4fdd8cb62a127c5ca1527ce2a72785c38107060e1c84c84b921293bee1c18387290d3bd60de8786936f26dc8fc89ca9dd30bec9914ead8dba0bca400c52d13410a6e07c832705362004969441188220e041c195f908220f3c02780230b4616ac00d8eac9d9f0b0c1044ec5b19e59942ae91d4891b15a42b3848c9d5b36bc03d4e9983de172c316948b2459294e2b08a6a948f01ec0274511b16a2a3a208c5110822291c8d3943f14a614ec2a28a8e94a750fc9998aa90a7e502a523ca47032e1042070c1d501c215ea523c51107020e14b7a4a3384fe0b62288cfe30a220e0488794b3108248d41c291210702443c6f0913c8a231444208c4110b7300b400d811a8a233f8c0278381070a16e428891552966211c3f982090586053486e45b9809e0e041c391672966211c3f982090586053487645119fc614442b08a550ac20e149b78a6b14da11ec9e18a6e8a230e041c2943f0b721444c6b8a6e8b73013c1c0916d2966211c3f982090586053487b441188220ad41c28fe31fbe08243f88845296628ccc2c85b9032e469a2dcc38530b210d40278029003602dc03c8385231e0e14c2c80ab12c20e0cb2f8a57081a09f452e912906920b62208c38122b90c6630c83fe809f0e041c19181009e10442dc8f01147e168c7e485ab0c423c0418f8318947f121482a821d1fe9121611582251f151046780804f06260c6687182271fc5013e7e48381009e3ba47e88319070208ac51f916e86330e044e085b5005a278c15783192135013e7e489c10b6a00b4242804f13c60abc7d2831985121044503404f9f92121402789c106320c2492c82d886333edc1c38fed070a3f744e08fc306320d1c523851114b90c662d185ab0a5a0b649a283191f1618841128ff4948f0d8ca8496492666297a242cfc9009e27042428a4721420af41158a3f2275291e7e4804f090a08ac113821d147e43e41719054947f168c2d5861f0c4209dc482d3452eb512162da802d055e42844f189c10512281c2da802d055e1046016801b28ea046a027cfc9138216d4016804f055e557a027ce99148e3b3c2e88a3f1f922704aaf8fc907060e1c8fc8a5b070a3bec7858ef5120a16d4016837705c60ac47568325009e2974242847b072a20f43d687ab082254da523c3871e163f244e085b5005a0e0c15c8ec5055e0ac48fc832514b6297423d8a58947f) (ReplayFast.packedGroup 6 0x9ec18c886b151e2aa455689a70a8a576c45088a92536118445b827d05b24c341969422945f0c1492e446187060e1c36686cf08c1288e2b598bb06aa09ec18c8383070e29ac5398a77132e29bc94b85390e6229b4aed89b3a3f2228470189e690d726cc29d886a93670d5413d8fc92d162a5a4c2c7610cb22acc55681d702ca60b2288d8bb06aa09ec18c8a7b15022a1453f8565252e14e43988f770af21b3c45488b70cb62664b64852c84f709ec5178a2284f70e1c1c293e7155e0c645318ab722ee29e413d8ab915361514aed88a110ce2614288944112562a24a148243136524ae2b98f4d019a079c4954a2f8632298c55b917714f209ec55c8a9b0a8a576c450888b130a14441c293c3155e4fbc8ee427b930a0e1c13d856f155d09ee5318ab722ee29e41c1851125e22a2454d854506320a0c16c93411142219ca14827a930b14448bb8a7914c62adc1c18385233e158c557898525e2525c5444985930a467c5578161145e298c55b8a9b22ee29e42a298bb24c9467e51789850a22298c55b8a9b22ee29e42a28319070a0e1c9f395d902ba467cc5d939304fa4c228cfca23145e298c55b898503a2144454d917714f2151418c929505064c22517ca63156e26142888a9b22ee0c641c2838704fa0b64517856327ce4cf45114a2f94c62adc54d917714f2151404b894987020e148cf45118a2226cc4a4930314c62adc8bb8a791536151418c81d50af6229c46588a110ce0e149e0809d130a4f0c5579429151228bc16c8795296e627455c4a2fa2ee29e44a4930314c62adc0ea8a9b0a8a09fc55c8a2f24f94f064a48511136602fc5318ab722ee29e454d854506320754a37857a8a23298c55b852d0f2a43f45448949260645dc53c8a9b0a8a0c640ea857b114e232cbb18510a60725249818ab9278209dc4d953c194c62adc8bb8a791536151418c81d50af6229c3e78381070a02fc0729381812e49fa981ca63156e1e44517917714f22a6c2a2831903aa15ec45387cf260626cc87e8a8928d24d262209490a6071e4418c81d5281a15ea933c5bf2485488e0ea940ca3bb12f4544517790d20e041c28453155e15848bb51c1a3ca0b628cec381070a20528bbc98502c2298c55b81d1153614e418c91672526228c2bd516787020e140c2809708ad44f61d4917e94c700a41c0801b070a44f453c937d14c6453e05b927e954b129c7b94a63b19e2abc3cd913d14f22a6c1c08383070a0e1cb2f9495151210348a8918d071611ec53184f9154944f62ae8381070a114c54d8029003629e43cd98cf26fa4e045578985016e252429f809d1ed909ee13d89b2a26f182c18396789e9b0e0c1c28f4ca26b1e34ab15109818202fc4b690fd129943b6296894ca11b1e34ab188a32526074429e8161030926de1c183870d9a1b3c4db505583aa4d22828c6632c5540eec1182d89fdf3f2487b83191eb61814a9c4fc987060e1c36686cf31893d4e06080bf1ea53dde1c1838713d647e453e491f87060e1c48f49c987060e1c4c691f913451f5e1c183870d9a1b3cc5b474f86321042288c2771571118654e91f913e90c6626d8efb0a22136c18c874f2f862a5c230897d0fae00b41c0801b070e62d4554847b0a8245a4256811b0d8247023a7c31909b64edc28891090fad14463eb84dd09ca144454d45db85fe58ba288c7d709ba11844b887d709ba0c64288976505b20d341a4879713922844360873b0e9d1446288853d0fae13742ba85da8a231f5c26e83190a211f5e545831909b61f5c9db8aa08faf11844ba8319005a0e0400d8387229e151c08d87d722d212b48e082d1211a44d23ebc01b08c200b44ba85470236453c18c8381093e12848bb82d1211a4442230c4db08c20c64a5087d7226e2a84a1f8a9d151614e47bb89f1022a272c17f8fef029a3f227f7c31907020e1c877849f21953ddebad9345022a14b44e58f5f861245d23ebc4db06325284a1f817b022a627c18c84db07020e1c26e8aa913aa11ec3eb831b2eb64d14296830923ba43ba3ebc319004616ac1c389f9042e0bfc3eb90ef1fde41440a6821d1e191f5e26d8381070e12a497d91dd2076053410e8ee688c31f5c2304a5b8cb25b9a3ebd167233a0c64a0584e126022ada230caa50632453cb698aa12602296a18cd055063244f47bb90ed1ebe0c668769055227a118426d831924462acc884809707020e0c1c287d71282065c4be81cd2eca0ffc20082d90bee0194baf8a8121fa11c44d5934501725d6c06f89f92de61f22911c31920aa44f426e8a9920aa44f426e8461012e14dc26d83810706100403280791c3224da18cc4db07020e0c18c90ed20aa44f4884905522ce44f2876d223278a4154876913ca447349c26d98a720aa44f48ced19d14c6138452c519d89ce5a928ccd6c712f944f68cc8aa1227a467416c51d584fa02da8ced765229d466689e982705b144f68cc8aa1229e46643758461032e44f44ba5199a332272c6938461012e14dc26d8aa50f1e0c2c99998cf12ea517454e5199a332118426d80290036467455296d314b61f5c999855d016d4676693919989b60e041c38aa1229e2a2c18f89bf0d821b748be830313e145f6c3084ad093e43d214dc6930535459e26e84e51535453e54584eb154944de54598a314b5447e329846e9e9b033423b4a538c0e484a230c46114a6))))) (q (q (q (ReplayFast.packedGroup 6 0x73c1a4891f2cca29b23eec88d03e60cb41c283870fba43f444a8a852cca1034b82918c912b09dc3eec88d0a6e07cc9be832d07020e1448c89af129a62744cc93ef112a1f7445c82d9270247ba48cc88d0a6e07cc9be832d12322604c4e944512d9246645b888d0a6e07cc196827b11720b640e7834912326274b32891f288a29f248fc78f11fe5fb444a491985b20d243c7816507060e1448c965f288a2a1248cc2d92faa251245cc86b26fa0e041c2890f24fd22de446853703e621ac1968a9914d6627453d8277288a2682446c53703e621ac9be832d04f60e0c1c2878b111a1b2c45b86530cb211bc53d46cb84f60e0c1c386ca916f29ac398856706aa00a41c0801b07060e1445b88b32c1a21644638a7b27a643f4b2f89a1016e49c4a5b488d84f61e2c29b81f310d64df419687310ace0d541c18385070e22344b487d7117222dcb06885912da23fcbe8897491730e0c1c286530cb211bc4b6488d83e621ac9be832d04f60e041c2888d05b2243c93f88b8921b3d445528f68917321ac398856706aa22e4486490f8052006c8ea490d8f160e0c1c38997116e1b3436798c314d922e642c8ec518cd22361a485372d824e7a196c1f304f60e041c28a8f065a2ab49be897910d629bc2a5888d24fe09f416c80970692057c3c58dec911b29bc014838100360e148a7486b87020e14435432d83e60e041c2832d10d71574229432d83e64df4014838100360e14c698a6e83e707cc1968281155209ec51986638f1a0c6449e948f0a5b22b441c9822865b14b40f9832d14661f8418c93411142222c43593ef313a198a435c7e104f60c641c1838714d64a5c53691f90d02279a3f0c5390a7629aa331c27b063229ec94b87e08a5b0cb40f98a730a5a09ec3c7989d150221ac3318277135514b65398a970a7e14b44d5989d288a2a02196c1f304f60cb421a8165064a0e041c2845308ae14dc7858561012e28cc3c791991bd90cb613d831907020e1419684b112e244d429e88a32526115c04b91ef146512c61c0838509610cb61c08385065a12c62b08452865b14e413d92970f1a6274398856706aa0c641c18387065a1f5c4b6897523f22554340852d129a198c45988a10af10cb618c832d267a14b2196c53903a20c6413d913511464a4cb0b9297313a288c19691e513110cb613d878d06aa0c641968f770cc64c848f289b6865b0c643c683550d9e4c8433191e5138d07ce13d831907060e141c398bb03e60cb454c8ab3155a4a5c29c8aa323f227f42588579114a238c446852d135e198cbe88a84911b1b3c18c83052b361be41a486a72f2a2602258c383070e4a5c55191f913fa1b3c39885650a720d5418c93211166260445091e303aa02b44a2432d83e610d4c5d835504f60c641bb832d151e243c55484610aca12c453f90fd097a269c49e865b03aa5d4cc0f88a127f617e42ff851191661cb439792428963159423083550632196428888b30e521cb439784b112f207442a3931911464a4cb0b89cd23820c6499e44b18cb2243c21a888d06325a1445388cb03ae0ddc9fd86830bf212c2446c56125820b62288c31911424c64ba98979015a24f2196d8bb06aa09ec1c183870ace1cc41968fc9152e3d6c45b8859111a27e48fc8aa108f61442446c56731763d6c13d8fc9116e220c54b831909022a84446936f152e62ec13d83812af2297c3028fef094e4582446c5671eb63f2445b88590a23319c21a8f0b3155120623d95e6865b62ec13d8319065a120425e85110cb2196c53d8999252e14e429687e19eee1a0618295088a2362ec13d8383070e144434086cb8d9a1b3cc4d468186aa0c6499089710ac2502a288d8bb04f614e430383191b551206398856706aa09ec49b92970a72247c367848111662284c5e44818cb2196c49a90fd12310cb60b287310ace0d5413d831903aa5d4c450832d0d9a505c240432d86325d4c450856704f60e0c1c3832d151647e44f686cf090322cc32c865b22da29ea196c3192ea6228444581d50ace10d429c982b0a321204196890d0a221b3c45986590cb629f487e89a28a230c64ba988a7119622841bb851111661a046d886cb0c5a12c62ff9242865b0c64ba988ad114207541c18387065a144445986c909b204743f080bf018212c2288c6590cb612c67bb90fd13910cb618c97531142075436788b30cb2196c196852d060a4982196c383070a0e1cbe8899883e762ec1aa827b07060e1c19681f314d629cc53b899714de24c494b85650a721cc49ae89b314d907ce13d8383070a0e1c258851103e62a645598aad252e5f4455141f38962144487e98bb06aa09ec18c81f30ace1cc44c28fc9152e3d6c3b388b90a7e232c44696b311fe297c550850108212616398856721fa62ec1aa827b06320e0c1c2853b0af222a44c2911f116d261636686cf139250e448f41f386aa09ec18c838107060e141c38a8f1552269c230893d0a8a15942bc80bf303e196c0ea95531142229c93e929b11661f3c220844704be1cb4073914703e6454a258d8bb06320e044c2852d096219644358a8f1552269c49e854503aa51a4aa9927d012e49c24c2d8bb063226144358a8f15522ab449e85450af2075ca3488a724fa1f3c9a44a23a67a0b62258cab3155a12c44d7432d897a14445118275065a298e32c8663135d0cb62b598bb06aa) (ReplayFast.packedGroup 6 0x2a3c09286b1139a479433182d8824b00a44348125151d0dde43d831909650a0e3ee89cc805b0e1414188a504f61b343c688e3015a0e041c1874f005a60e42fb92a4805b09ec016801b0236479418782d8850722844458319114a220413d86cd0986068c28c872b0a2e18cc25f80ad079e0e041c3897122b6242c13d828306320ddc2e68391107a483c45783ab082e020484643859142222c18c88a5110209ec36684c30346146439585170c661e3425f88e3015a0f3c14183770dea1774092890b070a170c9968390870b0a0c1bb8381070e499c8b5412586322294090c87b096500a605683cf0af20a0c0f9827b063200a41bb838100360e141c38a0b14d6241c53987bb27ce1f849b78a6d112a1b341d4893103aa478c452888110f6118426189690ac602dc090812522d23dd401d80990f5620f41c985cd09650ea6056828326de2254536857914e61eec3f0827b06320ea423088a50719118614181f3141605ac13d86cd0af229cc3dd87e114d60c64440887b0902279caef89c30d6212ca1d4c0ad050601e406d827b26de29b436688950af229cc3dd87e10f1a0e1c1c281f314164f9c1e7831907020e0c4b48563226a46248b48f0d114a013493188e30b9a170c37a40ad8af20a0c0f98383070a0e1c0568461141629cc3dd93e70fc20ea2230d19d08c102b623080ad050607cc50594750af20c642da802d07060e1c208850d23f24fda230c579050609ec18c8383070e1184208850d2aaa47e436484b114e62954498913713cd118623089150af225f44b0827b063257bc45387cf114a238c0ea910907060e1c26c95552716013a26cc76b03e6256439d827b0af225f43c687d706321d34353860b0de911862bc828303e60e0c1c2838708c2282c53587bb27ce15041d4c56310d604bc26c876b050607cc1d48a0a90d715e418c83870a1a22548dd44618af20c64011801b08c2143452344619df662ac29b886b2af215e413d80230702006c1c1807b2ade118452f892d315e2982435c383070e04bc26c877b0ed6168c2d597d88af359941418383070e21ac5368895116e29942bc913d14a922de4358283112a627453b88b70af2295245bc27b070e0f3c3029579234522561418a6b23a61eea446c385070e3e2a400c223209d1eee14181f3070a0e1c50593e714dd1b2e1a98359100115e628392de88c30e0c1c283870a1a5f4452b438fa6de2a821c6c78d0af10a0e14186cb03e6168c1c08385070e45448c68461071a0e3c8cb8e71213e3f6c103911c88c30e041c2838722a2129c8c6428385061184c60855f116e10d4014801b31a111862308029086a006c45b94af186a02dc4a44461916e14dc3dd42838d960a0c29b98b511190a0e0f98385070e0a0c9f38a1d08c2283c1c3838527ce07cc2b7895904f61e3418c8579114e1f3c45b8281112a02744914895850252444914283916e62741414461b13a22da141c8b7086a07cc13d83190b6a168c487878d0af222944718283141e11842b18a330e761a0435386c72c2627ac36783050df11a0639d931288c307cc50788b70f320ea639d87508507103414189f504f622dc18c868114650a0e2068283112a09ec3c683190af2229c3e7893d116e1b2c1d48979013a52421d4c46104fe04541d482d8912b0e0c1c391f903e6286445b86cb04f6225413d84610d9610d41c083830ac625e445c80790806457c2fb84a7247d22e636581f306320e041c18a5d0a1a0e2c8ab914a912b1cec230961314660ea644a89cc850710341c1838723f22a7413d84610f1a0c642bc88a511c6220445b81f307025a6c1d48a5d123224f403c84030bee0a0c45c86fc92330c641c3827b0f1a15e445387cf07025244220843b22d5243e554840d150122e616c830f04f522dec6088b7117203bc13a93453016411245cc4350052006c0cb80b6916f22dc39d843507020e1447e87510f3650dc18c80290702006c1c18387082255541289441016e03bcc058402916f62d436581f3143214fc45b8381070a0e1c8cd9169087246fa45bc6cb03e662d450c8383070e11ec50a943728a5225618595f2911b151429f8aa88d9709ec3658a990f1607cc508888d112a51b44d0489582f6627c2af8a97063214dc2bc88a110ce0e1c1c293e7151e50a49118a7b125624da446c6cb15320e1c1c281f314224f9c21a8381112a158c3a988fd0d4e223244ac79b03e6284439d874d0d962a6421a8381070a1a9c93f888d92e209ec18c890f05b2073ca1046cb83e6284439d8385086a16d42d180290702006c3cc8a3326261d4435386c731a614dc13d878f03e6284439d86cb0632157cb098a9713da4d0418295148afb298c7ee8998865b0d241b541f384f60c640f998cf316a14dc196857d050209f416c81cf06920c3c9868fc91566181cada457d865a07ccc5a8537070e15bcc67827b12fa1e3418c8579114a229c47188cb0afa0a044c0457d8fae0c6430386fd24de0c3c876432d83e662d429b83870ade21a4c67827b06320cb44be896912e224543c681d50afa22b441c87d70fba254418695f28fbb479481d432d83e6633c13d832d0f1e28ccc5d432d83e662d429b95d902ba633c19682d9039e0d24965909b12810cb60f9801b070e15bc01691e5023507ce0f9879b275207cc9be886b065a09ec29b888d116e1f7453b89691466)) (q (ReplayFast.packedGroup 6 0x3a4139892b121603a443f85790fbe250c5418ab1149225fc0608795122a287c1a4970b012e4f623efc57912561f7a496c54714691f7e48580e910fe2454496970b012e24c43ef8a430fc725ec1a48a1a8fbf15940ea87df1462257450080c12922057c1aa87c90f9e1f8c43388a7023a55449ae9753074e12ec29b84db147224d6a1b84d68fbf07ec0fb893506921f7c4b5493583f607dc50687dfa9221f3c41a925d1dd21f7a498c92712420d24489492d83ee3f04818821d04363b6c0a690b4925709d40744923a056440410f8fbc923f248c553891f12f5248e49189770a7225ba491c53d0a8e2a3248fc5411525242e074827512150dde0e9879306ed24660e996b092171e6c4854917861e181c014491583f607e419f834103721dd4b96490b81d24cdc13b85a50b5a187c0fb904500420064485490fa50a39e473b490ba66e01ea3efc3030fbd241e0e98a5a911b01ac782487f81ae19d4b9647e190fe23fa074c7e1111a26a407481f904a60a0445cd3af2ce12236074894b0fc222344c881f90f2a21a43cc898f04a6025cb5b85370a7a1d4439c89a481d31f8445c89a901d214dc61a48b981d214dc3f08579132a14ec4d287990abf1ce43a840e98fc20a0448b855f13525c2c04b888d1322074c3ca857f114e1f3c0fb91752c3a03a22afc55f186922de8a08fc50582423a3f0c8b9135a22344c881fb03f24cac45b87e104a524162a493fc9173225445bc88d050922560fc80ab04a522360fd81f7111a620c4c5488daeca22544d8888d060e09fc4d698090c0e42f244ac31d130e225413f89ac912b21a44c789b1051222340fd86790c0e6024848488d911a21a44c785b703f6169444a88b7130e09fc4d69765062e26c4c04898b0c0e0a2436390ac916f0c7444ac89523ca261a44ac869131e0d2cc5c894a911b07ec353888d05760b544c3488d911a0c744c3488daeca267435889b090d740dc7e5821d1dc121a60fd81f926551f863c98097015e09d44ca894b131e0d240af8ded0a9626723efc9dd3066254a3eec66f04e11f5e3c7949c8f77181c2dc474f803657d4966470d8ee61dacc5f8342824b0494a4946cb8f1a565a331c6752c9516e60eb85b58cb200a22d5c01b0f3e186499f45a38e061c343c34517832e136604593da88c34eecc429272882f1b642fa4381803611841c085b709b10e0628b8381082d15f661e91751849105e334879f0d16006c33480d5038a15cc95986190c1a184c1e5846f0c761ce4ba24411a302105c20883d11de50e0600d851708c219a43cf868b0c1a0e0420f97870af302d4b8545178cd21e7c0e285730db6615c3c3873925fd136606a80d127a112f63ca949c8963006c39f87432f0d118600d86690f3e0c7c0e285730d161c2423097d2890324840358a0488c30064015811a882f3b94208c3d907be45221c8c03724710e3eb468252870707440e781cd16190e06334879f01aa11bcbb883ca863307442a4809d2d050b660ac96d884f7006c0df80d101aa5e740ad40298f264e3200dc2d904f60c64208802900360e3a1bbd3df2d610b661bb82d92eca00a2027c5cd0729008e19098b880370c64208801b029e013a00dc01b00520e041c180652ade1c6c01183d521890e3e2848a5e809f0c64027801b00520e041c1956f0e363b321c3c50b07fd0dde00d831905071e54b54402380360e0c869401b8036008c01489050721008e1bb838706c6006c14284bd00360e3c18c828306ee075caee88a711961e4c1c3857d3199006e2d183870b560a0c1e7861f00460e0400d8383082d0e3e1c3802905060f3c01185a3070216ac00d83830c3e0e3cbad9345082f09d44af43a98daa12021c8c38706ee0c0c4fe4387b13a00a41c3985706ee0a0c18c8277268a5d6c1c781d70f2a0c0c4f8898d20a227aa1c7c319082200a42848377060627e21c2c5472c2d0dde14183cf05b2008c00d837704fa01ea1bbc5a3146616ac14183cf0c3e0e041c1956e850700a4693802904f6297c8b780290632296418483031382278c99d829d022a281c99e896084f70c64014850b082107ce3cb96a2824b47b4449402d8dba0bda014c029233a00a4258802c815b1ac41859688805b00a44348579005a02b454789710a7a2a5a056c0ad0a72151c4bc40ad92fa1504554402d805221a4056857904f60c640168125050643dc7e4894112fa2aa47a9838f02c207342b381f313f2120409387de83e715e44a0827b0632631c16c81f305f60c4c4ea86b12d1107ce2dc81f30af22874aa58f1904c64d12141c3190f1a478c98c81d5122904962bc827b06322a3c4b89135152d00b601488690af209ec4568839024a00b43658a8f126e25c454b90952c6e27b4c63903a805b049401688ad107200a4434857904f611ec554897906ee1ac4141437784f615e401488691552229447183191c9e0bec1bb89cd2bae2cd416c437784f615e40148869155222b441c87dc824b02b40f9936f111a02b49b7893912ea05842bc80ad071e0754451929322ce00a2016c8ad107222942bc81f304f600b45088a1d06ee1ac43ee89ba805b09ec2bc80ad005a0e3c4568839114a4dbc54581250d621f744e5412586ee2a2a016c8a510f622042bc827b06321b342618127005a2a5c4fc84b30af22a5c13d86a70d62275418998b0805b09ec0148869005a) (q (ReplayFast.packedGroup 6 0x1d4439c89f28523277c482895f13c906264a9818901d209f413f891d13f61e44a06857f30a614dc4f987392581096620e8a1684af47944eb419b83ee25e4818418983ae07540e8895d04fa244a061c11d13ee097407481fb03f24cac50d82390312066c11d891103da07dc10290131f0640d414982910512172c4e880c31d5203bcb38893f23ca10d452192430606198494e40c38b9603a410281ed045600d491687e90fda1eac45792350186013433086d30c9249b440785e0833703a40fb82051e5106260fc8dde823b07e44a6819b148625ec0c4893f05022ac43c98ddf023a29c40fd81f92656286cb5b854b152506260cd894d148625ec08e81f9065d04760fd81f72bd62a7c2b481cf03f24cac50d815f01d2094c04b80af127e02fc08e88372e4a0d943c782fb1d5a2ad208ec0e906b207ec0fb87db0356062408e8902833725340fd81f92656095c0ae82590336094c04b80af272a20dc3e8894512ae244c0b2949112ee27644b5494582ba07ec0fc932b02be05844908a1729222764506419b83f607e4995819b1412057c4b2419b83f2066c197c0db2ce2094a12cca0102be25720cdc19b04ba03a40fd81f7128a057c197895d12263e74809828104b225fc10d821f005125160fd81f92656255c4828a0084af07dc074825d128a095c81847b1a46a1ec24a2c94d03f607e4995894512ae28043ca89051412094c04b895f1bda1e644a5494992ba152451549458aca25340fd81f72bd603a41ac825503f22524142879904a6025cb38894b128a25cc0e881890f6e4a4c08e883105f24e54a1b86dd147215645278a3d252e28d24b9c1fb03ee57ac4ae8973261a1394bad8982928b1f5441792f51289252e29b8751123f1ce448f4949850216940fb85ad03f2094c07796d92eb618724a2d39512b9240e17c8537286d197629e88cc84bb097413f865c90170d2c4a4465d8cba09723b3c953069626d232ec5a503ee16b40fc8f972016087c4a2907684bb03a412a81f703f209744a5895d14861974142895f149228ac32d8549171217dc7cc825301de3aea32ec0e903f200643cc8281124e094c04b93f1146219a432e8a4f2ee2599c512806b1d75197614081f904a659c421a80e9124e02fc33c856512060d640fd81ed03ee1e344be89df040a1b3c8039003201e3dfc12d8329052616442e5880b0ece22ec32e8661115d25f64ae81fb03ee4c8c18989bd069625f24a5c25d03f607e4995894b069225ec0eb879513020a044988253012e03a405f81f703f203947cb900b0f9e086c41a836c930303a412a81f703f20a1412980ef20163aec10e8f96929707e47ca81fb20ba07dc80380e904aa16942d6897d050a257c4a5821b043e3adc82f906901de0e846d7861d24ee3cbc83183fd0dd641b401c906705821a4425686b492fb07e433c828104a641acb3884350b22230442281f91f2a07dc80380210032252c10f8eb720d201ecbd183cf2966418a12ec1fb03f24cac50d81fb03f24cac4ab825d140203a412a828503f607e499580e9124202fc4ab81d10f32094c04b93f1141a19a44be825b040a27744c088370fa2037c4a5821d04420d347c98313137126060fd81f724ba608c17d8ead144125f60748921017e203494d87d1105e037cc1184812ee2288212ec1fb03f24cac50080e90502287c12e895f1411097632d81d10a924af45c491751142088c12e4979840a03a24bac8370fa225c6074896f83f2377ca07496d822a26f24b4c1f720623f0410f821d225a3b6c1d0912f0872442a4acc2810b4a16b44ac496181d2025c05598db124d126e0fb849a92570c2408a892a92bf03a412a81f91b4a094a4acc61d2c2a187a103c6931b42081a4aac289202506be0d7927892a3254c4a6c1fb03ee620a4a5c1f703f2401c10e8f94929347944e84945aeca18724a1d71d205125063038682926f0c4c499c1fb03ee4c8a495c3031369245609797408b731e4432c9365292103a607482770b71242e79597011e45206e3cf97708fbf057c7a745b981d209d43ef81fb03ee206c7a592b100ca24ac2dc891530125d944858a48922b24ac0fb89152e31242e48580e910fe5d944938a311456290c4de80c10f2253f418c8545022a25ba48ac1f72e1d16e640d892b0b722452495c1f70bee5c6411182291f11245640d81f703f64c8c4fd8303125516e60fb81fb25624c8c03280e910fe16e4181891d2ebe27a22dcc36301d2245443f81fb03f242d484090610b720c9ca8d8a0c9037206c499831b301124ce01080e910fe16b40fd81f7103657ac1e687df0b4a0064822807b02b25f0240dc2fb125603a448a87df121621fc0fb82731036471449c8941128624dc18f8945127e24cc3dd8946928b1e4c43f81d3293a24f405c8a872e5a181c32980289287242c074887f124e28c452189bd0f22075418f9367149d250615a893714020a244ef493983f607dc80c8fa1043e428a49bc1fb0f2624e449e8921123624dc48e493d8182527249cc1fb141a27a44e28937868e573240dc2fb01d221fc2fb98090b720c7c49b81d32a365ac40148a0d13d227143b18761068e0a2440d4937921603a443f8a311456290ca7e8545146924ae074827312162ac43ef8a7501d216cc43f8027085e29248ba85490a7625fc9e18aaa8b73242c074887f127e24cc2dc89268fbf) (ReplayFast.packedGroup 6 0x594140893f04fe290c0e980e9017e076c19581f904a6025c09180e50f92222c4b4851a8033006c061811d004e076c19585b70b5a16942d9879924ea5d1409189690031030e08e8799004e49d40fc8253012e09fc140812303fe03dc29d80c327fa249a061c53b03f20474129827f0336048c01380e903f607dc0ea93fd018657ac32e820513bd03de0cd812303b604743cc802724ea0a0413f81f904a6025c0ff873102ca159433c80e906b207b44978a2b121202fc0ea9395106e20bc3e881ab103e037c92b833300d2019c24d80f704721ec42c841ff81d228f449d879527b9006609191250b4a00644249122823b009c44a825d004e0474c5c819b024603a40fd81f7063a275c14881ff13f50a464a6811c84bb04744a68027023a03a40ed825d0f3a49d4c5c819b052227cc4f2943913ee4ccc190812303ee602416c4291804e04743ce825d166e03a40138291100e008c0b342918336048c07481fb03ee07fa12ec19b004e0474c5c812301d207ec0fb831d129a246c48e81ff840a25520edc579004d066e0fd81f92656076c4908123033609fc50081d312e20a443e78a21106a0c3c1b4419b83f207ec995970b012e03a40ed8921017e048c50f94b5033628020edc28103b609f44af41db83f607e4995802703fe07ec0fc932b04fa2804504802703b6048c2d993fd0a6e02ac11dc4350332433c47e935b0ea5048e01388950245030e0618a431472505c51a41238526097411d81230f32009c07481f905b60be44ef82050af2094c93a8a2b147a159c0b2832f147219742f08a428cbb025c07480bf03aa14ec07289610f921d6c94d88f28bc313f4999432f81d2081419780bf004e0d64093948d103a06ac0ea937d14850be62f081230b6e07ec2d281f7062604b4bad82f90ee61b1c98945e184ba0b6c19780e9047607ec0fb85e1040a4c8c4ef45e183f607dc0fc9005064e4042197c02703f607dc17d932313be0bfc4b642db83f607dc16d82fb264624ac01342db852603a416d925d106e1f444b742db852603a40fc82db065e08141298097281e12060e987c90f9e4a6c41a88f30eb60db2197c02726fa27da16dc23b068e0b6a195c0c314e10b6e061893713a10a4e12e823b01d2249c1a3891b0526081449b891c852707ec0fb8293064e4062149c1f703f2402a11dc12304fe07ec0fc932b047628844908a010523009c0fd81f9265625c43e78835052249740ff429183f607dc17d83031d5a277211dc1fb03f24cac490825d1402074c11d830f12ea0db212ec27f024508ee01381fb03f24cac3c6878f143628049998151317107fe9be8a1a82470474091819b81d207ec0fc932b1242287c4a689dd100e5d945104123804e04743ce8b37004e0474c5c825d0246066c4a689fa833703a40fd81f70b5a0a241028f810592408493b901d045605347524123823a009cc5c825d01d207ec0fb85ad0246253448e8289040a3e04164902124ee066c80e412381d2196c0138255023a07743ce927504ba50d41ac812303fe1e2c4a689f313ca181c2b387312872484c4fb86cd266613f44f741ff804e1e7493a81232eca25344ff4123803603a405f85b70b5a16942d99745004e62e417d828905220a24074835903f607b40fb81f9040a49b46ec90031f02405c404880d047608e419581ff03fa0df440c81ab05ba048c08f86d30da24c2a148c0e9017e009cc5c82fb033a0814936968f05b50976074891b13ae04744a689b5100e5d940b340c3a6fa009e06180270f3607dcb85895901de525412cc1511d11095e0f2988883131e6ca0d411d81d2095414240c3804e07e445c8252804f07ec0fc932b018604740138a1b101625ea013c189023a009c06181fb03f24cac50f825712fd062608e827d03f203a432d8253012e0624aa989131712066e3039765128d062608e8537123e4b0208ec11d018625740fd81f92656290c0138a4901d2094c04b8189015e24c44969552831307e412980e90cb625740fb89492ce22e2407785f7208904760fc825303f607e499580c30fc6009c08e80e9012e06241a4834d143e26e40cd893112ea554c5178537162e28820cdc1fb03f24cac0578a090a920c0c8ba418983f607e499580c3023a09744ab832701d207ec0fb82052031009e08e80c304ba07ec0fc932b01d209fc14082531262025cb3880270fc606244ab8327040a0c0c44f8833105e206494d82dd0ec623ca0c4c1d3086a03a405f8349040a0c0c44f8833106e20bc40c87d110b24a6ca4680df292223cc5098481141a23d43b097df0cba0962013c28103f2094cb38843504fe19e408e80c304ba07ec99580e9004e07dc521895d14020c9c1a58205203e3e042c888bb1186483c3f98209202a208c2289017203614f4a75411d818607ec0fc932b023a066c0c4827f13be2574500834b137a0c4c49989de8337047406181fb03f24cac50d897b1016290a0c4c11d018607ec0fc932b0312066c50f8a4904af0d2c12b419b823a0624061825d03f607e499580e90cb6066c500832712be25245c485f71271066e06181fb03f24cac4a689dd23ca1d9a0c4c95112b904760fc80c303f64cac08e895712a60d1c49b894e823b07e406181fb26560d241a689dd126e26e2061c1fb03f24cac08e80c3033627744a9818913be1e54148879904a6025cb5b85370a7a)))) (q (q (ReplayFast.packedGroup 6 0x56a50ac79b0aba1622509c30f2b8928462e890c2941f06ac1384a0d80ba01640e44a0b82ae094a504c7150b3a1b1a503d323140b574c24b4a01939a062c0e449a186c20d7c4d0828e93ff1b6c281872090770bf441d49fd812207224fdc0c10cb2510a4c1c42f085a18ec29844ff8db613fc39241b5836a260a470c1b511c11d3e0da874e8b4706d42d149f9836a5dfa067c1b5019d27de0da986c93eb06d4afe49f3836a610a4f8c1b53125006e0da801a93df06d490b4145836a0512448c1b5112127b60da97f693d706d4bd749e9836a57224f3c1b52ef127960da956693c706d4b9949df836a591a4eec1b52ef51a560da869493af06d4b9b49d5836a4de24e8c1b52f1527360da958a939706d491449c9836a56124e3c1b525991c9e0da8726938b06d4a1249c3836a51fa47bc1b5290523560da88d4903b06d49874787836a23da3bec1b525e51d560da87548eef06d4959476f836a20722b9c1b5244115c60da92528adb06d490c40fb836a03ea1fcc1b50f0d07260da81c8823b073c1a6976b0239071e18784eb2a1106f63d084fb2f7506d60de8e55029e06d20dec1bd038e39846f2821f1b95071e0da85732b2a38f20dec3f907a20fe40de81c71fbe372a0e3c3f90712071c24f8e3287f30fe472a89c31c910fe67158777036a1dbc2b685710efa0fe428688db02b21c7a4e1c7771c5639a40da952f1c7a12e425097f909b61ddc734876f0ae21df42fb86ed0e3a35924dec5a90b42187a4d0cc87040a2f9a4c2c4e31ac91dde71581b51342396446d94e71afd06d66cb8dcb044e06d40a88e08836b39546cb8e09130a06d44de87770ede0b4c3a649bd837a059c4de81bd0ada15c44e0c4eb09c231824dec1bd0ada15c44ddcc5b09ca315a4dcc4010bce18724d6c26304a525de2d0861c836b0c7c4d689b90e26186430b8dcb036a071c4bb821d274a37720e3c1c71c6e127ca8f8e6c838f12b42508e2e836b17dc73481b5094239220dac1bd134239640e3856d036a15cc1d28c5b18a2317407994fd15c526e63b7877d1cc21c74a9e8d5e930b26b470481bd0ada15c468c831f130926ce228921e935b0f3c1f183d91cc226b471e4977837a3f7a3c2d3c704ee4c5a0e1c5a90d8d06f63c281c3137206f23c2c1c30ba606f438989bb2b0637ea0e1ce691c3a0b246e541bd936606f470b8dff059236ea0dec9b3137637c40e1877d037a48bc10182f723b506f62e989b3137637c40fd87850eee070c3b781bd0efa476c6fb82f7068a39c44bb824b129d26ee70e82bd1b9526e6730922f029a54f24daccf519f6137468249b3936a26e491782fb0efa070c4d982f70bd258442e982f50d3616ec3bb81bd179e37da4dcc2fb0efa070c10182f7136626d64da8dd7058a36f24dbc041023526d616382c31c3d26ce17d91db1be636dc15b8dbc9363179c1e649af8bd2187a103c327040d26b62b885732fe926ae9f98d2c9353173c16096dc8b370c3c2cd49a797662ebc2728bb6934b17349ab90c29347139c6b049a18a6e1ddc3b78750933b1b343c58a52933326642a396ba93332e8429c8b9c932f13ac98c499586361b74bad87250bd24f2494190df25851c361ae856d0f361cec47046c38d761c822f0ce130bc106be188870d2c660bd43b481ae8d771b0c35d85ba932339c4bad91da931f173425784430f6a23924c6c7392b75262e36d872093131e4434149878a9242624c2cc3b187a137461c498380be55c24c0c6170c2216ea4bfc791274125f60bb8745294a125c1a1497b8a165d524bcd0bb216e128c857497784064bcc2f4922e85970b2ca32497581aa00ba4b9c24b28c216ea4b8c6992baa4bb24b7d5b708e65e124b6c16103a260aa4b5c1d526a125a613b950292c3172c420895fa46a5fea4aecd8b076125662d685e90bce018c01749578c2612c439e817892ab1ce43a649538ef61db438f495189ba5a9a470c5eb2e6921e637d84b310f223823f0c7e10751006e00d972e929f006cc32494d8036611a4a5c01b2f39252600d97b08e7b006c39e494780365f1a0bac01b02e9251600d9448927f006cba7493b8036578249cc01b2be924ce00d97689263006c9f5492f80365e32496c01b15f524ae00d9786924f006c8de49218036593a48fc01b23e9247600d96389237006c88a490180362402038c01b00e1244e00d949e9223006ca514909803647a2481c01b27a123f600d8f7a91eb006ca2848d580362d8a45cc01b27c9225600d92509047006c992475580361d5240ec01b2569206e00d924a901f006c943480b8036479a3f1c01b23d500be00d802e8b77006c2dd47bb8c0a52b23d8d757266d1eae3cc868a8ecf056482246d38cd2206a368c21f2369198630397468cbb172493146479f323a8c74545e1851e374c1118db88b67186436d84ff2a2515e6793821f1e7d14ce0dd8ef48937074c1b6438583a20e121acc30f0f750cce32d8f62865f1b3c89b432b8f165ad217cc43b11a90b6e0eb92608517074cbc4411f823e0a2a16cc0c127790a4e18a980285231e54b42425d8e7214ca11cc5cd2a4507fe045882283db1b5cba141db81fe5ffa0d5c01b04aa03a49a3419b83a24b2a0b2c54b2dc9048e06a966e823b073cb1840f78f1e580a061d00b043a3aea013c5c90c8d006600c8537033604743cc802724ea030c9be8aa70e62) (q (ReplayFast.packedGroup 6 0x17cc51747bb8f161eea3a0c93f127519b63368740826304c49e749978f1a265a802c03d2911145e22785168f6313e43d84e1d8d463872801c3f52fd53fbe28e844b0b3e10c401285a109313f7600c85ba8efb080c3be4a038c5e280a7e5c3f52f353f263c5937482130424bc94ad78dce2b5a48fc1fb123d01c600c8070921358444844fc7803224827d3c4732b6d3e765ee820518ed2a0621a8a80855361bc874416f82de0aa23a1c0190e85166e2cd8c79060e33d27ccc31324e53e56c2d8ce29bb3376422b4dbb9b763f8a7c5c2c9057e3e9a7c2c31305a93dfe00c8902990f321c0fb82f0976f2edc3104f7b9ef63aa41868ce29ef73aa461346a58d4a57549634f7785e20bdc0fd8a92926358444984f7593ba1352154c01905520d12700c1070391253671383d11c011b0e306879f129a1b0a7b4c4e51a81268e4d18d6e9ec743141e890d29eb700644884f53971e0c1c5b34b7996f23d4c618834b19493d4eaad834d183d2de65c5955b16f13d363c796ee818b2d240628baa9e8744ec7e1822b1db93cde6cb87529e5f59ac0b34f29b11e33542758cca8553092c15483428fc71f8c26a474390461d0a63acbdb040a31d2793c93926253c36048824e93e71b34c1c498589d213bc4c248f791ee27ca785c915025e140caca815a9df71b6cc384ef590460fe2550caa107f13bce49c87768197601c0f08a0d01964a0a774c7990ea13b868188fc1043a3b6a76fc2b506453b66049842c9da728349414ec58c2a16ea75bc78d0d62583c4cb4eb38d2a3042756d5b708053aa6184830f02cd3a8e49c93130e2239442b94e998e720fe274ac7750ea128fe51f8eb286cf1b343c783671baa60e2748ce91044e08847c14e919d22086c7544e8b9d163a547e382271dbd3a56114822d1d213a2e85e8fad04563b22717ce2f1f5a3e0c1118fc69c5f38bc114821b206539e647b84989cdb3b7c1eb8ed8922705bc4894e69a25244641e8910a9b130a3c6c4822104363602730c21b1b8d1ece31387b29cb31724b894d89851e362410e8db89cab56dcc434e49a9ae48b271ec20304261df6147877c8b57543c35f85aa9c730f4471c4e3786fa3a62719c79f0d0e1c2452143db87b63a5a717d023043e42f2715c019033201044a24e1f8b625bb270ec33b020e0aca70bc34502de295c1a048f1818a23c255bd3b925324aac55b4aa7853a2a9a6a6c9991a9a35042a08ba2933361e44cc4d8b9a1a362c68a49e793ce5e0c2dd4e13a04a3ebc10f90cc9c13088c1148f849c07086c82d4dffae1a43922bcc5791e3d362e2728d10965f2cbc6c54dfb8032253c3a64df3808a27326f8c7710f061a2a02fc05f025e0f326f2c76b2a1937767698e949bb310cc292845c9baf3f647f183d91d2d374e16994d091bf237c37b4dcb8b9212bcb894dbd81f600ba640ccc906065d6c6404dbbab563f326dbc6911fd536be78382271fd136966d28f429b5707e409e80fb009207240318091005d369622091d69b2f25542b14d8b82ce0c3cc264d7f8d460b526b2c167311630e26afcd4122ea3362696d2152f09321e54982f498af2a4c9f0455388ba154ca944c3b8f1a4c74a474c35899a0fe23a1c6410b750ef6a9f83bd29351cfe3a1873f13012f3e4e49276976f4c9ca4c4baf8f161bf248ec11712392d8e3bd876d0e41042e08592309547179cbc1457186ba0fe42b88aa2966f1dfc0e084d695f746ac78383df22c52ae69a7871f0dba086227fc7a309fd2ade0da83cc8843108490a4ab5836a0f2a559c6950d8e16743744ab1941a0842557ca9307f12ab602c8216955706d41e341f38dba0c540f94aa98f2e2742553c31327c12a963be821695471cfc2dd4aa1a8561b8c2dd4319834a0c6254fc1a307192a761b088e125452a6e28e9528953323dc9754a9791c20f22549c6e50dc216ea547c80b039127b63cb825501d21c144f6894e951b18ec1fc470f8e0a1c3c1fc4a8b85823cd24e2c9c523bd2a2604680d8950f3474b2b8b92950b04fc0a581c895073cdc79f4a818ca249fa53fd1070ee607ca53ec0190f3224b43a64a7bacee158a53cc7970e9929de3b987690e3d29d60ca818f039129ce28586e885530aa42dd4a71a2323b6c1ea910a94df24cc3b74a6d82a605040e44a6b85c639ba532c14302aa0722260c945039112fe07f802e81e303c407581c8834722944508881111612fc260875f03461462531d527055a04c430d4a6182ea14c252fc5a7049d186e01682f70bca186a04fc039013d13c6bd384f094bb1dfc3b8872094b7024c04789ca94b33f8c8d682c12141295e4e282ae92af49ccbad85e50c41008600f8021003a18344ab4a558d0e58b2529c63b086514ae29585328fff18bc3ff4a4fae120db250ec303040a2872524c48105b10cf619e824e948f1ce40bc4a4386ba12c41fc4a3d9e56086c79d4a3982e628d60b7802e94671c8436b82ae9433011409d814713be286405b818b103928c6b7e95f8945f4a8cadb4481860608142404a2b922203ca512c35f025a07224cac31b0dba142c3cb98710e42184430b894f0ede19bc4ca4a23aa2e5a02510c78d03aa01acc3d4a1f821e045c0d540cb83c2032c0e44a1d84665c1c92e46ff928e1bfa3a0c4270e825f3423b41af853a06ba50dd30708ad286600c89df008a240c05b45898f3615542c44a1785a6) (ReplayFast.packedGroup 6 0x360275cc21d1d71469e2e794e5245944fe6628d0506922f027e8d1612346129c8db482b90560d4245bd10f1fa222da89cd1a7235a12bc8ae510fa21e44e2888c6a328f90cee0e4833b21f9241e5da8b85158e241c5d44fc596b231142a18c589de33bc49288fc49ff7283c1424fd793ba4bba7e9c22b1db53f16bbb8fd69de33fecbba8fd29dcf3f1475391109d5f3abc77384a51de1445e62c853b1889429e9318c490a72312a7e8d0a7095212ac7e88fd69a9b09c414248d191a25ac20b2c99902ca3532887d10f095212ac88b510fa27e12bc887527db0ae48941915267985645d462d5141825e13543b592668d43545cb4086a0a27344e48a084ad22211a861a0833f0d425752938c6070cfd494e303926e977b353429f854b17790a5614a9252a4db1cec4fc50419fae3bc410e9040a4cf1dcc3bd8aa0a4c7151429f8c649f173e2cb405261a31638924d1c9a31a313e2ea8b92c6916f3e2c45b525384262ac470e877c9f233a847ff82251f21494625784a31fe1492e04e80e291a3234433f5237ad0255fc963522f9a4e0c8a854c03b1e45418e83196629f173e2c7fd82bd2151429e85382bf312d429e85382bd1fed48a63b9877b0efe2a82911c4e918554886a3d87bd2291268e4c289a2a2fb346480f4a239446537a743cbed164232346a288071a8539de73b822d1e492bfe57f834915a132de66f8cb71745192e8be864a948f084c3be873b148d315e2ce85a70b52389462b4a4784060a3c109821115621df400e801f148d39fe7438eef089239fa7fcc227045a3fe26dac2b7058636d27a9d1e919152dbe7a9830f06062dba90fcd5109ce351a90cc78d2b1a485e3c686f4a3f7023454251f5901e1d328f7c1b50392023401751eb9016018a8f4ca9324e5479e2f397fc9e9b2e447a68caa815b33246858b131a2a34340568c36a3bb56b42c851d78a8e54228ead19f1bf927f604689fca3a7287c13851c59ed646ac9d68fe2a38303fc4f251bf8db657428dec3cb156a00740bc4027895e009a8ddcf09094e3bfa8d0d09508ad452e36c914aa33f36e415e8deea33b1e7c00c86b90d7e208c345519b8f3e006451789e4a31304dc8c4511da216447421c912e9aff35fc42551998c5e22f2775c4471dd5009e01388e4a31b065c9ed518981aa59d28bed2370725428600c87992141009e91b80269d1f00dc01e8e8e85474be41a082a3068a00bc0db81b900c53b2e8668ecb04563eba89ec2772b6d0886479822101cd43264ef80b69eeb0064407931296632e7466c834919652ca68be90c895472a8c2dd89471ee922f62e588bd2459270659489c11662138459e5133a27e443c25391329667092c2dd484b90960b524dacea913760c344da49c189d61374599444d889a094a4ddc167138226ea154c2a921891e0600f913c899f133c54c43c5af0a0f12342c12f15421a143bd97e50f013f0e02489cc9f6f3f0c7db51818a8e4ff2771c3e31dc52ace55983f88f4f078c3d39278a2ef04bca279783042d06ce0d981c102b545be0d89352a2db0efc031516b8bce2ad28b4cea919aa0c346124f8d9916166c27484ed1f1a341279fd35b081139ee73d8f3f04563c7a4ddc9bb02cd459e2f38410a2af11d406a93c6a2a727242dd514f8baa4c5a1e2d5d3078a55dc2f782f6a29319d48a4514b8db60f2a8a4c0d704e1451e1fc88e10dd144f600e817914190bce54982f2a27758649725137806e01b2892c5d30c39448e31c863d0ae5281650294de916322c420349bfa20e1dcc4df511fab6e100288cc0492e71408e10e90229f4f3e9c9a15115a1ce3b341158fb2a21b0b2485a5109a8ae3efa880ca0d278d17c6380876e89a348943de84d109a617c4ae150fbb00a0844adb8213026e5e0a85cc5e70c3d3f0ec398fc3058a3fda7dbcfb721720b2487d50fd82060ac26ffcdff218943de48d846ea1db2ecc6788349197d433eb58836d2cba35f2856d0ad1a39430e3608769220d148e22e84570a46294a85dccd50c0e334a856d5091995154e2a984568da31b4482650a192421a2a0b2c1651765427ec0a86070ff2239c5d74db79b6e3e8284ed1650582425a83acfe1094e3faa14dd1a120ea463c14d90a09fa30af484e4fcf9fae3f442508fcea13712b4250910ca133541c239509592d2094a29ac1750a6922c645895b69c030ac4b0d89e48207040c700509188a611d4c3b508f8efe1dc4392508d951a10aa352c6a523f1405eac785af307514ae29588f6a01b403480b5081951a10c231dc6370c761ddcc06506d9f9a603c791471f8f2e1c7a835c2c7298540a681494b29d331e7474c4a8d8c6e2a32834ca532aea2742833c51d0929418e15f82c91f412a964e88aa493cf11c4237947b036206fc9c346858d0a279a82ec60b0c12341a557c35f155d4146adb83fe9b1f363c15949098dba242281dc5a70b3e16bc50d50358dca4f22819c5a70b3e187a818c16b1e191da63b987690e3940968129502a057541cbf79502a0534914a9b5025afde54a254dc457153611724bbc5a912ed4086304860b1785407e8ae8ea71fc5406e48d8474a02f34543038d12a01f2e943038ba696fb181c5be500b9976401e3038cb891af235c8fd94ea94870b247534a2f8f3e290a4cac35f132925b629e896c815b1384056427b836209ea501c447140527ae04289ea9277))) (q (ReplayFast.packedGroup 6 0x4c6c5d7436782a20d9c686c28f1cc23812293c28f1b8e08746c9436784ea053c68680a301520064405815101e24a641b3850915561c442934d0d82a24f7a1b3c27502a20a043118367155703bc88a4367829e0a04311929902a2078407992ab2d3a09f47868019018e03248ac84fd123a2aac9ee956f2e2e34546648d0b1a1a418c80683669e1b078407992ab1e194a66057827527ce053c94c53898ab24e229f3c14f02a202bc9efc1e127724f7a9f2c01912394f7e88a93a1a2024ac2786c1510192031c140862304fa136c00c850d123a3c349d093dd965e45a41e2956e9e1b032406382810c46012425f92311e194f4e11482271dd94f466048303184d4336a60830905fe31e2856d0ad21993c3674482130b3a5f22299cf0d04a5149e53c87530a4e158a19ec0910a6618f419e5063a0c630da810d0211732181c5cb53cf8b5a169430f4d21a9fe348273cc1e1120239e23f5c7490e8e14ca32ec7eb1fd23f3432e8e968fd73a9c3f58ee4a78707dc030802ea7831d4c99596dea77b175cbe4503da07a0aba9d2c1e11562032c2d38c86a6f7588cb1650f199a65a9c69750ada206129c87841c38b3a070a352c6a52461066e2a3819a950f2a1c8564d1bacaa2e2a3e0cee124a21f0493d8d1b1d2d3f4e8968fd31f81471e3b59278993b32745bf4103866e040a620c77118811ffe21c87fea2e74a8ca638410a26f3c2474b82c11d851f0689b80370f8140f6b0d8a569cdb39b46984ed9843640f25dfc5251db103161a6917522e62eac0628bbf0cb24dec7e45173869a45d45e04f7d9eb603ca55bc5e7156d3d269dd8271229259426d2cda51e911ed62e687b495574ee494c8aaa9ef345cc7ab8f7d08863de28b9d17322f211148e351738892111c8b953a1a236439a9cac01911714e4e8e79507229140062e285c10b7e4002996c7770c45446e88d828320b942ee3029746a0bb417485d511b9cda4e4c9964e6d8c16181c69749138ef21d320b9c17312250f8e73683e307b2446a9c9c6091a614e36b2d8b8ea23f4f2c88f538b925a2bba927d24f05ce5fba97dd1df14b1295e97d8a569307260c2975387810a03627a7c013003e0eea18cc3191e9d44363be82189ce744346184a35867e39cc51a53818292011409e811521910cd60af8334a6f31bbc1628166a6eb04343aa536f936210029b6c2231fcd445688a936d1e0a08a474b536d845a089c7f353678082100280dc08f20352ee627584e11771328e5c3834b19454d967818fe5045646ba8cfce25057528062d78a00929353d44a44db59b6a467a484c31512114d5e3c8936c84db016413651bf8f4246fa74cc35b1d3112fe0fd84bea1cb1434b914ea38f2250326d5c14d1b55298e34d8a62877b16841de499d8ad226724aec37b12b9286e00c8ea29403169c50d4973808a2802434c86912e5081e15e82069d6f13ac75b4dfb8f2e37ea6e5c4431b9530ee2778c3a9ff343947fc8f02a6a7195432b88aea6a319d4210c3bb08414d3eace82ba87770eec98153499d0208ac7b742ab81fe0aaa868d08921a144467d98ea721890aaeace911105553e1e2568f86a13342648a45347855e0ab408392dca22f1e6c2aa97caa14f429c88b8c5aa68b3894ace812d13e14d0e1db91cea68316a43709618a67f04ec039801b05091d56101828f0ea94cb66be82831a0d4c9603b8073005d48a63b59228a21b075456f42c5a21a624416282c71f813ab67568e88a63b3fac7ef91648ddf1bbc98e9686a6431524c54510db12244347d9531d8de21bcc8db5319848638924dcc9b908114c3e7d68fdf215d3c5e0ea95fa9d5f3abc78b416f855e05bc1564671861e0c1c576410382060aaa1dcc3b90ce211ba6a3c4eb09c2351a986d47d2c3d4c2e90a84710ce20f2a965c4732b6e4b2a60dcc1b2ab230b2984cc13185e301c3f08c2c84db09b41084aff95fe2c42966d2cd06454c0e4ba8474a13b42747e652fb86ba0aaa210c02f12ea1082690cd1f0c0e348297ccfc103023c8a4a4c0191b8225227fbc79b09323fda555d56515551e063c0928286730ce48e052f5863e47324a3c9472899279ea8189e6a5e71cfc1a151eb9206202c09150dd8d9e139409384c52a921b2a84dd1eb005d346e5218f089a1f07442c04b958f1a1be229fc53f1722342c2a08d0e8a7f14fc68d8543172514fe29f854b17293da684d90dc986b277461a41998332462c7864c159a8a3da469e4bbd814a02c40174999982a30941a48b5482cb26645de8164a5e32f241a38bd2a5bf30ac650834b17094b365499052a59711c423780d52dc54ad62638496a15742ac5d752a3aca64a8c1ee83e31dc94a8e8b083df1e09416e951905aa5670e9caa8505b85923c6e78d821d20b54a8e164929d8456087c75a497581a225d294ac05908e940be6138b810696327a76bd02f043a3b5a943cf09043a413a5b8c34716e14a168db916507c23c228bdce251f0122460818890a0c733241a68b90a0a7509c1914ff3a5f63fca6bbc4ed09be35da7fbd22909a93ea68bd849f095a3ea27f6cfed094e3fda7f8d76505093ea6829821d1fe13e0683196609d1b3ea47c082251d19459e8b3861ea4c756dc8225015832606340e44f8babd63e2c9124ec19d82405410e8f9e986b4bfc28f8c351fad49467e69039043a3b9257ccb07158e0d2457c4d81844a) (q (ReplayFast.packedGroup 6 0x29763d5879900321d4c62087510ba61a5449c86c6945717544d74a1da97a4bfc39a874a940324ac3b449f9a06e3e0c1609012899f133c0e449b98cb2196c5fa49b18b4216746ed49a3848648824d0c16126ed266620687c910ce4e424c2d0bb123119ee20693908a2319ec288494da6d208ca49bcf13106e1f4443695a901c924463c8937f1f91115620e845524920ee41cc873c91734dbc2044815a1c63d8c88847c185f6086c51e844720711a7649f8a788bb318bc12045bda1963a9c7dc45538076313ca0f4533ad3e0cca266d16322a210f48af4491888646421d1c76d1d290d9e07380b908e90bae037938085370fe417389f883cf268c68c89851aed0786089810d03f200bc4a291fa83bf39bc94a821882e7005c00f807a81b3014406c412987be0f4477b40f385d6084a078d3db231a077a076c1cd013a0612075c7632b79036e3cb8e9d24da29e2066c4510ea5032e2d88d1a818f17ac8e140a38d9e42aa03cc4cd0bde1a74374406f850200ac037828f022a043406380a300ca01e40a6814f299a394471385e10bee174c03a8c97122a4ccc6c880c51cc22532064c71100e9031e037835d06be00ac08a945506b60a040518079029a053c52e8623165e383c6f78e1502ce0b046dc407592ee3042037c0a301de028c03a806f0056078409d810d015238aa051c02b0156028a057c4ed02cd02a67ad9014814700ac0f080f3018e03247bf402b83c20a04051802b0ee20a3c728921b015217dc057806500f2236c4de86231c4e032c52e85d3192e245497780c5129a086c6dd40c5851e0d7c1b0835b134231d406284dd093e32141818e0a81970534057c0a903c2028c01581c105024e943b8891281530784051802b0ee2486c728835f06b602a403c80af211e3e3470240af829a02a6015828f04064112048cb711fda3f3a015c275012202a488c80910152236c05181e10252056c04880a90baa236c0f09361015e01247be8091050202a42ea827d03c2012440992c3278e046c01580cb1f8603ac06680c701fa4bcc129941d06cd032ec0692cc8153024414080a900ea01e49e589bd279e188cbad80cb01b6043c48889cb02e61b0442540db993a02a2065c09101520a0403c93cf206607840a080ed01de14ca062cd1d17ca320c50e8cca8153028c0f080f10122078414080a92eba0a6c04880a30502188c97492e50e2640cc4de81e1255603cc9bd932d018e032429195110922104448a96cf24a249fc9778fa91a1502a613e81e101520c7c14d82810122028c20080a9063e078407980c70c2e179c38c8ab724fa4ba492693b924ee032c12940a98122028c20085e7050249dc88f83cf03c260244bb980d137216f409480a9021e045c51580af1172012c09183bf25024bbc05180db2d9e49447d487c08153028c0f080910802447c0548df301e502a6051812925860c8c14085e724ee0e9c2fb80b90372033407589b1133249f456b96812f7e0a0417d92dd27122a043a98537015203140b38c27038e312a062cee12d9e03147ca40a99a6a350c9468d40812302a403c807500de07840f389db074602bc2d280ed0121079e0548553014603b45188a9b0276272c00c80a30152280403a806f03c236f404981e72429154e2a98a9b0146176436087228bb302a403a80791536176403781e1102a276c1d180af0b4a02466de80911395205605480751536176403781e11396043c40a89371b7a22e4048c09104a52406178903527c1205654d80a900de01e42a9807504fa17644e5813b03c2322c07780191b7a24040b980931e7220546648d150a7e3d3264ec07503c203b44e64a9b83c202a403a89cd01da02a2299c1c902e614ca500c0792ad6167403c95192ad658a42d385a91cf245022a9c14d01510a6e0758df28153028c0f080a901e304a40ad40a983c2498c13a80a922b25f24057859d27723b4c82240a981460784094827524c64a8c2a980f1015e02a4075825101fa273497a82b506260b3482287bd042617b42d385a92f0611d494092ef2f7e346414d8f428aa707840798553022e17660878f5a8aa74ee40f080a304ea154c9748ab12089154e0f080f301924ee495580a3254609d413e92630646154c0e183c91da65efca278c9c8aa70a040f092ab04a62a0413e832324c6028c951801904ea17648a2855308ae280454d902522820b8c68c8a3ea28b418c8068d151a1630dc3589144a4c7028c203827524c53df60878f7c825304a409593952d394e960ad8a170e26070c93b52998e763e1e3cd874c9d5f1d1c2b94c9d9a325be25b8cf871f9d2aae47083ca933357aca4c83cc8cbb138c141452793320eee64e834d16e10d9e30896c30eed032e00c92ed14be47d2051c36700f2149c06580a302a20d9c1fb8aaa81970d9c05183f702a2006403c81e104ea03ccb4e93b9018e0324065891d00920e6440993a51d11028e00c836703c24a6405180a90cba03346f980fb123a079c1dd4ead9d5e089c778465d82a24a64054836700f20064051880b015e142c1e7828101b64f7415a891d021e012c06482751d5a60344ac92810cb94f7694c80a927b9197630e85bd0cba0aa6154927b044e4f7eb708fcca7bb078407589cca53305441b3807903c209d49dc9298a7432dbc932905681970d9c1fb815100f24d842ce80cb1d114a669d08eac9e1b) (ReplayFast.packedGroup 6 0x29fa58acc9f01be073c3c7830506da20dc4548b1519564f1465b899719652c5664f830501be073c3c7836d1066238c3058b3109da03da199c6c1022229fa06fc0df04df01bc56240df9702074c55b80190666248413b90a1168a02fc56b8cbb0f1e0c3c1b68833106e238c3e88b150e6e1ce49c58b9105b201ac5cd80df012e09ba58ac5f726261a9c37b86c90d9e37344e34ad780321b04793433397022adc199830f174e14166938ad686672e0465c879316e62adc48c883511960ccc65d8b1520162e8c594868286670ccc2fb86091722430c2828ad686672464a8d83331735063e0c790c286671e5c3608835119620dc42c8333168a11cc58b8955081614dca3b8ba096532ca49d98b9109da2cc25b8c6eb0cf22adc15a900b061e246441988350fee232c035821503264eb411a4b298dd61d8c3c9867920160c3c37e8dd512312c662758b30962b32ec33c81d720160c3c1ac9533159645d45cd8b9f172214dca1b8c6a95af1b043cb8f36956f40bc55b8b73068e2d5a55bc349069a305a54dcab7153632da55bcb81193e0d2c6138509063e26fa54dcb810aea1e5c64f834b184e1b0479b4a8f817e29763c684ef00d638824c9c097257d264665b985b2e91257e31693ac92b3172c01c82c312be1fb4916493f9dee089c86a4913963a2c542728b18902b5f5c0f347e380de052c09f90c88d3b4c9c958469780de0fd4aa3466b80aa4eaa31fc317050915be343930280f701bc03d423b8ba61bfa0e0c82906a106fe9cb86c710361a643f14193a7322462062c73727d902c601187aa815725d49d140a991fa596202fc05f0bae008c00c935b009202d42b0969123fe50dc84991d900e251d422c82530c7e0254a818263015256241f580ab23d654a2055c5d7009247fc9ad85610ade1a5c9889446815311d42fa95290d2e4c1a038c69b05a24d1202fc7532f2a4d842cf80490326094c74e80230f56017c0df81c523c251d407f80a900e1017e3a9979526c216748ac818d0326094caab8e9d0046485405581c102762a1402f840681571d4c80a91d11225008e0118191018a02ac058823b1b3e029405a866b022a01d2335c0190e22286440593a48c3709446a6423b8046064e0cb875282331dac4c9411180321a72011c06f0046174c3a982530b3e031400c8d9f00e2405408882450226202a088c0230ba61d4c0628d9f0b3e094c0389015050a04f4c5c407184ca064a011c071029a0314011862300e201bc00c98b9267d01c6062806f1b3e094c011861d0bce188c038823b31720a1413282450c36582c30e980d003201d437f8119022247644ac461bb1720a1412982651b3e1d4c80a813f080108ee062862300e205442004193a3c2618c1424023804601bc0628d9f0326094c0388019050a091c131826504ce0914499876f0bce08ec37f91d900c6240a11dc25304ca1e5c93a80c526fa5e543a995070a6e04543354193818a01bc6cf804100de006411d8a790ea624fc0c9818d13a908ee0628c97008201bc3cb927504a601c400c86c10e261c4435c9123317216ec4c081d902760a142f185e90c36275413286ff132208ec8488814943730c46098e73185e505c61648159e964f4440a466b8bee29e474e873b0e6a11dc540917b189a312c62194fd15c1199e3a487470d82272430e418f803224fc88340718baa5f242ea8667031e62e406283f707da094c0388285048e0914a3d866a8dff1d243a3869522a519ae2ea866700324d8402485612f2a116437f9529288e15ba038c0710ac253ca0c7c5d5031e1c4cbca93608ccf02d40588848831f03140ad979529e5056e169807481b31e3c37b40c58f3200640ad80c5125a1d44989860f0c3209fc0c9818d0d0e09dc06c818f06be38f4958849985a60c8a0c7ceb31da6063a0cac35f02a238f4958415b8f32006405a85612f2a5a4484994370ea2174c393880f04a6179c13b950308ee056a062c79924ea0a0400c8499018a3104a1b83a30ea21c9c3c389390cce09bc0588191031627540ca46678932031413b815a89331d4c3409313032e064c0c687790e6e094c8f08277202a0364880813d256109be129950723c24852062c56129c203640ca87130d8203120cac5d30c424c9c0e1818f85a64ac20adc753286e0e8c393815b016a37dc129902508b1056e00c87990ea224b43a997e700321e643a8892d26fa49d4a1b8c41211a1d4c2e9880f0bce24e499380d925620544a2684112d9e3ac492884911b15036608a88db029a03163cc927504fe0064062877b0eea1e0cb48866b07463a7433486650cce5c0c4a780d904a649fc7bd89c72e3209bc88a40d9850206540c780b1014a3b4c95880d9151d03163d5879924ea09fc9be81d9018a184c30a85d30d024c4c3b9877902b647049f0415b8b4216741408b2f09324ac43de95c325fe55540ad44998b4205cc24c814f21c64b640f340c58f561e6493a827f00324df454d880f018a2abc55b40c58f3200649be827f24ea1eac52e8a9b23ea17dc2d793971d5e286c30c87111c4e06cc03292ff30ae3f2c71c80c4956f1e6400c91f5129e16ec7598621165e1a6434d8e2729f20f3c6fe8db91c164ac46da8fdf093e0ff48714a9b850200642d385a90c1a17940e185e90bce183c39392b123d205cca3c8b2f0932059caaa8b2918b630e4571832f1815)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x521c09784d507921decbd240c58cde0312179d317301a0bca3bfc79f0e411dc6a1b83a30edd06fec2b81be8d870404a68453586c20d6c29841958ee21de40ca874c83670544958419580de065414782030f0607143b8835b0d16186a0cac06f03661c4c0ca8d88840f080c958419583661c4c0ca80450d2e2cdc10341b3832a01140d98697166e14d410341b3836614d61af91db051e080c3bf835b05a6414a0cac7790ee20d840a781948a6301bc142420786b60d84142944700320d7c8ed8779008a23c42988207003a48ac053808b278a14d46e3828f0ac6059410d8e108a63053c728835f0efe0d6c037810f020205ccbf8897b278a2cbc8ea89ba840f01bc47893db06be476c0a78e511b3e1de43c187710efe094400c8041005e01cc02b944d288e081c28b94d1102a1904361868a840f1de40dd8531003200bc02b828f0f061dc4981868b11b6389c6e384530ba210cc313821b1bce37f46f782071c1523c60a7814702760104686818b021a277c447480980aa12fa398c06f2fc51c7603b861e8d3f2cac9fe8b06896312c43988809027a044c08689f1035651d418d832100de477c8ed869f0e3a1e7c14244b1901204f44f88113021a06ac190835d00de006438482850962271a447c01911aa249a404c88f101122d60b582ab067d223e089810d0e6205ac1ae81d900de0064bad90df144a28340d5897515124f2c96d947c90130454086873100320d74a3a91db055e2d8c2d485a10d3e1dba3f0d1db14651cc60b5835d0032043408a8113150a06ac4ba87e128ea1e5ca20873103c20164bad903c8fc304340a8814f03b2462c3aa92b08f77382470947318f3e0d7434087470d721afc3818ef48cef0a1c99d45ff84ce19da288ceb92011141615e8ea68653518454942a185424d0211fc00b009608fc12a928281e71dcc3b5877d01e50b763b582e714ad06169448fc882432adc06f850506aa0d2454d8cbb02420bec1898c710d9e061466b856b05ba32e4805878b0cb23f2490988c90e62238c66e8baf0312616a16ec0df0a0a0d240378b03030a335c55b8121062631c417d81cd153632ec13b86cf00de2c0c5ee8f9d26d6202440688190fa20b7419488f10f1a337c9e28cc900d64b420c2c0df0a0a0d2454d8cbb156e04841898c710d9e00640c287991242428413b85111f3a2bdc14793c527525e0411d4185956e037c282834902420c4c63882fb00de2c0c0e68a9b197632e4805878b030a2f741b080d70cea17fc664832f00d6337c3cd81e503122cc447b8cdd09da15043f0959719b623a427e9487105a317a2ffc0df0a0a0d2454d8cbb00de2c0c0e68ab702420c4c6388cb9201606145ee82fb28f611cc910974b074e541c66d90dd0312337a0c2c78b00de2c0cb9e92110f75048606f8505069201bc58181cd153632ec09087530a6e17fc65c878b201606145ee865b2e7a36c43ddccc92766337a0c2c18501be14141a48a9b0bfe402c0908119156e0b5459893610f7649cc4258c8f29be25dc85647bb81be14141a48361030a17fc0378a9b262e1eea0c2c5ff024204640378ab70b42212c6c18f99050a06143ddc26304a6286488a418582422adc2d0884b01be14141a4806f0bfe04647cc8285041604b46c18cb90ea614dc58181cd153632ec0af862302ae094c04b8a19030a4d349498cb730b6228caee45ff84ee0484288c0df0a0a0d2454d8cbb2626144459893c5199213b40f2879912aa33743bc87530a6e046455b90a1266a13f466d87e118e23e642f487808a23037c282834900de2c0c0e68a9b1976006465b827727162f745478cc88243037c282834900de2c0c54d8cbb156e1a9c59885110bfe048465b8af7132e09dc364876311422f746368f9882430d249e2976d0312333466d8cdd08f6150447f8121111d17fe2888b310d4e037c2828349153632ec65c85ff0f365db40c48cdb19ba150447f888f11c64cdc3dd8cc88bff32e435380df0a0a0d240378b03153632ec80589908a232cc435380df0a0a0d2454d8cbb145228b41aa8c710d9e2c5465c878b116a1e6c3a48cb730b61594687923f0a8e22842fc85ff0a2246c245ac8b5162b037c2828349153632ec63886cf156e2cc435e86c50032323c57b93c50312332466e84ed0c1615043f08cdb09fa04bc08790f92f023fda57bcab716621a9c06f850506922a6c65d8cb7247e17dc85048b581be14141a48a9b197631c43678ab716621b143538cb9116a3324805923f266e337a45ac78b0d9e01bc58183550032181461d84ed19be1bd40c488e911ce238c66e888310b2232c2b387310a82319c1d494772e4e22d423c8cdb08162f7432984fd018a0d848a04505956e2bdc2828cba95ef327c0378af7162a32e43c98b1719562c6463886cf060a246441988e316521bdc35393b30ea65d6465b4b29962a401a58cc6eb162a402c64f830f162e32ac64f806f15ee2c5465c80df039e546c48c8cb12e8e136c9d996f1196e54cc65a4b17993e01bc57b8b151972037c0e7860516e20c3c32a8028962b037c64f81cf156e2c5c65d8b1518e20c4c59485f7163232ac5d08cb72eda2cc465a84ed0d9a2fd63c7830f25c52e8658c8cab156e2c5c65d8c9f09de0c3c1414b19965217dc55b8b171976037c64f81cf278a29f465b86a7061e2c64b4b4b29a1422ada58bc31f15ae) (ReplayFast.packedGroup 6 0x2abe3be910d0b7623f43204a57955e295a704c15f066138161e786229c03495c198815f17610dde5ef8bfd17e20ddc56a4dfd95c63174615982f18a11eee3dd8e12956f3cac223904c8f771eec55b4df382b237c6b8c86398c72086c114904a8c734db47c442238446086c11490588af315e431c8df1088e088e7fe82231f1d37c679282231e3915e649184470af118e610d82291e5a111c82c4195832a18e25bec19516f90ba60ca82e8990b06546424a6d832a29b2447c195111d1dc60ca877094b7065452d47e3832a1f8a267c195099d27f60ca89fc8dff065437f423b832a08ea333c1950ccd036e0ca80da8537065414d4aab832a2aaa6f7c195270107860ca81e0956706545594103832a040a6f3c1951f85376e0ca8df29b9b06547574dc7832a3b4a3c0c1950f0136fe0ca8fd6986b065461a4891832a22425e7c195179d36f60ca91c0954706545514db9832a46f253ac19514e916de0ca85b68d0b06543424db5832a451a2f8c1950be136ae0ca90fc9b3f06548b54d93832a420231dc1950c752a660ca8a989b1f06547004a8d832a2a32552c195154936260ca8ef2982f065460b4aa1832a2a826c2c1951b792ad60ca8ab4950b06545424a65832a299254bc195152d1c3e0ca870e956306545584a6f832a29ba506c195141906d60ca81b491c30654470474f832a1d3a2d1c1950b4527de0ca89f693eb06544fa49ef832a27ba0a2c195028927a60ca89e893cb06544f249e3832a278a4efc19513bd27760ca89dc8d2b065434a49d7832a275a4eac19513a9360e0ca9564939b06544e64d81832a481a4e5c195139527260ca89c8938f06544e348d5832a235240ec19510391e1e0ca87868eef06543bb476f832a1dba2b9c1950ae515b60ca856c81f7065407d43f9832a0fe20e4c195039135de13596e89a9b06543cc87391391346e02b93aa9a330b444094d15832a27f41274d0fa68e4caa686c0152415332e0208812926f074c32c80c1126e246265ccf99191d1c668b392a28c7f05449514339832a051c46a42dd82920ce416e81950e320b343bb873b23810b7619c82cd0e32332c0a6825101fe0b7466681f925563fc219cc2cd01fe0b7465c806f1a1a332c31f81950d0e0ce44e34d0d859a01bc344837112ee4c641424cb9859a32e41b88322999b0654343919a999706541218267238132ee02484009973477c0ed868712ed03ae572860501d532de0e681cf160701bc5814cb58d7a1b142dd44c1832a07642604bf5883a11da248c46b08ad0d160ca876b0ee61dec1a291c084030af410044378922465421b91b0972b19a4a3d9156949301840ab4783832a3aca35ac5d51091178613593c68a6b182c5fa449984fe2f7a1bec049008a11721b0d43d08050716be485a12995065629a8df1038a44640ca435f86fa0204a9a435d80de186a0e2c1c5032a364c1fd8df10a690d6e22586b4851f1b3c5ca41c5996a371a0cac1951cba0714147821f1b0107160a685e1032b371c1af835b032a12646df828e832b0654713828f06ba1e0c0e2835f06c20d6c65b9479197201bc129950324fe115c90a8ea71f3a0f3c91581731b1e0b546218ae1181229245e34cb9996a364a65bccb5029a364a65ac21d051d1266389849899631a64a654b37a58e2cdca6f4caba9f2440264ec7470e921df264bc5e9227532164e4872499071e741b78263148d31d64ba847098e71394b8a47ff8b921ffa638c51d2a0d31b621a859096fb01bcaa3810913a92dee0e78dd091f7221c27947b582b2054c90d404f8f6a013a46ccb7d16f51ade2e386b711b223ea62fc5c70c5e5fec45d800fa41a2044348800e98af112c81542e985d22ac240bd29b102e497a4a0c78b12812a26407875092f723148e446b59fde212400a8017202d14ae2e5922c887b023c4ba842e85d714ac8c9843922c210f421a80471cba0bac4bd91a885d710f4a738fe7086a136c8db82eb2346128435a8f05138b01bc50c46b5a36e468c3478e5d006a01bc0cb8dc129a20ad49c086ef0d690bae72e86c300de28641759114887b464c21e91ae92e7156cb40492189425b6a31cc12f13be00aa295ca891edd06ee0dd852a877b16bc1de45ff832a25ca0edc1db13890dfe1bf892083f318e42ff40a983f202a24d0c54113411de608a934486771de419d4a19832a28624f5c19513d50b763bd82dc989f0164c1840d181a25d42620c1d700de3c5a151c019054530ee0ea8ea2985f497486745f18ba617c260bc1491b55298e2e98a628d470ad48bd464b8b92192a2dbc1f923dd16b61ae8e168a5706b429543bd8b6e0ef2015c02b27b50cee351833a8b1716b462b40278886009a237c6690f4a11bc23a858b03620714068858d13ba4204264829697435f7c635841f245218546f24b718aba1d4a59bc31530092cc63538f7496530754072878d31912c6602491f0885710c480d842a87b73f9c1ed8fd8962f3a446394b1589aa134c2f783c895ef039c97e8988941316a45044ab79db23f5254dca9b1fce170c7e64a9b8b8a17448b04a93a5b6619c3204043808601ea544c441232528ce101828f29ea016402e8a7483bf1df40ef4991832a01144bdc1970fc5249e9dd91492e523d22490c1f51b0923de1f08efe826b04d417844a5894a434487f44a5894a43bc25390ca894b422425290c691e3)) (q (ReplayFast.packedGroup 6 0x11c42491cb086a5e7c721444987ae38ec1158d9529ee015c2d289eb129510ee73384af095638a472983eb8bbe372211cc50125dd07167338e630876395c6e488871ca608e471484491c9a1bb471d83eb0389221e25589dd113a1fcc20d8e1a8ddb08e4714856b0ad2177c72984ab07ae277472f88972232236c3d683cf2f3236522efd205029e397c1158d948877399c73184491c9a10ec7298dc90bbe38a422381010dda390ca6790671bf2131c1608e3b0f423a9a2efc4491c9a0d6c2ef8e42887737244438e29095a00ec2e38447072e211c3f9809709b610ec72184491c9a4d2c1608ad4910f1124726835b1c8637242efc56b29aa21943f987c708821124726803926962cdca7444498bbe38a43768e430892395c5e98e5309425ecc4398887089615a42b29159079e13ca224c4492ac12f4e2258bd28ddb15ac3764bd3a9c660645e8ce5f1b2a2f261158dc88bbf00ec2ef4ba18a3a34fa59bc2b502f62c62376c5c71ce9177e22397aa89e315ac2b485de87af15a42b283d70dda13c4a7849dd8892153244ccb370ebd020e6f480831c45147e4ee8dbf25fe132428f83f88f430f543d0485daa8a0eba21dcdad1c52394c2e684ad087508e62b38565047211142578898887710ecbd0885d2a592d1e6d68e57088a38a259bd24529e12b56a678df894bb1ccc6ca499f9ca61e860a78d9489f713ec3d0898a93370f4ca7847a580761d7e2e494728e6715ac2b4804d07aa0eba36bc43908250cee3b9833b05e9155ebc08dc50032174c6088d230dfd124e24992eb0aae3702357d06d0436197e55b90388c6701cc48145b984c6540a2bcd1431e8a41ea232c5d30e2218721f1cfaf088e3ef21d9ce4509250e0617591b485bf2834958428d83a65c6a119c0190356091411942898032044c09d84c0825304a47ac423390160722094c23307ba04a2119c23307b20f5c77642339dc645320f8d3bb256107b62bc87ba837724bc1fc411f906a232c41988190fee01ac30487930cfe527434182350466172c0d380bb0ec618a40fe82df023e0a340f840d183760ecc06841bb81a2119418f8bc906422f7c0dd84b1168e0d340f68be500de2b5403580e905123b74bf18e3307c656dcb6c4289829a11920ddc1ed17ca01bc56a80d108ca01ac1908bdf03a60c7c5e4831b17a20bec5e992f105120d94419883710321f44a1682d917ee2fc4c2b86db0a062cdc75f97e307021e7c33481bb14d9119606884650767136c2848bfb07662f7c14196a706060c245e88bc90dba2a9c08a962688cb0344bb284648b570104b334499937a1b5c3bf446581a201bc3cb846530ce3662232c0d10f2e01bc56a8bdf03a607b45f280e900462d1c4df8bc906120d341b288370fa20b645f884650e4224bc2b989390509119606887970ee61c043a641ed80de07b414283b3aeca03420f6c0d10a1603a430c81ed0b550d9e1f88b9507fa4ac2068c0d1093203441b383b3278a2fea1d9c5b901a20ecc5f691750a9214ec3cc8b4724ea2fe21d9c0d106ce10d42dc806f24ba20dc43687d117fe1e3c33c83cf15aa03a48ba82830a6e136c2728bf7260a2e845f880c1127a5244032809708b2102c23284630cbe0e9c1d9944f109a084c91a85911d6116e606885b90931034606885308b730c3c5ff4513ac023c644348aa684f7181c4a08763175d03461b3945917fa0d9c5ff899b133e01bc56a8bfb03aa181c13d82fb062e0c74a998bd117922fdc06a8bf118d61dec06840d58d9e0d5c30381d50aca1e2c32c85b91f92632ca7e92130066232446780671032238c436811f0dee4e4435786ab0102144c31981f100220c0439940d1862e4c14109812f01a20354039916c81a314041db94870dbe03a40a692ff0202034465d802e84f72ffc5fe860700de2b540ea81e306ce03a48f28bc9061a54cc5fb96bd0a02019403998cb17e231ac1db877b290e09ec1b4ca5b12950d9e0378ad506ce2fc40608be517fe0da45fd806f15aa0dde0ea8a5c86d30da427e8bf717ca0d9c5f88bff06ee01bc56a8bff17ca0da426d84fd17ee1b345ef853583a614d21bbcf9b04fe2ff21b4cbff06ce2f9403792af2fae2f7c187837686cf2ffc5f2836709b613bc5fd97d700de0da4142427b825e134c13d847686d32ffc5f2836709b613bc9578bfa86cf2f945ff806f15aa0da45fd81d506ce2ff43af80eb061a47945e4475f80de1d7c56a43678cd20da45fd8be500de2b545ff878d291e229c3e781d500d628841d383668ebf1e34a4788ad1072608c5ef43699c262ff43d2866906d209fc3af937d0d0238043c1868a8ebf4df4b1343699c262ff424c875f05f6384c5fe8be517fe01bc56a81d30f1e0da441988e305f65f5c27e8bf70d9a182c37e475f8ebe384c5fe827f0cd22ff49be8e0117be2ffc18790b49c03589c393868121421794b6b475f97fe2f947098bfd04fe2f7c33487a51792182c3af834d26fa2d1a3afc06f15aa074c5ff8bc906160da4417881f2b6a59ec364875f0d9a2f441fc8bf724621cec39c828726fa38045e94e139c262f7c9738be51c262f7c33c862317fe18145e4830d21ce2f940378ad500d63c140ac92ae9c2701bc56a8be517fe0c3c4c24a61805e123c5304e1180ea1a1c3c1c0750f321e0a707d7810c421bfc22c85e50e4e4252705c7130c452a26a1b85f51511) (q (ReplayFast.packedGroup 6 0x417c81e9001a0e9c09483d70f5a20f4082800b0156394c72f8d9511f208b42548e070202374c72b42f98002397c08282f907a215a42b2899b109e22240a68e070de613da17cc1e91ca504160068e2880030be40f4800d001638a47298e630b920f440008e43089e395c254810485f3398c17c81e9001a38a472983d10002390c005806f0046252217cc2f9001a00140558e291c9a36542e480010d321ccc72187ad107a23742218e411cad0be60f4800d05f238c41ec8d8c85f307a41ea83d11b3900062b585690b9210e436b97b7241e0ebc41e800083d30034002800b015638a472681e90b3e174c7318e5f1b920f4c4cd884d0f5a218441e86d72966390c22188511cad07a605580051c9a1a640068e2903d20eb46ca82f907a6397c388958702b20ecc6088e07140e479464742f9875a36541cb87ad107a002c17c800d1c520e7c1d9866b1be50ece0058e63004610ea1d6c1e905f202ac0028e4d001a38a41d3800b0ace159401b83d50e661eb441e8bc91cbe1c4473185c914760e4c72184430116395c3a387490a3a278c694846f085907a60068e29029e365401b83d50e661eb441e81e8872f003471480ab09e2266c1f542f9800a39340068e2905f20ff472f899b109a1eb4430883d079e0e7c1d68e571cc61b5c1cb8e42875b110c731439fa96637221cbce4b01550be61e780ab000a393434c800d1c52002c6ca80370e661eb441e81e91cc6172451d83931c86110c0458e570a3a0e5c14b41e9886a0e4c2e48e62801b003405585d7253e002a006c00b008e02ac2eb83cf03d20fec72f800d29e107a600580470156175c6ca81e9001b47cc8e5884d1cc610d41cf8e42800b0034729800b000a011c05594bf28060be46ca83cf10be1ebc0f44005800a38a2006c00d093a0eb41d9848e801b0014714800d10ea218417cc0ab0016539c72b85d70ad6472c17c8e62875b21d44308005001602ac2b58e2929ce175c7318e5723960be6a988e42801b0014055856b0ace15a42448487001a165c1da884f111211442b4856509e500162b585670ad2104c24f83d1075a1224243800505f10eb62b5856910e621dc3d78843075a0ebc2c795448827394c24684a3091e0ecc43987af0825123e00580ab1bf2395c1689624891b123c41e87ad0919123e05585670ad2123c1d98489090e00142c9868d072a0f4c1ea8e53029e361c6d182d13141123e43987af091b394c209c14f14b90fae6f195871cbd0be60068593144e0eba07cd2010765027e9be92c280e301c468c400b882636b4055800b1cc6124c17c80f91bf207ec8ed86dd07d612ac04f42f98826398c2e4800b1b5a00ec055875f05f220f47218871091a37e41d9848e891b36b42098e630b920be472184930156002c0fd91db091a1b74255ce5f0e162a3438587471392253a246ce63091a38ec6d6841300761d7c41e920d015637dc6e48325043e3d941148de31bd6381c1318a6a892736b42098e63088e02ac01d80f91bf21a6c1688dc91822397c2468e3b07d648e410f862f1bc65f146f543eb87ba0f844cf40f99b5a398c00580ab082617241f580f501f23934c1e8e43013e0be21f5cdad1cc6002c0558e1b0826111c2e48dc9040214143f4809f10e20fac247ce4b1c990fae2b385692f2d002e70d800b1cae104c1c48b471b5a159c2b2818107d6153a005ce1b1cae36b40c08413094639342548e5301561a64a658e3b07122d1c3d08dc9082636b42b585690ba252cc2a9883d00165ea2246cdad082600ec1e98898882702ac2098451879e4ef4714409f9c863724220809e83532aac26583f883432724310409f8ad6535490788bb10ca1f1c3b281a103521d742e5809f28864902209cdad0156104c71493bd2b120fb45e844498ad2159458c84491c9a21cc24e88fa8833010403d44139c7602ac714935b086a106472f841329e1112602480ab0ace15a458c8d19023639346fc80f52f2d1066055935b086a236c6ca81e90827213c426889b10c25e84721844b1cae386c2b38565030215421ebd4f103d2368a1d9c69301f212321cfc86108250e5e26487491b250d6e05b813d0292277a0f4c56b0ad25e62041c08b0112020a082c56b0ad215941e884f3110a22243d6884310b902ae7338105015638a425681c59ca6053c0a881bd9b2a381c1138dc8815707146d683d7032e07146d6810507ae0e942ea85a5008e11441cf8e67037a39341ad92270ad61594361810125de01bc3f181951bde02ac0f287230dde35720dec4a7094238a4729804708a2065c3f141059cce041472697b310e2234c3478dc92392386a082c3d7038a36b41cb8e2908a2011c2b585670ad215941ad8849073e16940828d571ace358424780aa820b0e5c71483d7038a36b422880471092175472f839f1cce15ac2b481051aaa13e40de8d5b1ca504169138451008e0e7c3d883b325d6124c290810503d2360a1cbc3d71cce398c2e381c51b5a159c6e4803d083239342248397107a483c36b8e43089e2e82224c4191c9a10e4721851d10a216bc97f4419807a159cbd997ab083210d4721808b00de463221dc4350872390c077894887af398c72b843b07ae38a4221854d07d7226c4218a111b910f5e0e28dad1cae10ec7318e6707d6394c25585d51cbe37241eb822b089238ec6ca8e4d07de276c21a95608957) (ReplayFast.packedGroup 6 0x2b142668277168a01ac0924451899e2e6c3698ba68893133c5cd8b81174e114422486d3172111262668ba709c611245cf4451899e2e6c5c084cd174e0bec92e883711521b4c5c884e308a22e7a267c281158a13345c08ba7099e2e44285843b173e13cc278828289e70bec18197550dba2da2278c4dd1739133e060879500d6391c25e84e3090e2e7a266cba71a4e2e8a265c93913dd13265628ba50f2624f45cd44ab89ca5d4a251c7a91a4e2e9c33c93370925127613e8ac4892712345c88ba500de09cc5628b45017e5c9c13088c90406238c1958b9f3102201c5b4448d97220bec9628ba300de2b14247848d1749123e0ea8279151e2d12246c78d00de2b14277948f114e232c302926f091309cc5a2448785f60d8c21d8b9108922e9c237830506162e8c5b48b5709de1b9c55380df2d4d112600c86db0a06615c224879f0e42544c34c8787125510ee5c0843b0a022e042438ba708925ef430c8f3e890f2e041878486821709fc2478ba700e601dc2809305003204bc2449283246645dc268831702160fd44a5923103561bbc6fb829d13ed12265d2848f174e0194c408b6909120c1c5a28817040a1fd4c0a448983c612345d2848f00de2b1403297b5091225ac5d1448f83c604bc19092d71e1613fa246c06f158a01cc03b8019017203046c08b9b02ea0edc9c94489974e078c0378ac500e601dc0328501003214dcaa78ba303aa09fc5d2900f31962e6c1db96f122ee2da49088b4501ae473c8a48d8102ea541a21dc43b05f60c3c5d385b3089110ee0378ac500ca04bc21d8b9b0f624b5c5d18ba72d720a0a243c78f00de2b140e9836d106e22a42378ba32d72523a237c4fd2fae0c3c237935f00ca2e940378ac50876121c5cd446f974a01bc56282fb08de121e3d88b91130a13b45ce446f80de2b145d282fb123220d44658fc9173511265d28d27037724541d3850300de2b140978967174611bc5cd92d7172206ec17d831f063624645ab811f16d106ee5d18449115a20e4281806f158a24541d3846f1736259436d879306c65c9409087970e7606ec4c54449825e01bc5628503122a0e9c5d1846f17364b5c2248b9088df0304aa8928d10de17dc41c891905f63bea228c12f25ae2e4428197d71746112614884e9173910ee0e980c1127a4b443eb875b0f922e9c433943b122910de5d193c51721104e12182d72292080c3de948d122a2e7a1f5cc151a8e352c26e8d5087b340b488143d7a022087c84243d393fa0ece4ef8252875f01bc00c929125b2015c915894a875b58fc4c44191832217fa1cfc20b1211021618f8a930d75002e042800a872f362c90f84e309de352a057c0af1ac90d6e022835a872b110c7f242f9a7521432173c43709990b964fe8178841f1734b5641e98d7e1ae447e8aa883c35a044b841c58ade294a084c10902324c4c3408f991afd04260878117022a2b5c7e380190ba61af40e294370dfe179416893230dd200642ab92b10ee60fd4039814715d624740849869099d07163cc828100321c9c1fc8739125a4ac40a3922b02f2223a0dfc4cb1b6906f62e989c90c3d03e63be9282815337dc0b594410152167434d81fb01fe03e40ec87790226023444a810591aa4ac207cc0ff23b605aca2080a90bae1b142e9801b0d3605240a682e505ce270c128826524c215844b995570226631c0a885b7050a4b642028129102a59cc05640aba3da5d4a054c01b0d36045436340878032208a02dc25501d223f200dc4b100b6006c00c86bf04a607640868113010e1c0c4999437049a063444740878036076402d825300461e5c00c86b90d7e61c40a7813f03c227f405483f90ede50cc1078e8880b7006c00c86bf0f2e065c0c594370746008c052987126ea2a14481805b1511006e38987050f2e49d400c806f010e029405a919d04a2364cbf180c513da253c964801a810f07640378705027a021cbf187871a2a094a043c7130e0a006435c86bf11fa1dbc0a6801b041e411200dc13d0035000600087b68107000445940718d7a1b1448d400d8c0e3ada005c13d029217fa002c5d30d2a16ea000c1c50002051c0a481bc8003001400084db001600640068071031606d44814071800a0064005804509b60034405800100e238a426d80ab2b124ef472b8a17079e1122038c00b0156539c714400d801602ac042808b010e28946c091db288e0034a7380831c5a03e46fa400d8ace15a42b2852f0b0e35ca000c0011c750016002800b01561a64977806f00320404a5e8045020a01c400681ad032247340a38149056a48c40df802f00160224045801901561b149c287390e922abc95841bf801653d421a8dc91b2a0f7c753410580160064080804500020214017805b1c75003600580ab0d324bbc0378019297a011426d8001001a06dc043818b02ea14842ff80b7056a0b4c21a929100ae370c71f84a92985003605586991b024bba002c0050016011426d8001015600341e783df1cbe38ec6ca85e700ae400c47880190ba6531c48e81be801b372401e8e4d0ad2159424f84f30ace15a4442888910e2210c2438593072900166e4803d000a0f742e1800b0ad21594037814d143210d41c98843111213cc27b849f0de63832002cd9507ba170c2b48565006e001441f8394800b127c7264001800a000417c800d1b3639ac1158dce801b)))) (q (q (ReplayFast.packedGroup 6 0x18e086811303b2006412481ab046606dc4a28277049a0b7c039806307824ac493b904485bf0924037811304ee093416f95472562382c82242df849207640868113046606dc00c89450356018c0a680231be109360828752849309440ec810500de06660cc84370c7a3ba20b5c23313fa04b45584105831a045408694d10226076400c8253046604145068ab1120604b44fe410580de045408694d103b20634089825304660a140b586650c7a0414124870f272d0926129863d00de4c4c1424105803204340c681d9022a5344129816b049a04120b5c115021a53440ec818d04a602a48f089e90ada4ac2054c06f02d651b4054828482d70434089816b049251b4611811504fe1cec16f43459f0226ea16fc317003215b44ba834323be1684b0d837114ad0926086811504920d14129424982d604340ec80190492240c46a82de868b22d43aa834486f70dec2e08e6485ef154417b469383ae07545884345821a0454991834524e50afe15f8c5e8d1b35b46ab951b19e1144e2898aa689470d2c2514489893e1222338c78b24a504de09b916c85d306dc174461f8db232121dec6df0779022600a80888933186424c41f98d0e07e2081c1b902051836bca93c08be311044af45df8e464de2179d80905e5176e97d8fb68b770d8c617432980320ca2111c223124516de09689008b670f3c8b945a59b9a30422cbc0191469164e15a934e8b1f01143f1456f80de37ba081c1ad020515ae43f935085e30a7417843d987b220042b54417882e140c1e341f1a9da07c22b5ce031ffd15a624392ce8a271b942894567acd258d478c86e510d10c5618a8332815351d414080a90d01159665c8f7a811300940448a0e8aa703bc4f5968c8aa34c8c3708e248a9f541c129454d8aba4c02297d86323b64bb219cc01902e648ac19c45298c1e3b1224cc041029a053c0a3807b103a14a424c852f022a01ec02a975b10960b540bb96fb04a514be0a6814f0a521dfc020807b00a2051c4f494368a531c043c3860d0f3e0064290c687000913fe27f803d00723d4227fd0a91f9912e634784a10972122a27cc06f165513264ba802f09924852144c9cb051203f408d44f7803205345b1921508ea296c02b98752006252c96c44f38db261c2278ca5b1239133e0379666899b52a4264c0930391128e0af945e893b01cc00c83d3923a051c09d83d280f31dec03c8476875f04bc1d784d689271c44bfe986b1a9a188a247c71107ee5384bfe85e70bca4ebcaaa448d9d22408c764448987a2550c9b19004890f01cc03b8a38883331041c18b8a874b42641319220868b1dac3b9877b28fa2792155d7650c35065e9618418832317a40fb85f10f05062e0c8825282db1074bef40a58b9639d202fcf091fd608ac8db404782da011cc0c91f3022a017c05293f929ba05b41288197031608e60a882ba8317062c1558151068a4dd493941ff82a20b120cbd3650a0e429a0b6c0470fc5017e05293f900be141c2b140a5814a065c05283a50b4a489c02393f900de53d40ff8dc102ea59dc28092ea814b011c3f193610b4a16849fc80a5047205b4abd89830eea3d3c481446f856a5caa209c671082511462ea80cd819a5362224d47b13cd0d561ab835306aa31ba21dc1d515ed10de123828488272c441818af2860b115c93f80ce85c314045394293ac0e321a13cc6c9010509be348803d146d095e3808a8d000907ae82481bb84363f8a085c0df02321c7a06fc0191e4d03563a3874907f1033e0f580d51702033c5d1810b0505035613f81ba819f06ec06f81eb019e2e7c3668281158a4f145c8853501a907ae0dd80cf173e037c27384e5086d06ee0678b9f01be06ec06f86eb201e2e9408580cf173e1b345d788e911d622a441c81eb1702095c56284ab174651642494257974a042c06f80cf173e1b34375900f175e23ac41c81eb04fa2e020f5c10b123209ba0ddc4e11739042e0dd8ba502162e040678b9f01be1bac0378ac5201e128c5d184e5303e12220ddc0d502170c3c06f40cf82162e0424380df019e2e440dd8ba302162b2c5c041bb81be042c2378b808217127406780df091a033c5c880df02162e8c0ea80eb091e2e92085c1eb02162da43738139019e037c18b95a5092613f494882791ca9042e0678b9101be01bc562810b065e095c5d1410b819e037c3678b91174a124c3028b8108de0c14acf8ba281ab09fc5c040cf887609fc0dd8ba300de2b1406f86eb12c6259c5d2812f0a02042c0f192592d7a403c5b482fb063a48445ab8b4501aa2e6c1db80d7239e521c6c080cf163214a4202980d086106eebda843a81bf037c17d8449174a13342ba8ba700de0c6c18f832116d22d5c5c0889f037620cc5cf88190bb6590c1708b4508262dca06fc4cd08922e942ba8ba7166a2e040dd8b9f08a20a4c5b486d50606227c419882f10324a6ca46925b04062d148a4824301be42d2149cba708922e942668575166a2e040dd8b9f025a13241848b570526037c4a88b9c89932e9c2248ba5099a15d459a8b8103762e7c0378ac509e20b6a228cba708922e942668575166a2e040dd8b9f00de2b140ea879112ca2e6c4fd8b910a160b842288b6885c311245d28b9b0cb2133456281d5024e1b54181889f00521324419822505c111464ca8ba70dba5f6a224c27f08a22e442248b810502) (q (ReplayFast.packedGroup 6 0x351426d84e31a7a06541b68a4f1066080c42a87f72eb60f9411a8c8d023e530a0cac6db06125f6c622412582ca342c03580d1024a02fc44984db09c612f42408d3d05f660146464053862a33640378b2102ca342c0f28d271a8a014c142858d09b613f429a86cd1a79014e0ca8c8d00de2c8418a8cd902ca342c69386e103a635146e888370fa20b6469a860b00d620d4465882f103e1e3c527820303ca4df413b867501ae45246a1861b144a08dc12196b302ba014c9cd8cb2832b01bc590831519b205946858d270dc2074c6a28dd10c1601ac41987f7046a238c3c78a4f03ca4df453480f7040a136c27380d12fae34f46a18623032a047c8ac80532986444a19dc33b13a10c560b28d0b04fa09fc1398b211a8603440358063019e0734c1098c7191905960b28cd9062a5d946a243158dd6059466c806f04fe2cd413983171d0d05969d98d4102ca35140378b2103a61b846e8883711521e3c18a8d4306b2062c16d935d1a6a1a9c1f58537262a31aa18ac315191a05946a2806f1642074c3708dd1105e4a6c41988e309ee34d4bb7827701a113de367878f09ee0fac9828c6b1bca17dc30a8b310ded13de33480f70bee1eaa18acd4102ca35140378b2103a61b846e8883711520c546a184f709b657ba27bcd411a8a01bc59081d31ba220dc43688a90f1e13dc69a948f07d6513c1d3827727d2034227bc7991a82351459081d31ba220cc4718a672de20fac69e95091c9e14dc353938b0e950c566a08d4506b20b6c69a84db2de20faa0b2c3150f2e349c1b18d5f0a6e018c2af8164862b0c241818c45062a32321d0c0050e164e3a150d32725ca1e7c150808713a107ae10f8ea480eb56e446e4053a8c60482016c05307fa4cd40164053805a349c311402d938a00b403783a124fe3d9c03a8053004a61240f5980d085e51ec27b828506e22f3c3a644f7874200b493f8f6700ea014c01281eb301a10bca3d806f166a0a120f5c06f074200b493f8f6700ea014c0129849003e3fc433187772e2e1e5c55286ae80eb01bc1fa90032066188c915958f30ad014e016806f074249fc02990330c4648ac217947b1fe1014e02983a1005a3d9c93f85af03d5014e1d0802d20da49fc00c807525ee197c27b89810c76014a27bc02d074260347b3927f03d7553400c8077087a272a03ac3a1005a41b47b3927f00ea4f2ca3d8b391aee2aa4c068a5b085d01d6bad802d07423d9c93f8019301a553403a8077087a29b203ac3a1005a197c029c21b2e2d00b601685d30082053c34b801903d6014cc06894707d5014e02986c10059014e01680410d2e01bc2fb80750e26006c067805319963d2a0f5c02d029e13dc03a871303d513de0a7802d05a607aa016c14f029a00b40f5c1eb21c500b6016814d056a01040a78697074201bc2fb86ff09ee0f3c4de862300f61bac48a8dbb00aa4bbc10d9047209e40e434784a1134913de0168041029e1a5c1d0806f0bee18ccb75870300a201cc31184f71a12344c68894fd16251c0e03180cf005a043c020869700de00642fb84f118ea1c0c58f8b232f222c92381c019005a010434b810f09e231d41d096eb00c6033c03285f7039a1c0c6a78d3931965d7c6a8976519bd1c0e26e84eb0e0653f46a489151aa51c0e69b89151a7518ce087801900ca18ca37fc10f0032019486290d321d612b41e886339a82350c5908d0b0c6601cc69a84f118e910ee32d843a805b0534016443b817e10ea319c0c10cb210ea016c0410d2e01bc2fb802d0c660094377c063136d18ce03d80190c66033c02982af897e0aea029cc4b189a2b84622979128e2310ca3d8bc6805b01cc02a8053003e01040a7869700de26f4311891516c600b4b3382af0576312c6268ae1186e311c9c18c4283d71bbc02081ea8ddf236c8ae83cf1fc652cc42387f31d9e44a20f5c07b00aa07aa0eec79d03ba1bba379c2431e311bbe13994348ddb073c29e8e348a37058404e94b11bda1f543ab888b0a351b861878d448dbf13f4a27425fa536264c12f43d380e60f4a36bc013003a082c49846d5aade053c51846d38cd637c2263c4c72f5a532235ac2cd023518f62e9866701911706adb8b94854f16bc153824e8b6f2ee45e084dd177515467b49132898700644a5419780c6065a1e0c5b729710ef62668456855b212c15642df87360ef498841b582f206d2126c6890f3a01bc124c9ad050908ce280849683b739dc11482271d09046e07f8063023507663cb86c113fd067608c8c6a83333fa47539162831b3c6c7c8418b861e181c48b836d0ec65fa20b5c245076505a623c98568257220c3e884c3034e0674072410d9cfe0432089c40108a2101a023c047080504367418eeb1e290416bc093271ea502a617181da811b1394a42931b18e5018e0468019021a044c09581b9020a0764031827f2eca2ef405a881d036a4ac482281510466188a046c019021a04ac0dc810503b2018c13f97650152094c8f0808d301a2354822412b80c609cc08a812b036e062c0958169031a02a4031941d258104ae031856d3171041603180a9021a044c08a81d926ea094c1398105206205ac12741058b4e084c18b91c73035018e0ec806f020a018c9ba812b04c60662031c063025709240868113022a01bc00c8253050a2ef40d5812b03150926082802315de3ba2119c6b50801) (ReplayFast.packedGroup 6 0x63c62d828b013a014c1128c930cee2ecc59580dd2eca05f465f90ed031e0a2c04e80530f2e00646789833106e20bc40f88351196316c1128c93013221b40af8a91152a0cc492b87290ec21cb43978d6713a2263449781e91aae2fcc9eb85210b7e1ee2112d4651ace1564112428b99e22cacc1988370fb6057c0e98182844b1e5c25187290ea10766143933b1925063ebb28cf101ba05f465f8bb3306620dc3ed86c10ea614dc99c417d82fa142c06e97650032063c06881d9063e15a4a35873f25b507660be8b2b00325d9406e818f01a207640608d57032a358467881d309622ecc62d834d273a20cc40c899519260bf4a4681f38406047a0ecccf103a603742588bb318b60d349ce883710da1f44419881901ce265464982fd13461a346ab9551074e2454112948d1ac1063e2588bb319e22cac0e9865b031e316c1a6939d0a6620dc41787d12536224c11288f2831f0c7c199417d9a3a0374bb28cf10f262cac0e9828b0c1227ec03580d11aae047c1018a4f06120c0c62d9835192505b698a872081bb0374bb28d7102da03740318bb500de2cb439c82cb00a609cc04e80d103124b0405f8d6d0a6e2ca20b6c0dd00de2cb40318bb5039a35a40b082cb00a602742a1827301a202fc07287cb252603b206ec06f165a33cc0318bb5039a05b462e834d06120d9441b87d102fa347c16c8d5901ba063c6b4873903b235b4565865d1ae2358c44987970db6034433a83f883b3155430d418f80de2cb40318bb5039a33cc0b68c5d069a0c241b288370fb622a40b086ed1ada186c2ae85372962014a0bec06f165a018c5da81cd19e605b462e834d06120d9441b88a902fa35b40c786ed1ad1063e0be806f165a018c5da81cd01ba33cc0b68c5d069a0c241b288370fa2157c6b687950632014c9d3889301a105f60378b2d00c62ed40e68cf302da31741a6830906ca20dc3ed817c81bb01bc5968063176a0734679816d18ba0d341848365106e1f6c0358d1f01ba05f60f28507084503760378b2d00d6347c0318bb5039a33cc0b68c5d069a0c241b2883710da20bc1a980191ada063c29b853d0a9235a402987390506076404b817d01ba00040f984bb2e9a3564497845483e7018c5da806f165a35b429e8d690a92014c0ec809702da317467983090506136c29b81cd069a0d9441b886d115235c422d83011ac507660378b2d00c62ed40e68cf302da31741a6830906ca20dc3e89491281e35649d380d0831f33cc6b6816d1ebe31720b6c18f23ca33cc0b68c95062607ca0b6cd7100c62ed41878b7b106e21b40378b2d00321b3c0ec8d6d084a0cbc18591751ad2347c26d84e50a6e152439c8d6300a6504c16f816d0c2a0e641df8a6083b31e6c0ec93371a3d07660378b2d22aa14d20c7c18f2eca33ca0c7c31f1a4e35b40ec8d63031e347c32e830303e632520c7c6c10b12014c0c7850b262a5f6a2c4cd271ada018c5da85490b12347cbb28cf322ea0bec199458980c62ed46938d6d0a9201bc59681cd00d6492c3e788a70afe1e548f28cf28a9b1524c6c445b9ada139431944259ada22a403186ed1769108e0318bb500de2cb430d8589142a14dc6b4977d00a50c2e6b8836305060bec2cd830b03e631720c7c063176a01bc59682cb19e615346b687950a6e073400c857f115a20e4211850b031e31744ca834d10763252211c06f165a018c5da81cd059633cc2a68d6d0f2a14dc2bf88ad1072608c6b8430185be05b422d42cb80de2cb48f295e918ba35b416585591ad22cd4139976505f60c5c0688d71192a02fc1028603114a228440c929b06025abc12d8cc107370a1c11b932a85976094660839b23ca317459a92c10ea60bec18b87390d4e32541658d6887370d241a58cf323ca31721ccc0b308b505b60378b2d02da3564060840b08c60e9c9b3812f09ae1dcc212801914c201cc20042dfa60a04bc00c839b07321cf4a098a6105be0efc21186148c670a446b6461b80de2cb49808a4b276e347c6b884db09fa358c36685348c071e34c2986028c2b156412e81b7126912ee3cb806f165a030425d84670ca62aa41fc8c950db6049c6b144bb874e12ec48a8d628b1b0edc20e8c628abf2cb49688d5883e701bc8f28b2d19e6074c2af828503e635c46e888370fb618542898cc123ca33cc0378b2d03a61634301c0631769163612a858d069242f485f86030c36417c1318e2e8c3718bc32488bb241a564c0c1461580de479414281f319e6157c2898cc1056a008cc068623176a0f3c1a483291f32453c987458d82ba057caef8cc08abf0d8c17d830f060635c464a806f050a07ce3608333011207ca290c7570ec21a0a27dc055123913de14293c72dc61eaa271cb5f16b214e45ae44bd80c62c620fac1ef03ea3e82240cf7315163c8a1accfdb0456464a18ad6d52351065636d8c6a824b1a24290408980c63a7453c87530e761e5c4aa8125011105965ac8c2b18320d246fe412593c2053c958826304d2094c0538a8501fa05e2044c19513c2538c139812528f62ce404482630b1e094a044c02d02ca0222092c1252fe9065627d8d968113022493f8121190242d20b2ca71024249fc044c08927b504969dd9098823f090c8a44047808e101a029c31519b205946858a6900de2c8403581d300a635043ca812504ee350c30489fb1a6a51ec1d38a212822))) (q (ReplayFast.packedGroup 6 0x8a083ca85021e05e206fc6870032183c09287870e6e19040029437089e094a011c14f00de001421a871109b6174c35385f723ce5ff4bc086230d3a17942f18a090f320bec0588d4d0e4e155c15a81a104fe114c22e82f90816022c21993af00c60a2cbe78479150e008c0a28ee7020e037a0a2cd3119aa32bc99e8b98820f1becb7f88e9199e33445bf88a92269008e4d586fb11d620e401196ff16f62b0a011c5b119a100160a880052ffa17a40c7400587e2006428381f7020e051401185630e8e1d2428e866d1392001465a8669019105161f8810703ee141c00c85d321ee11c434c81b9004629ea083c1f7028a18f40fb87470e92272408383f724fe006412886870c8204920a2c1f70c7a183c3288bbf00de0ff40f4824904ee094ca7a93872506051495842498ab607da0f4c1f70a0e07a20fbc01903ee08964968ee883ef041c1fb87110ba607dc3ce84652c163d9c2f282e71d32022c6c941f780de041c1f883f70e2260347b3828528f64a0417341e98046158a083c10708be1c441f883f7079e174c738801902a20d9c98b84652c1660344bb82f303d217941dc842b1d32323a0f4d0c521a63ecc814902682cb1e2c341410783d2059400c810705f61c441fe83cf0ba639c47a585c90ba63a9c74b8eab11ba17a498b8841024a19e43d941e9820e0ff41fb8ee5044e3f320b2c10707fa36ba083c3fd07ee0f3c0b281511d9a041c86d862d072243120b2c15121d1041e1fb90c50ca241841e785c911ba25847d94017a806123c00b849280bb11740294059820e017412485d5044a09d40f48b710ea6156402c81190b4207dc16a884b02ca0a7c27d824c84eb094c2dc8456849b10d415a80452786052cbed944d080245f20f4c01d014e282a0b2c05d05aa1684112884b05da0a7c2f48c4f00461e040e4816b02f1041e02e85e9189e1d4c11280230c9a540412485590292072407d82e504a602de053860c80bb02dc154805c816f16841128e9d023209342f48c4f0ea617542cf81f70046467c16f82b1258e007c08380b7243a4f1c0ab843516e209dc13a81e904a60f3c4c097f1012e113c0b38fa708ea0594888830f14350b7e11285a1233e3a7408c824d0baa167c0fb8023192e09dc13a826303d2094c1e7898127c25dcc59794f5086a4442154c14913621934131825304ea17a462780fb13be07243a9860d231901762d082250ea6167c9e3801d003e093c158825300ba32ac306806f1465017608c92e50b4208949e3801f0562017417a85e9189e06b42b6424d8bd2008c1398e99278e4b943c0801f00ba0dbc9e6424984920b54126827306224b92126c24905aa1d4c112859f00de0934131856f04a5093627b801d146650c2124c2252a022cd411295010b42008c05b846f00de08942cf824d0492094c13b964d02ad09363a98059044a175401194f50b1e145c9e38277005a0aa40908053203e442c2569130816f005c012801f278e055c13a80b704a508962ea85a10b3e17a4011873b29de37ec112824d04a201bc39d875329de1e247d5986325321a04142930d25ba057439d8341012e1d4c29b9863253210d405988f51a1e0b3415a93a1222108962f4873b0b3e37ec3408e0480b30f3c0588a2b00b104e60a580fa80b317a405883cf0c461e5c02c806f245600b433593c925ee0c6c4c6845713fe612c8344059879e02c402c93bb0f7a56dc030896f027240cc311875303d2571cc2e8851141501661e780b10c461e5c81985e903ee1044ae3870700b20b7c009801f1d3a37ec11293030e76363c64b42dfa78e08961e780b10822571c0f44059ab8e188c01191070e761ce416a80ff00b24f1c0f4c623011309d40444059803a01640bc8a8481630f3c3cc80b10bd207a401182770d0256dc9e393c9003a0894bc08dc5264e093c2ea84110ea604644aa82530b1e4bfc2ae955483d300640f4938f0cca0b62145c01909965e043cc85d3024a08ec8f381a11a9a114ca3d8a5281bf1cec39481cb15f22bfc37d88e910b214546338539159902c60588151031e02c6343828b0ea61e6416f83f90e7202c41e782251b8a5e0406f89b30822179c180926b2b650c0697f92d885bf0464145c0b101be0f3c1129781003204942f3973b082102c606f8799079e0894bc08281003248ac46d803f2cce0a2c2e98125047606846a68a5308a602c42a9428ba7560144140922b003200fc405879902e625543a9868114ea05e419c4225844a0f3c3098a54844b006449c879905b21d3206fc225079e0064343879901be174c16c978103420a2c11d873b031e0f3c9c785e7073a3d9c73487a700c6048216cc019127215ca145c5d30d0e006470740df8f320f3c3a6868101be4684b9c801504ee50ca06fc22501be063e0a792b081bf0f3c06f97810d0204643cc8955044a0a0400c8687031e5384958922b02e611bc21892732fae042493f8c0915c2312c1978166844b0f3c11294e1051604643cc895502a208941e7868700323624bc0818f029a4bfc20885e725b256cca9085b28517089434380191b121e6434383cf2f02006400285e702a25f9c0a68410844b0a2c11242cba58e414a145c3cf223108961e7845d08ae1a1c00c8d890aae1a0484a41e9929e4e3a0c7c5a90b5e16845378dc482fb018c06e8b2b2eca33c40be8cbf176643b4c19882f103e) (q (ReplayFast.packedGroup 6 0xf4c2ef40cd91b6097c46d92b10532481401082c5019a076c74b8ecd1d763c0412882630de23a0487d803903f2469c3478efe83b7033401082c511b60a6495882570b8e48140ed82271fc63e5c3788263149243ec7ec8dd703f23f84b6684a10c6a13d20fcc1f90979076e01082c50b8e17a42ea8fb320c2438cc2892bb04a2098c0ed87ef1e764b9446293ad1242189c14990e0819b00842ea8237019a094a14fd3b523690a6688a802104990a5683b822b1d750a2e7828f071d2e3be42fe8e3684eb0a9c59982b084bf613c85a42579b5e43a2126cfeb1e12089c87542498c5e095a120c2e306de0dc414a41fb878237c2077cfcd01de4584115822903f63b9211dc3630a6107ee0a690c481df00848b28fcd0476431416381fb0dd603bc83782510482458a11dd163047607ec375802122ca03bc8378fcd04a209067a884ff234e166434793ad22b610d493f8c711ecd08ee01080ef20de0b7484e41fb83f6458c7e6802122ca173c077906f04a2442c7a882c908361fbc3f688c5246a08ec33c82770b224f2c21a927f1ece1f0463890c522b60564490915c847703bc837910b1f9a00848b282511ea2106c3f788c5059207ec2e789770c4600b41fe845d08ae45744908e4122b507ee772916300424594077906f1f9a442c95d87e91022089c92890c504c6055c97280f3003a0b5c171909705320c94127941d138e6032077d1631f9a07ec11d8ee522160924077824d218a0b0c1209165004208a48b042418c5e172c12f920d0482000c03e922d0fde1fb4414923506a24ae40bd843527b5097e41388bb06a24ae40bd84350aa5095e3488da1001e5062126c23b029a3b92124d10b03f63f347a884ff1eca534c90690970fd24d2c91e82c322ca4314010953b26e508ee7e6823b22ca00841159160847708ec7a8910b00c63f3401a81fb0c5e22ac3f487ed241a48d412092b900fa10d4015423b9f9a00d40fd8f65241a1fa4115916100424594455910a844b0564828866a83f708ec86281fb1f9a089c10d82291dca40e497b916083f7089407f89931ea2011411d90c503f63f34113821b1dca40e402a814705da277c017423b844a264c7a880450d69089684b8327221501fe03f88032b25081e9c8946726b9076e21a9360832f076c73d4135832e01bc0a7814d008201ec02a91e5026a081c3118285028e27540dc954702e63a7408c8a0f075e3e6416a824311220acc3cd85a12f9208ea103c135029a053c39189e10f2e187c8198dfa826b04ec0a7806f0082551c0cb8147029a05cc03d8055277a018c68c813523ca1b04311822516fa134c3a3828511de081c2aa823b8daa4392112c6c10c461b1435e91e500de0064142805b141e091ca1b85f5196905b63cb816c840f05cc4ea922b02f107e6a23849705a907de5e68205181d07a69fa9108838b09cc1b789f483770f8c78f41918cc6031a0b2c245141d056e39c97dc821324bc3b7404b817e126c146825f105d0086084804b00de174c0228021135e056c0b2807b14aa0144155415b8096188c010c109008a012c9de806f0032037c2e986890d0e0084bc086210d3a06842f38a1902e648ac11d8d4d038a114a010c06300321c042b98a2f1bee056c9d5813b028e014401081c882b7037c9588277192d0426025801901be00142e981090bce1884385815b22de064434392b104ae34b20c8c5d3009642e4084415b8bce1a5c24c871c82130424031804b277a037c00285d314aa1a744df8b35122a0b642b9944703221cec531871902b5042602593bd0212037c00285d3008201ec02a865f12ae40e48249043204e3e248ed83d11d4e0ae480c41658096006406f85d314aa1a74385870102ca17a44d7857104ee37dc64b416581be4ac20adc5271d220592084c0df040e012c03785d311b62954915815b021212642b9852300590426002804b0ba629540ad806f2456236c00c97810c46251cbeb810882b701bc2d541098ba618842f289c7000a5e0406f8523085e49fc1cb81bb21c5012e031806f03ee09440f4935b086a174c0ad8e71000a037c1fd916f259e01241f680191c224cd497682b5021e11240fc82250cce112c11d85590cf2042413b8627297a1e1487d804b238a037c0a289c1049236bc2c888bb049a3a5c7918fe11f42218c04c837e849b089c9d68e808493436c79d90e90be23eca112c019044a116498b8095213507de0ad81f71c22092412941e983d207de0ad91e51c2107a60ad806f0032037c00285d303d2043c08b824d021207dc30e82850bce0f4c0d582452135093600285d3262e09dc88f424980de006408b810f0d7a174c12881f70bd24c5c40787430a2e08920fbc06f01be00142e981092c163fea0f4c15b1c21059687190b720fa42bc85884891f59056e30c861100de5d9414285d300321c0435c805b0edd037e38980df02b505162db89a681bf0b4c06f41258f1a1bdc98d857e81b303646ea8dd081bf1c4c2e995830ba609fc3898323025a2edc3078019272e0492064c5cb1c91008e32c8164802f030432c928b277d001600b8023000a037c31e80c881bf037c3078019028a16bc092414581be005c0118019000a14a4128903a81bf1c4400b97fd000a008cbc080190bc608ec064c25108b9005e1fb8016804701bc38885d30046582c98b80c923ca474c142402381be) (ReplayFast.packedGroup 6 0x8416390eb2e2e290c85a42c786a20cf446d80ef04ee4f2c1bd82c71d4e086c55b437b86a20cf413b93cb0042086c8274367829e438a1a8c33d11b603bc33c80e91fd241b41a7c7a5068b210491a8590806309fc018433d829a0cf20fcc5c503f10d062c88fe8867b37c46bb87aa854319e48dc8f09140641e214ed5931f2d0a4e22281f484df13fc077867924d23c1c74b8f09117a530c31684a7095e3be477f8e411e05007e13b84990032007c97292b10e121d3a00fc31b0dba184c24c8021256209bc9e3801f199a126495893c7003a0084309826f05420a74a19426fa5621a74972879f312903a60748f731e460d441378e811ede08a41bd426f852603a6791826f0d4e03a47b8867903ea0e2427f8f231e8e48f4064833d0fda18b431784af121a48d47b08f311eda164421a8c70867b48f406487ef0b3225ea074c341067a3dcc07481f51e460e2427f8f711e8e48f43f787ed105248d46f08f6100de0a141b1834f064a540c12943419e460cf41378f72867b0cf407483671eda3d1c79181f5068a0d047b584a929860cf4161837b829a3cea1b3c02112160d6664e93c886a7010468c4345867a10d40168f6f1e460d140a6833c868b08a479d433d86a23a020b9c06f02e509be1648f4681d30cf4074826f03ea0e241a283511d02010402a807b00420ffa1a8cf2300ca089c9a480df1e750d1619e8f6b03ea03a47ae83d11e463dcc2569005108e1fcc1a883451d010d460fa8f23067a3dac0748f5d07a23dcc256814d1e760b1c7ef426f9e463cac10e8353147903a6137835104de3cec79180e904523dba074c26f1e760cf47b5825501d23c8c0fa85e72b2a00b41fa84730cea10d420f83a11ee612b4835426f829a09bc19e8f6b03ea3a041ef8f23043a3cac2f992a1269244947b984812e2109be19e826f01be0c6c3de890a84df3dac7b9826f06a70534740426f83ea12b43758f2307be08741378f2b25423cd21a8ce811e46089c79d433d86a23c8c19e871b1e76089c0a78e80867b0cf47914351829e0d4c1ac862303ea0e24af2836704e60d421accf2307e20fcc9a443539e460d4c1ac83fd1d02089c1b3c1511e750d660fa838925490d4e79186231ede0d4c1158e8086a707d41c486230daa09cc0ac8f3b06a30bbc8b4434583ea00dc7b8923d1e8d0d06002833d9ede4d2411481591e7505b60b68c3f066234bc1a693fd0a8e03720b6c31f00c62e5c0b68349224232b20b6cd2f06c643c49fe84db0a6e1b040b6433180c62e5a0e7c363039e34bc4828549069a0d248ba832f987e32b42898c8a839f58ec0378b1b013a0d8c197834d069230fc65685131916073c146432fac7601bc58d809d27b2073e0608d1703ca34cc0e78363061e14c46e880d7106e1f6c197815d02be51ec5128cad0f7a047a197c06f163603742a580ec85d30274a0a427d9a6609f458d8d2b26fa57a45cb8d13258a09cc0e6832f0a860bec5f480bf25ce491c06e8c3f1912189410280ed195a1f643ea881925365abc1cd825a83930ba419e81c8865f05844768d2a865b073c19642f185e236e2177c2ef05f600c4311911485df01bc645922b05de082c9f242ef8062188c31c410583aa02742a480e5034a03b2018cc8b22d20a0417d8277006237941979273154e44549158a5f279100c613b8c8b025a45a400c828105f60414bc085d5022a0bbc17892b1245600c4127838e85df322c17d91690032041419885d305de0b52198c5d300b249ca197cc8b05f6379493991150cd6094a018d16919160bec07782b5086a3a9c0378173245600640cc8031005e015493987730dca37949c79312806303bc33c8435006202cc32584570c5e25a47cb43198aaa25f2185d56903e90c0600c91e885f3168cbe142f5a77a0b520bec06f02f905962b680fb02f10096012801502c90bce1c481f485db00147f54009a3ee0022173c21b1d690b968bf84a7230d0b7e1c492a90b92170c01091b485af403487342b98c1239b2159d69f0cfd0ac64a68682855715446d28052855304a496d89d6854f3ab4252429380423dca145c40d0a3509266bc8d6a83f316fc7f441f581de00d406681f503f2052403185e90092313c4e641f986260c7c9728277229d07d6077804d097a00d490288db019a5b3c06f804900c6046499a92d92e72204c0888344809b00d406680df08a2043c88c831d07da29f40378049050a094c0d58c16806b00d40a680cc806b3f4c0669045006a0b3495089b102a2369a01ac0cd208a00d49de82d326b6054425e840711625f14226403580be3e0401a8e971e0a3c1c76185c5009a092475d404d80be3b0c3488f071e0a3a5c7c0904504c60944740841b00721fb48d392350516181c636902a806b017c7c0904503ea3f9c72d91b5214600d495d86910fd21fb48d387ad246a07e414a82632f8a460c128804d26920a4c9d685910b2a18a4315862d133a464c1da845f20490a4e21a902b070107e6317800e83eb017c7c09045045640047f48fa11b6e07d40fc8f970c5e003c45d88d32f1e181c35941f9886a3fa4131902b06b211041288f2283eb3fa47d081f5057e3e5c13197c507b63f6402685dd06f618b41288fdb2a06315c81283251fca117c97c882b076103360668019009244546f880550276051c03181db1a3207ec134816b1b09076e02a807b029e))))) (q (q (q (ReplayFast.packedGroup 6 0x2746898253007e012401c8551221e015452c909d095a21ac0ab8fd280ab1564b4040398016025c0378253029a008402a80390d364b4c142405584c65b6201cc0dd029204f40378b1b0016025c0a8825313fa027468987311a6600e40ae8a15265e34ba01fc149027a27f406e8c3f139a204c0dc82650e6234cc358913100734e5c976824e801730fc0a6806f0292002c01c912d2b8200841428f3304a626f4013400b82f603740378b1b039a05240a8813d25860bec0058ddb06b602cc12884bf03720cfc656815f03064a4c451883106ca334c9579765038a34bc69989d92cae478a01cce7d04563c82019c0cb2dd9009e13282431b55007e020807b00aa05346f8400f826a000e001800f043600fc34b80a100c607d40a7814d058a007c2a98209086a1fb475394c3246a0dfc25680392355007e140800f04360944001814f007e1a5c05081f50712009c33c8fe51fd63fa47cb8fe31b76145c31784ad27be3962007c1f5071202849548027000619e43438689001e13fc00f80751fca3fa42c888c123ba211483a851f0065003e00780030d121a1c0fa80270502094402f8fe51fd23f047cb81c10a2e36f47ed83250ffd017e12880a103ea19e401e805f015241e4126928701160544317913d08720dfc32540a980be094400180b103ea00f41c48027050219e4054912b20ca145c317911d0c9502a60fa803d00c60a0433c82c91486032421a84390c5e1364839405f801e09dc05081f50712009c89791b12372095c02f81510d860b248b88fde811709dc0508027000646cc1269197250e03cc045844f3092271a007c1f5071202849548679056a02a475892b11dc206cc12880c31fd63e5c31786491176003c1668fa0818706cc12880a91d620ad40fa8679007a030c31780c8838302840fa8389004e0a047f28feb1f2e3e8428b93df057d06ce05492b11d620ad400186890d0e02840fa802701d2094c00f82dd1fca3fac6db81b30d6d02a60fa83890cf244f40e080e90152007c7f495a3069d0706050800304ee4f1c89e82b503ea0e249548063050219e4a7a843503820b3412b85911182230c42287f304123a5cad188dc8383000c13b80a10bd23e1410941b3a0ea12b428f8fe28153000c21a94f300eb03bc00f906c807319e42c8403381de01d474b402783ea06cc0508033004e00f401c867904a202a425784a9237241e48d681ff233102a600186890d0e0534050803d0cf2530c8ee8f8101523ac20d9c0a1004e0e2401c8537058a530c25784a92272053c12640a18042000a013c03304a200cc02280390cf23fa42c888c1108a0e240018f97004218bc7f580271b961a5c0a78dba807307d42218fe903ea110c8978389086a00cc0018277004246e425782c91fbe271402f403381d20a4c074821b0066000c01080a103b63faa019c03900663a5a050c1b301421f1c423820f03e906ce0ed92f8814306cc129827701d253a4050807d04020c940ed8fc1038207ea100c67912d2093c7ed91950c4e03220fdc0e90cf21fbc45f841b068106ce129800300420d4416240279fd217241c480030cf23a5c01b88dd004e0bb4adc400380063f9c89681b305860b2415e90e7236e428c0a6953b208906ce0d98253000646d483b8fe7050219e40fa803d233210d41758443011646348d741b380063f9c12881da806b025cc6c400384ee000c0ed81fb04be10d42fb8201000606cc33c81f5052a411401a803d0c5e56dc36a864a83f7097c05980a70bee05346f8880903f5097e4e28201000606cc2fb82810cf2097c0fa822b052a0e2401e862f00c6192c26c927a84bf17dc185913d2089089601f83cf2a8e1b52100c2510006076e00f81f48007000c07481db301e07d20edc1f50006086c74b81b303f219e41f0834511b9000e00181f5079e17dc1c4956d1a36573a001c1b30bee09447cb862f1f8207e400c8679044a3a5c01f814d03ea0804325923b000622ec90685d9064a0c9c7d08df703b637c2100c38903660a0410042258bee00d40d982511f2e18bc140867901de00dc3258201a7be145c1ca41b39fd207d411490e90bee1b4400f83890bee4ed413b822480bf3d04adb8eb0803f0e2410d827701d2007c02f80211e12604c100967d07be56dc0d991ac84030a8475383510499017e10d9115003e0e2410d80e90c7e174402f9045053e54ec3d288470fe63f4c100983f2145007e10d801f222a0e2400f821b01d218fc14f844714863f4a00fc25f0c32007a12fc389043603a412f826f058e111c0a88afa858f09bc1e78dc50ba20e240748039043619e416394c3245a129c3f692350b223d0457d84c723490b1e1c4825f04de0b1c164821b1dc10b1e10d82772b6e0544208426f84be1a9c2e880e90072086c13b867904de0e4c7538a4310820b0491a82c725ca0b8c84542c79d6248ec1a880c284df097c1c4821b24d24954137821d156d09be7b3843504ee17040798b39138d097e10d80e904de097c223825684bf290c12f426f84ee0e2410d92b12b6e1a9c1e795cb1b8a59fc113826e843709dc19e802111b64f2c07782c706f6053c0a680410d2e36ec1bf82c50436530a1bfd1ad07a2461a10dc4ad21c6086c824437b85020cf416383cf09325e0491588db01de10d492a842f0cd216aa163c14d058d0d4616e8f80858f0d4419e88db01de) (ReplayFast.packedGroup 6 0x1ae435f86c100361e5c5ac82e7185605841a48c1904960cf40438c5101ba1d4429b82f927fe06240298c59065b2664174424b93a20fe42d6824b069d0be662d82e700b6021c06880dd05c730ec4bf4161aeca1b0461582e701521e5c0b08c5b26620b6629b875085171ae435f823b810e0b643d541618d82058462c855514950586bb286c118560b9c00d8b590d721afc2878161010e0b649d792e100a63f141458c5082c31b0400d8b5902c25d9461582e701ba4e7c41b87db047652c402993ff05c6306211dc0a92eca1b0429b973f089a0d1417c40a98d821d1c054823b1496316a171c34902be52c49d7805284775d9436080a91856006c5ac873b18320d2439c8c5905ce14f499840a98e765d94360801b015207661b292de81535d9400d81d9018602a440f882f104a22a439c823b01ba05f49ce82571c3e4d720ecc747149502a639c873b0e8e5d94360801b0152292c0ec40a98e721cec39486c100360cb417180a8865b4b7c6508cef065a495c33b8c7883b3359c65f8b7928ca076492b42e386c6006c3a38a4b01861ce439d87290d820bec18d82e301ba05f43c896b1106e20bc454881f06a22d64c298c5886a30d8c061835106cb0d1c1a68b7486a31e442bf879106a20cb4648853d16d50d465ba985319790cb6251946517610b8e06f8aee84770d4457740a98ee61e5c05484db052222b441c86c100361e541418309065905a6141830904760d8c36096a700360a0c148830902d2306c452887b03ae2d44a0b8b5d0e721b0400d86a706c61e5c3a88537096a1564090838b0a4e0e5c1818b4e84770d8c360823b2d4e006c0b48c1b05222284445933d05c61ca439c89a118390b8e00d86c104765a9c1b1816918361a9c3cb8751267a151c1718291114a21ecb53879506c612cc0d2847b013a30742ac812085c707a499e82e282d308ec14182fb2d4e1ae435f86c10036075c1b187970db605a41fc8653010e3084b5f85f70a063bea0b4c23b0522228444586c1003615d4394873906ca2d442718b5d02d21d621b2d33d183a05a4633423b8d7e1b0400d879709b613a426e83a1025e08ec3ba8737064a0d941dc84f316aa0becc1b43a186c6306c8c08b5a8477136c35f87970db60e841fc87870cde08ea196cb59065a3062046c78d011911963ba846485d307341744481800614c2238c0630b1d09fe13f95c0882f142c20b446f81fe1f82232c7730fd506fe0df83f88513010414440af879e02ba22dc2f3081111661f180ea87c3604407783e124d11156239853088a7102c28a441981de4a147e884a711ed02ae05598e081870dfc62080c30831114623d8156889b30e406e82e718a25c7c61542998d4e0a621e2c3c50da9103682a9752834b49940d298d885cb0b941ea91ba880b016c298435b85e61012094c457099a3762084d54d081a2a1200cc6b90d7e006408485a5229604a2061c1d30365012e32d804a80df018c1ad40198032030a02ac06f00a9111600c9324844b01bc1124275803209d2084c019021110f60378692886f006465a44318032426a215c01909e10ce60378338884b0064264441980de1062211c019090d1086037843686d300641b44085803202121adc06f06b5104e00c84ca80e30064038441180321302206c01908790ff6037869e87f700643b843f780de244a1f6c019140103c603780f087c701bc73943db803210821e9c06f15fd0f4603789068783006498143b980322a8a1dac06f09b10ec60378412815b01bc05643a180321a121cec06f24550e6e00c8aa0873300645374397803226521c7c0190d750e0e037851686ff01bc1c1437b80de2c9a0bac01902e9072e03781ca86cb00643a04351803224e21a7c01912650d1600c892e868301bcaa3433f80de53d219ec01912350cc6037955c865f006446a43278032206a192c019101d0c4600c880a861701bc49442ed80de2492173c06f15c50b8e0378adc858f01bc56f42a180de2b9a017c019005d0a7e0378afc852b01bc57a429380de2aea142c06f15a50a060378ad884fb01bc582426f80de2cf2136c06f1601097e0378ac684af01bc583424d80de270210dc06f1675083e0378b0e840301bc57441ff80de2bc20fdc06f163907be0378ada83d301bc55e41db80de2bb20e7c06f158107260378ace838b01bc55f41c180de2b420d9c06f1599060e0378af282db01bc59f415780de2c2207cc06f161903ce0378b10819701bc56440c980de2c2a061c92f1d3902a60108724814326bc02cc02100b1022e744802101163b541738ea08117515c0f4407582021bba02fc62f03de22bc3f387e9100a4824295405584c603cc142831106de0dc413685ed039100e605c81a71b65002e01c8d270072002c0b68cd2807303746998063172e002c66980391a5e13ac2a391d7267a575c197403980c62e5c0058cd3039e00e2005c00b166900e69d78d128017002c17d80dd00de0c7418f83131636334c6998c8903a637444198837110222a40318b97039e265c6898d2f03ca03740c48a151a56136c27e83a91a49002e1988151187e002c1a68cd3069632b4c318039007f1a6c9694039987e002c1a58cad2fde30fc005834d19a60d2c656986301be1cec139879d02f603740a692c301f25d9451f8d3304fa6232005c0dd187e05ec0a692c302a201bc58d800b012e)) (q (ReplayFast.packedGroup 6 0x1e440ea80ab0b02229c465808506b617dc30b86110a4225b466e84270731038606d804719c6065466d80d317ba337c5818ce10f2207540558581114a22041d393e318ee5d6c0318053019e151c0d282631bbd011e0558cdf008e014a055cf9509b6036c0428ce11606337c0558cd7018207d41c48409080217dc1d3928c8157036c0558cde81b7009466f8b031992338c035837701b602fc13b8bdc81b72c0c66f8cc909de57bc45387cf03aa039c05f8bdd0f1a391c66b8ce12ece61fa069c255090102ae0ca80da810b01945818cdf03aa053c0a3814d0276000c670879101a602ac222808514b6391caee8cd7281a11cc5ee40ab805a338402080651606337c0ea8cc903ea0e2436a83a700ae4d64c3f8cd719c6619c2124085828e019426d8cdf1606338405580d3010a036e66d84dd00a5034e03180cf01f602e4029854712d502ae016804119920d04b7b81f4810b00b4670813b028e019466f9305088a27f452d80ab19c6615c391808500e902ae58181d50c0e632c21d8cd726862f72023cb032bde229c4658a29145a3384303894124e25d2432a86570d5a1aa4921403999c21e2c3c88ce31a4e337a01ac03501a630c201ac03518560b1c0318b53039a000c61980390cb203043c884eb0a8e55f426e8167074e24546164035808e00e416380031866018c5a98c2b01a630c42a3820708161e4406081f5071200d422b404780c62d4c61580d31862151c0018c330072196416381cd01821e44abe83a7040e02ac613809d01c203a403280470bee536c33e843901dd034e9d980ab984a30ac0318b530072000c619802502ce181405597911861021e2a398d8807300e437580a0807330a4069803905f6309406d80d7000603c4616947b0786021c144935e81e330940b384b705f6036c0018c330c0a0b1c3118b2f00d651ec2308f0481b7059c0018c33058e2f1405f865b2e4e233c3e8806316a6073457280e51862027406d403981a630a401c8c2d0a025bc4597403980c62d4c17d81670902035c01c81e50a0e161c5978161144900e633a86cd079e000c61982c7186212ac27288a5114e2204465927112821954078803903ea0e4420640f1800630cc1638c310956229c3e788a325260412069cc2901a6059c0788127186213ac61541278f6230b42708c2a81e30b1c0318b53039a034c0b38003186603c408593b31861042ec0e95dd0ec63c32078c0030c0e30ca069c167184a034c055c0ab01b74ebc61340ab886a02aa069c0031866116461840b3813a03a2055cc25184e30ac054c38b03e9028601281668113139436690c1034e02aa043cc330c1230c41638c33074e1e441f1806b2446500203dc0010f2e56ea02dc0010f2e2634029404b800631a2012c001004a012c085833314fe5d94044853080970c7c012c001004a044408c850b276100960008e9d004a012c0008a79004a5d94298805b02a229da02dc0010e360222012c05b2eca00043a982f30f2e2554693853714f21cdc39a8e9d00c627843b483ed0e620c6c06d80a1004a02a42918a5301660d7404380d300f502a6a3d92c325fe615ca634087aeca1cc417d8457016609441ae8f81141e034c2be8101026616ca02dc0010f2e349c0318f368097104c3d540018042000200dc7930095000614580010d82006c3cb80a902920c6c1d18751010e1cec39c8731004a016c06b816480b71b0400d80a900020524382831b010e0e8c179871500b61e5c3a88739143a615c35f83fb0bea4b0c45c83c6815300043cb875100b61b0400d86bf0e760c9496d858b02963a24043d2c3042226b41348dda80b7053c010814d000250dcc3840018d721afc11d87970e8e021c0de976500021ae435f80a90a62016c3878e8a815304d4043c0010f2e1afc35c80a90a160bccbb2848101de44a4010805b093e0e1c61a912680035d94000401988a20322000c6b90d7e0004043840480035d943a387970ae6168c38789d10d82006c23792c305e605841a180190d821d1c3cb83f90db603c400d85a313a21c3c23781610686306c1aa85370152051c4f480b91a4e2de426e816901862d4c60382c718264c24093815f0ab2000409087d501d905a60b480a881e31afc3a3879707f20d3c36d86d90ae6168c38789d101521ae4360801b02fa0d1c1a6824b02de2ddc5b282fd21c6137426f8b790a4e155417996d101e210220bec6c10e8e1c3c2d1801b01521e5c4e886bf04960fe436c86b902de1b6c65182f3069e15cc97792c301e2006620487470f2e0fe436d86d90ae6168c38786c10036149c00c82a881e3051c4f4986902fa438c26e8b790aba04840788aad03d905f616182b71f4a3e7c24f8fa282c306b40dc89e9259d02a635f86c100361e5cbb280a902c205f416c825f04964b7a16cc0a90f2e05f436097650e1e274486690b484bf092c1b2417d81521e5c16c97650d721afc02d808701ba034400d82e304be349c061817d07fa1e44a06897e84bf0b8cbb286b90d7e021c06e833d0036097c5c28ba907a2074c998879306d660bcb8f8bb3106e2e4c43685852722110402942e38d721afc04380dd00b60344bb2801b05c6097c5c281d30f2650bc6938bb285c75d9435c86bf00b6021c06e80d10d820cf40b0801b069a4b7c12b8ce505f20b8c0be42f984ae4ffc0c48053065a33ba0b0c0a92eca) (q (ReplayFast.packedGroup 6 0x4d549914095812a000c225844f0ab2094ca94947b001e0ffc0aa815906ea1202098c42330890256001844b089e156405687470e92094ca94844903c251ec2018001012a514c8fc877b03be4112001c383000202b4196851d004214940a992ed02620594001809523f2476a04ac50d03ce0c52001c13100020cb4001852502a64bb43a49275012a070c0c880d523b61b9c96183ca82cb0cb4001852502a64bb43a49275199504c6000832d000614940a992ed0d361b1c2eb944b0e921d1c0108095272e10bc0b2835902620ffc0d88001065a000c0e1852505c2299423680d483630a9422241318d364e5c2178191076e36d492781310889059634d86c70bae10241b0846b1509054e00087490e8e02b41968003004202541299397085e1494224824f23c2064413180d50d2a0c9c2eb81b1076e36d4512904502a605540b2894283630ce48224095812a094a001c3830d7a1b1419687470e92094c328930700e2238423a947b089206c481582cf24f2000a196c0ad00c6158a056c3830aba15542a74003800602b2042c0030109015600180548017000c00542b980060ae20c8c003032107de00181f681bb000c06e402d800600b2192c00308410c6e00188d88633000c1ae42ff800639b217ec00322350be6001902085e3000c69042e580064172063c003018d0b8e00185ba85b3000c80642d7800626f2165c00320650b1e0018976856f000cc0642b180065972154c00314250a2e001931684ef000c5b042718006331a12fc003179909360018ce88437000c10d420f8006083a100c0030401072600181c88497000c5c6423b800631f20f9c0031a0d07c60018d0283db000c65341e5800633820ecc00319fd071e0018c0482db000c0b641bd80062f5a0dac003169506560018d7a831b000c6be41858006326a0bec00319f105e60018bc282df000c6a941698006353a0b2c1ed07d505860018730826b000c2228134826706d40174127817e02ecac8411d857a4292086cf91253a0632049c0931ef104265d58b83175a071c5d44105817a039a078cedb045644b2070c0631715036e15a81d8815b55fc29840ab937635d408e93291e5e341426e84eb049a4cc467d40a3af0a5914138409f87121b52049c10d045a37fa047c5c7014500c60188151266900c699a97f3011e03c42aa84710062456469380ab26be024c05692c522d25c5a049c47101d207d4018809f22b202ac9af809307c249a422394c72309024e9be8031013e02ac9af80db01c20f2c38680fd012605e2078c4710062027c69380ab26be4c2c0dc855501e2038405640f1a2b249fa070c0ab26be54748ac8d270062079402980db156a367c0e18418811f00c404f847101564d7c1e381f5011e49542aa80db80a607d48ac8d27006202ac9af951d015a1b5400282e4815b4b14056408f977e2a140478555085900c6055935f03ca4df408b810f266a142409f80310b06036c08485a70b5e2a3437480e1177e2a1450f92c5090103862d386370782109c9dd82f081b7000c99a847122b249fc06d93350a124564962845505ae14c464783c505dd036e99a85090163000c3114031a66a14240f28031280e188a018c0db266a142405892e700620bbc29840db81b6169c2ce80b1266a11c409f850922b202ac9af937d25ce1b549dd85ef1eee166c5b785651eaa0ec206dd159015655bc055935f03e102c608780ab26be02c424a8d91222d02c699a847122b237fc029937d019e0ad405584a5000a4b9c4bc8121294a02c48658ed10b7902c60c08a830a7d02ae0a79334810b047c2984039808e349c055804726fa02140908c9f01063324067803919b6338c36684e700a615549538cdc81575fcc0234085810a011c3cd8083199202ac0588fc70d1502ae0418cc91606009467180ab010a01ac023937d019e32dc67098cb0902335c28983a4815700e418c8046810b020c66480470156338406d850919c6182c042818919b9036ebeb8046815702ac0238d271ef502ae0238d270106332433c8b0300d6011c9be80cf196e00e466d8ce30d9a139cc65909f19ae07cc2984085806a011c9be80cf0072336c26d850900a6338c7bd86b10a8211ec43c4083a766011a01cc04709fa5f5c01c80830dce011c0f284fd075e0c4c01a8cc91a4e338c30582fb0dbe0e9c96c8b0300d6018c0678cb7145228b4670878b31965cf466b8bdd010a080cc0a82b10ff61fe43fb87630caa195c41688e711921bdc1f282150b9a028e3559242810b047c16540838072011c58187b12bc6335c1d3808319c64f1467081852aa1020e69380468073011c6938053010a02ac097804703ca136c63b835719c60c8c27686cf19924f143d880a319c200e466b80651f92196450b88c701061ca47c340ab808e4d7c0328003005a46fc67184ed01463322042cc77008e13f4042803505fe48bc8714085808e02146938ce2810b021402384fd060e028cbeb8cc90c16438cbae814d1e21028e023937d019e32dc58193c50f623384c658cd6810b011c581806500d64d7c66482fb063e4f143d88ce319c2335c7e486070145011e0018b0319be036c0ea8ce10f22021405585811142219c0708cd70cb25544b5f83a70bee011c20340e181c2011e06d850b008e338a070c063019e034c5ee80e1239e102c0238ce30cea337c58180db19c2) (ReplayFast.packedGroup 6 0xd2059c02502ce006c2968167052213ac06e4077932e0372011c41d13b226342ac950b02e216346c8401b804600d400d804b804a3aa2011d76500960a84011801b02ce09cc5e5865b017e19c446788c70fa24a6c1104023854207340318b5e8037012c1508077004602cc01a81d300362344783822b1fd1006e150804b004602cc01a89191066238c3c98481020e006c49b8c53004a5d2c0b38c610c0e27cc62d401b8542012c03b81f505be008c0598035020e0f3c07a80690f263a9c1c9883d241a006c14680e9024e480a00dc04b03ea041c1e78ea71f820a8401180b3006a006c1c480d50486018c5bc40f583263a5c03fc4471d4d01de01180b30046019408383cf0096273c4e982a1006a12043c98919032624f4a4e814100ee01cc12a882f18a602e405e8411103e29b45af842302ea027404d8c1f16f2319462593d528f615ac1f780f500fe0662083c02300960a8461e81070c1202cc01a848100c61e4c0e98193127a00a45af8a4f012e314c3b0820304a6047c11b8821183d02ce02582a104e60c8418b80b31795041e61e806b054102ce606880702cd02bebb0832a80470a840258023006a246441a88cb004a059c3c581070c0e19849378fc91796314cba589ba8047012c01281670f16018c5af8107015e0a840f196bd18c21b34303813109b604fc37e8c5b11d2239c42c88cb004649bc2908c531796268406b8c650bfe4e9c0598c4a826302bc012816700960a8492c8c0d100e09cc5e54107854202bc766806b187902be00e8c3d004a02bc1b340fd803a3b3206dc3b715d5029697f94bd0e6a1d3203aca1f020d01c64ae84c480634ebc3cd9337006100160028063171d001603a81891a0a03cc0f980a5031201d42ac815b01b605c407981f31a0a1d4c1d18cf50a8e51c45f181351a0a03cc0f9935d114e1f3c0dc81b7035a285c00280fd06263a6c4d687bd012e11d403840fd836e06b450b80051ff1036e0f981891a0a1e4406d815d02ee3cbc0cd8cf481b701d40f981891a0a03cc052c25d13b2102c67582070a8e33d203ac1891a0a03cc0f9804700ea018c5c7898717c655fc0f9879101e632a479787de80eb01d408a8b8e80eb07cc0c48d05008e33d4079898717c655fc65481891a0a1514079809d03e6057c3c89264803b010409881f5079e00747de81451fbe01d488282c10236421a03ac14f003a0f3c0fa8131028e3ef40a2807521e6401441e887100c601048718353139a421caa194c521ae12dc1fa893b044501761c480a5037500767d983cf03ea04c40a3814500c6010408d86ef139a03f40a1815300ba401442092350712007497683751bc23ce475380db2165017609881f5071237fc02e415380820f3c0fa8131028a046c4e284351e963a9a0a1c3cf03ea04c403981450dde03d4020811b02860f3c09881f5200a20f4438814f21c63f7c0a990f5214a1224a6290d9096e0fd449d83d882a70f3c09881f5200a20f4438814f21c60b04841868f0972122c83f84b707ea24ec1eb4145856a3f7a0a1c147027607d41c4810106d2130c37789df056a3ce4a614131893a053c02081f521c6127c1e7811b00ea43cc7da908302863cf44e284350261050e84184470263141485b40d581de0664753829c818f029c1de40ad8f3a62e49628f36814b0e249ef83830729025628e829720ce16bcaa04071a92233aa030c2470fb90026303800a8007000c2ae8030800700043a48747014a000c22f800900c2464c1c091b50c5a172c3278e75117603a490782511e1e41da030c00100061d243a380a500c20024114821f25961d9c8134009800201843a48747014a000c038809507124f7c22f8008812b0e240a795ce80e301c422f800301de3f6c7f481f929ce39d4074407180021d243a380a51fcd018600087490e8e02940388fe700060184a73807127be025422f80ef07ba00267ed8fe90c5a3784004923880e3000404a806129ce1d243a380a5000601c400094e7012e14dc07783dd001608ac30382ff1c3207ea038c0ef23260e048da803d0c5a01c491c409580c2539c0008003012902962e981a0812b03bc8c78fe3235659cc01e862d247202c4038c2252545018622f800301d201848c78fe3014a46aa030c0e908be000c000802100c64ef40fa830508ae49fc54d856306f6143c04c80611cea10548da920f107a52ea030c2d92325000e3a38749000202b4001801d0d8a00840308095083e01c421b839b193a14340f396f8812b000c22785592a52094a030c7490e8e000c227801d00421af4362844b00c2100c470809480c3007435e86c50006113c0308095a60e094a030c7490e8e000c00e80210896156447083ff0b4e47940aa8143099a10cc02bd47b09010076010800300024e5c0e18559012a02acbdc80c701aa007414483cb0dce085c822401d8e921d1c001855900024e5c04a80ab003a02b402b8061231214340f38a3e803b10cc00e8a96818f11a4a9295728157000c05580c7089e26b482240c78006112c0558409012a1d1c3a48001018e1a540df98c7090102ae04a80570006000422785590e8e1d2405580c70d2a094ca949503076e36d4098950300ee247a055c09507e6000c0008561089e112c2ac80ad0e8e1d2429b8253135a09cca94826704865d2c55981530536250c4dd8145136a02ac06d8e2e82a7)))) (q (q (ReplayFast.packedGroup 6 0x55c37980848033001c03d825709d600cc1c688a7119619c414288a511c602cc0ed88a32526228440f87f700320bb4185860700860f3c01880632afe030c0e78295070a006c18996bf2d56148408f87630caa191490b86a70d5204649a987e727c249cc3df8805050e080c106833500be482411f806d046100ce2a38063039d006603d8039003209f432c825709d6181c1d6401984ae13ac021805701f612041d38157274e032400c8539153d001e03d8043010e00e4031800700f6181c02180310066136c2728ced025e03ec67280c129fa4a3429b83a7126900ce0ea86072ea6042c488981f11420c342cd8ce501a2222c00d8513004611cc65080330111001e30383cf09d65d4cc0e9749114e195432b86ad0d52232c938808f2486001c91c81f4811f0de40fa4089881651dc6774087810e15142a480631709021e0ea807b0c0e4af49b888a70c8a190c3e78105020e01ec30394fd03aa010c04495330216021c27586a719ca0674676408980f61e440218031061a006c08a808909d606945c240898c0e5d241838791034a181c6d8865729fa07541e7810912b62e145b386a900ee25740448b8680b30164145408d81f2018c67380c33195021e3038db10ec6049203dc07b00c6092a03dc043006207c40f982b101ba021c04682a90136023c00d82fb041e13acaf788a70f9e07542b3807b041e4b44925824d004600e204dc08d05f605f436680dd011e006c2a3820f09d657bc451929303aa08b494786a70ace027c3a9408d82fa1b3406e808f0036151c10784eb2bde228c94988a511c620640ea808d0d4e1d4c04d9829291a08ec289809f83da01ec0af855901da079204dc20f09d657bc45288a70f9e220407e831304760ea40ec924b0ab200e2043c043006207c40f982b1011e006c2a3820f09d657bc450888b10ce207c280809b05f60aa4ae995ed21f648c403b944f244a07b412a8287049a0e9c23c87590182118c2338761066a021c46b409b808614040f9803103e2083c27595ef114e1f3c45288e303aa438c189823b0d960a3c353811918d658f412687bd01821214073408f8a8e083c27595ef114a238c43d81d5061a1ac4b4c84b30df205f423c86c92fe1021694b829480870b9405880310086027c00d809b05620c3405d81f1148229140708cd100c60dfc03589fb19ce021410198150ff61fe43fb87d111ce2324925808f0cfd0216018808516f244b205dc09b0086075404f801b061a0b9405d81d5061a13bc07595ef114a588406e40bb818a002a047c30d0d061d8c32a8657011e1bda04dccd505ca010c0188d0503aa07cc3c889fb00d65cf45f18ceb0cea035c0318ceb000a34040f98791149a2e3c9c69853264225ac70c8b8901364dc204fc04305ca00c403180c3013e34140f98005149a33545c787912e7a27ec680938d00d62f8c675985312d638645c49371264219d406b809b914a02f405d809b0ec22154a04896d08160d7ca8284770906483c1d3883d11ca0f9204fc03100c6030c02182e5013e3344794800b0216607c1778bda813f00c415880630186010c172806b013e07c45c5973d17c205041d3814306261bcc65295ff03e201ac1f3885310b6215c42a881f10fa1ff43e988e71192492c07380e32d6619fc29081a70ec62ebc2628cf72462574c14382031c120cd44ac823082870e9c01881f105ca31ecaff95a101650506018809f00c6030c02182b103e227ec673973d28f62f8204fc04300d602c451084ef074e57bc4528855013e57c209ac0bf06ed0316794810a80870b9405880f3026a018c02140a98cd60282021c20f006203e413684ef0186577445288a1114e238c44588cb01664d5c0ed8285018a48643538753015214dc02180c8815309b42ac80390152095a062c76315c9010e18996010a260a54a3b840b018a0ca47cc86d7041a3f74b628043222904d6079826d006203e4107801b061a018c06180ea826361542404127a56e41c2083c44703e903ee1db8056814757ac050c9ad090101ee0ec80dd02fa505c0f6405b81ae19d407d83da80974524051403b85aa0aec00d40238ab24c7c011403585d24bf47e4401b806201ec173801b090201ec01d80352eca059c59a8317100e302a01ac01b00f6034200dc273006a012c03d801b00c62d6200dc07b0036152429e805b18b100d601a804b003607540b3803b003614dc3c887530d4e062a025c27300f600d4025926680f7018c08380a1006a006c03d803b03d2075c95e88ad1072012c48c40a1824e041c0318273168101ee083801b0a6e151429c81310142006c29c8545020e00ec01a806303d22d7406782db0e7201ec7544127820e006c09385370a8a14e40698131a5821ce462481dd16b9028600d84eb0141049e083812700c607a2093c03b25aa006a083c107014104160338104823f17e432b8b88820f006c0e8803b0a8e4af408382fb003622b441c9823166a00d2083c01b09d6074401d8547257a229c46588a511c609ea07ac2fb166902ce367830701650356315872b248502ce3038bae80ef1404b78403b803603540b3878d016600d4100806303c609dc139825f017e0ddc3ce8b35062e291c0fb807711e6021c12d86310075021e04e854c8077080400d81f5209a48e472c803b010d01de00d80d502ce018c13b880d115201da06ac0b32eca) (q (ReplayFast.packedGroup 6 0x4c00a8275043100d601a814f05e6100c0108151058a006a01ac14b027e0544031803500ae17a402180b080af00d40a8806300ae000402f8067808a046c01d405f935a4b0c55c87a30901015e0a8814b006a018c96180570062070c28682170d4a5a4ca258dc680af018c0a8803b01fe473401a89ad00972cd42404043989e1c5c96197730bc20cea01ac035005202c416b975b2b3900e617b9454806b054400d80290067008415d4029829e096200cc4912c8900461318e88800b00c40028019000e0c3c56580050032018c06184810052001c1878dd1079e02c401980110436198427684f88023090c00380c3061e374441b87d11bbe0042019c0070c1600cc0d99721053d00ce353800701860c3c6e888370fa220cc47188190fee0ac4305806b00221f5c11a8a4f225a069c1018b7908361fbc08c88c51f322db407b958109da26a2014c007061e182cb4b80d909da1d8c48b80dc803303d4002860b079e02c400c814d21cd00668f2801b01ea018c002860b003200a475b81d101d60372014c273005206d409a81c8805303ac0cf81d50526196cacc8261015e07141019881019500661e780050c16018c07a91e5003602c4896888d043606cc139878b06960a0414f9863318e1a9c0ff86cf102e237a002c063000a00643048028803300cc00c800509b60f3c0f3812f006a00e412186a109aa521c268877b0dc6012a01cd5f7227d00d61e780b1225900ce1398019800a12040318019006606340e3816d02f201ac0e680bf01ce1f243e7929b114e15fc3ad8b3511e60c5c1028184806700643048033180609bc5e0806b039a6084c638c9880671e44274803303822d340ea973c806700d45c44019803200a60c684e901b9006600c879109d215dc01481c12e7a2d32014c7910a6e14f4014973d01a100a60e592c0803314dc5e092c10e7235e46b74005879e02c40028481005218240318033007200a43048043171207442bd87610ca6196c4dc88a1114e07bc44587cf00d60064925840d074e2fbc05c847717ea102c4668c00808700a430483cf01620cc4137806b039a039c3e6885507d20f9c1c483a70da900e68968029006614dc0bf8039180609bcb9e87890ea21ce412440398a8e5afc01ac65b01a100ce0e08b4d303e2f02014c18d038e05b405f806b03aa039c3e788a70af61e7429b87510e72065429d853d02de07740bc4005800a0634139800705063aa418196a700c606140bc86f3069209c2002c3cf006609540588029000a0bec1398df1000e0c0c754830900c61824101803520ae09bc5e08f1900d6331489f9833056636a441988370ec21fdc3e8882104624adc00840358406001c30483cf01625774b5388a5114e1fdc3e788cb0152085401a81831e320f4a01ac06b002208c495b8ebc80530f3c01980b104c618e4014403384e6001c21e81d304dd00a6058827304c6099c1328609000e04c43c9836d050600a44688cc5225a20cc41b826f0caa0d1c42a87f70fa201ac1f482350022111c9d640058c1200cc139800480671e4c1b682830b6a20cc1378d5d0fee01ac62a914880474f4c765401980d6520200bd60503e9004603580e2800f0094002c031000a03e400381cd01c1001e018800501c200c40028d05056201ec3038cf101f2010c00384db265200446738fc91192233c471886d2aa20e9ca27963d20ae1b243b587730dee1a9c3a64011806200146788d05000e00cc9944007800a00c403d8d050c0e33c452080f900860f3c0038cf70d9a004422f8017128249c433885210caa195c5f0801911d2220c3e88859020a268467e93a70106191404e812b01ca11f40d38070803300c4002807b1a0a010c678800719ee005c3388be11282195c32a92710d9a05ec1588607148a290405989f30dea31ec17d830d0d4e1ab4354801b24861d4c21a81190ac649cc36b805905d610a49f240178d9a0ac430380f91192233c47187db10b202cc4f986f518f60bec18686a70036159c3a98ca50a6e057c47f8cfd004603b404140118d9a0ac43038a45148203e4673808d018200d47e4801700d2019c01c88c9119e220447187d110da11fc37a80e52aa21a9c35686a901320eac00887530fca15642078cfc800f00140188d0501f201ec0218501000e232446788e310da02cc63d96f1289e4acc6734007808600140188d0500f63f2407d8ce6800b01ec3c88043000e00145268a5101e610f467a8d010a724d74450940d10ce222c5f180190c0217ec02b812d00be33ec47f847b09ba32a40d183a700da33ac06b91cf13e2102c8fe8b8e80db11ec29c935d114e1f3c08288cb1142222c433879125a25244103867b2ec601a404080d5134214640b187c280bf03cc2808077289e4acc675405780f6010c0038cf5087a1e4407980051a0214e49ae940d17c600642fd8601114e232c4508867114a22045288a4d18fe0d5c02b8cfb025e14040198ceb0cb2554433d83a709ae5d8c06a8278806703ec021401981e60014680853926ba229c46588a11116229444094fd0a4233ac06b801918fe00cc67d805789ba0ea2019cc6b01b601e423c845280330014680812d00ee33ec47f89a1195227c45c7400780f6010c303800704ae13ac019838d114a229c47188cb0ce20a1400c80c9075a13ac05981db0c0e1e443b186590dfa09f418680770036) (ReplayFast.packedGroup 6 0x44dc10e814913f217a46278dda804700441e78435004e013401d802100b6010415a802280b70134066403980721202026c04d00d2094c008831d022e12041928265048a0c440a4805b025215b2026c06904a6015402640698036009c005805101be00fc89b821d002627e42f489ad04264964050405185e64d54008c0270016004414c803a8083009c005801b00d2017a008c011063e004421a82b5000a3a9c0fa4011804a004405a8251086a009c058800500a60524020837104e6009c05880530082006c17981fd062e002c5238647255a59b474f404180364cac1dd4011886a009c005805100da0ad401d825305ea0084008800f09020104753406d80a201ae013800b003600ec02f802100d33a2c0338057844e015a01cc00b259e078c01c4067801608a41158ecc80a310d4129805100ce0bcc18f82b51d4e015405892ac80cf009400d805104a602c403382730486018c1dd805280cf120400d80b1004e002c031831700a60af4030c06100ca07ac7634065804e0874115901c80c3320c2404051800a0c7c013800b00360bcc009805101be427489b83df14b10146009805080bf002c76d82c31d99015e15e908480a3002c951403f804e0b2408e4039a4b22ac2013c2f3004e009402c80270072006c01f800b091a0b24045403f80c603fc16e805080730b3401380210072002c01f92cf00ae0094163944b0559015e0138021004a046402c8f9880970094058403f804e008401c800b143e045c0a5813f150a012c05882d7007e140c1568e1d0486249c4f7826b0545012e013802100320ad400583cf04660a9c7ef80ee807f02c4bad826307660e7a013c04b007e00e41398027004a54aa029c00b01e1009e01f804b0072006c00596d920b61a6c07f80630292009c028d1cd04a5012e166803f8016445201cc0390096002c2408013007e058416392592b3900fe01c804b0902090400d8051007e002c82d405180165b62020d765000900e6025831d090100d60058eef043a40fa016c00b1dad008e753800e803f0094163400f8046002e00582f3029a003c00f8173073a01040a7814700a20cba00fc01f001f00e4240814d000e0bcc0058065079e01cc07e82290612006c016800f1d4e10ac1c0400f84aa003c3dd402d800e00d40164051873a00b401080b1059637645b184ce8073053459a400f84c645e40938f568017003c032800b029a03f2005c14d166a4eac028866b001e120418c877b0eda19cc33a802501620014369866b012e569c0ac800b0162001c03287b503260fdcb7c400f85f608a40078039275619ac028912d0586006c07a8481063201843398047071e254a023c481000a0bba01cc03901ea001c24e8ea88073018c2a9976500e6001c18480a70051003e17d8039001d003613980098902018c025831d062e011c0a68151258600241088a3e80131204031804b05f60584002831d0036011c0049459029a0c5c06892c30422014c00696d880a72d242758b4c801b0c74068945902a2053400d831705f6078c1a5800d0a5e06e46f3840880132fac5a1800900622f9c75b80d0801b2f5400681bc801300245f5404780960544025814d009605841638481062e0c748ef827f25ca0084179801b06e2176c02387750802034484e88b7186a3ea2023c04b090200841b8874c801b00345ec4043804200ea01cc02105e600b424e801b008201cc0a3813b0072115c4ef82ae8073010452d82ae806b051c039801d02760c240638029a7ca006a00bc31d003500560a78013002a006400b82f3008a26440538403021e4f0c822401782a2005c00c814f002600a41688e89135a02b42404029802a005c00c814f04a63a2401d97c526b6100a00bc25300c600a400c8151029e00442408e890026005c0d781770e8a38f41b98ab0802f00640a8814f0022540c00b4029827e052c4fe801323ca120412180748033054400a850b00b2063a00ac043002a47940094015801600c429b801309b6120400380630186009417795092d620ae4ba38d30802700d40098509002a160c99b84fd01624eec014401380360544009804502363d2a009c0470072004c03192c302a20bcc01a80190b3a169c2f585f30bce0c040298491082d014e2d4801b0386164a023c039002606e400a80632586343417980350a02011c22b846b012a4874c2f4047806a1404009801502a2019c59a87490e8e2a7424040398026018c9618d0d006a011c280803908d653ec1e640478026018c6868035007211aca7d97b88073004c01a81b902a2018c00a801b14f632c495a82ba8027052c0a88063002a14dc17984db150a376c0ae80130ac6610459a817701860c1493f80470242061cb53929302d220c49ce4013802a052c0318ddb05e600d401c83f108ae02ac00940398296018c6ed8a85258604fc179803500720f242d381288073052c0318ddb05e600d4b658015006a2a1403192c300261d2423281a88027052c0318ddb150a273409c813f02a2006c1298239066e040c01c8e250b16098c2d08012802b018c961806305e600d40a7815100a60fc400a845d1ece033c0748fd303023fe200ac0631a1a054400d80150055014e0318d0d02a20bcc00d801508e23d9c029401586fa0052029c06302a200c40678053008634442a3912b166a418a021c0250009005625f8f4a8027))) (q (ReplayFast.packedGroup 5 0x2203cc2551a2901de000809080eb0ad48294073856a3e2a038d149001101be0008ef080db0ad4961406b856a45a2034c00923a6006a033c0011b6d01967cc801a80c3006c50f800880bf0ad44e6405b856a389202bc10f00350156166801a80a70c4c00d405180023eba026c0011f7501260008fb88087098c0044041822e006a01fc0011f6900f60008fbc807300047c94035800208ba019c0011f7d00be1218008805b082c004402b80023ec2013c0011d2d008e0118013003612740019114804700040018fb280270c24003400b80023eca001c06300160ad40098027002a008c1b8800b056a0c8409e802b258600b42ac80a5005e079c96c8b1500060462017c0011fc500b6000915900de3f9c83682d880570c8400a92c10ea650dc39c93bd297a4b6400081e71fea3fcc178402780160ad4009802306e20dbc90d402380c6009417d8015001600c415a801309020c8c01181e724fa040491b91cd0145008e00082fd1fe900560a6845b0022002a007c0370886263c2cc8390801705440a6800100360b34169800b04a2015451f8e9f121e3a340868691002a3a4c18e848104ca094402a800f121d005625686b6801f091412181152db200040248e9f05a6052460b810f0ada04cc3a985590a4a04842208ddc8017000400d82d3059a094c0058e9f2db2191c746810d057e10d4037400b80360c7400d82d3090209a412982cd00de043c05b856c8003002c00080270066003a008c2b50025003e0058001004e019c02f80572259002e00080270086008c000801126b6003c10487e9241a002c7458e8900ce00ac016801508e2002c0008ff900ce3a24adb893f004600449ad800f04121fc43e2803d1d16009c0cb8253012610fc8158ea707aa3bf2015c011004e09544d6826304e601149ba83b500560cfc2cb807d02420bac2bc823d20f500b600580391d11008e0008027007500060a88001002201ba000c2f30002006c18f801b022a006c1298055000a008c16380b101be094c02a801100160c740a4813d022e043c24089fd005e06ac121813702464bac3288a8102420aaa011c00b1d3e243c03f92ac80030044013800b056a004c03782530002037c01f9137043a27e413180a124b24b92000c01100a60af40378253004e002c031800104e60c5c030400180a60af401f8253004e002c0038481068e0d344d6824300020c6c0328ec6802310d40138011079e008c01d802100d60ad475382f3001d008e0288435004609441798011079e010415a8ea701be00b4005831302a21ef4089402d804e002c28880351d8200b415f90408083008c05a80270016006c02880df007e) (q (ReplayFast.packedGroup 4 0xc0008b35000a02c4003801b009a0be41788031306e0bfa001c003009600060068b35001a000400e801300f50006004800d002a008401d82f3079e004c00f80d3007a014402d8e8f000200bc91c862f007100260068015004200ec0208057001e009417980d300c200441f88019029604fc119800900de00a4218802d0b35004600680d3002a009400380210076003c03182f30022010c0178a0500ee2c5c1878cc28023003401d800f004a0bcc008801700d21dec0324017802a009402c40118b36288c03b400f802a003417983cf01fa01447478021007a00cc01d800f000248e402485990c5a013c01584a7299e00fa006c0112eca004400b801501be0b1c18b806323be0034128804500da165c351400d802a037c008836f001a04f415b825330c601e200bc01700230534031801501be044400a80d305e6009c00881491dbe00d401b825100e201b40114037802a009c0a4803501be094c16e811900e900d605085e9189e011402f4027802a0b1c069803500aa005406f82f3079e04f40a48057008205440308009086200a41df8a9900ee4c740fa8067004e00dc027403585e6080c01a850700a656c201ac015000e0bec2fb80c305c65c1c01a402380e622e200ac015166a008a00dc04700350006000805c80f7127400d400982d6) (ReplayFast.packedGroup 0 0x25000a00040018007001201ac005400980062cd2003c02500c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37655 : (runProg 6 (evenMask 217) (s37655,get4 s37655 0) p37655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h40 h74 h76 h82 h84 h86 h88 h94 h104 h106 h118 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R (R Z7292 u82 82) u118 118),(R u1 Z3 1)⟩,⟨(R Z889 u22 22),Z4470,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1866 u104 104),Z5501,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u20 Z2660 20),Z6458,(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3719,(R (R Z7571 u40 40) u104 104),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4636,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2089,Z5608,Z2089,Z2089⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6724 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3886,(R Z7685 u118 118),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1398,Z4849,Z1398,Z1398⟩,⟨(R u76 Z2277 76),Z5745,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3099,(R (R Z6864 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨Z691,Z4180,(R (R Z7777 u40 40) u104 104),Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5139,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2479 u40 40),(R Z5962 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3260 127),(R Z7175 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,Z7331,(R u65 Z26 65)⟩,⟨(R u20 Z978 20),Z4506,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1901,Z5529,Z1901,Z1901⟩,⟨(R Z2697 u84 84),Z6536,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z272 u22 22),Z3758,(R (R Z7613 u40 40) u104 104),(R Z272 u22 22)⟩,⟨Z1265,Z4680,Z1265,Z1265⟩,⟨Z2139,(R Z5656 u106 106),Z2139,Z2139⟩,⟨(R u113 Z2955 113),(R Z6763 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4002,(R Z7707 u94 94),(R u15 Z525 15)⟩,⟨(R u76 Z1439 76),(R Z4869 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2328,(R Z5772 u106 106),Z2328,Z2328⟩,⟨Z3120,(R (R Z6906 u82 82) u94 94),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z730 15),(R Z4344 u106 106),(R (R Z7818 u40 40) u104 104),(R u15 Z730 15)⟩,⟨Z1761,Z5160,Z1761,Z1761⟩,⟨(R u113 Z2527 113),Z6018,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3635,Z7361,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1048 u22 22),Z4537,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1934,Z5549,Z1934,Z1934⟩,⟨(R Z2750 u118 118),Z6590,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3816,(R Z7642 u94 94),(R u15 Z309 15)⟩,⟨Z1297,Z4757,Z1297,Z1297⟩,⟨Z2211,(R Z5690 u106 106),Z2211,Z2211⟩,⟨(R u126 Z3004 126),Z6808,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u76 Z599 76),Z4036,(R Z7729 u94 94),(R u76 Z599 76)⟩,⟨(R Z1495 u94 94),Z5088,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2355,(R Z5798 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3164 127),(R Z6980 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4384,Z7839,(R u79 Z752 79)⟩,⟨Z1801,Z5188,Z1801,Z1801⟩,⟨(R u49 Z2543 49),(R Z6198 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R (R Z7427 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),Z4580,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1998 u40 40),Z5573,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2824 63),(R (R Z6644 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3859,(R (R Z7667 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1366,Z4817,Z1366,Z1366⟩,⟨Z2245,Z5722,Z2245,Z2245⟩,⟨(R u127 Z3057 127),(R Z6838 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4152,(R (R Z7751 u40 40) u104 104),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5112,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u126 Z2394 126),(R Z5839 u106 106),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u63 Z3238 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4428,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1834,Z5460,Z1834,Z1834⟩,⟨Z2619,(R (R Z6266 u40 40) u104 104),Z2619,Z2619⟩,⟨Z3463,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3539,Z7297,(R u1 Z7 1)⟩,⟨(R u20 Z926 20),Z4478,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1870 u104 104),Z5512,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u20 Z2666 20),(R (R Z6468 u40 40) u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,Z7577,(R u65 Z226 65)⟩,⟨Z1236,Z4644,Z1236,Z1236⟩,⟨Z2105,Z5614,Z2105,Z2105⟩,⟨(R u88 Z2903 88),(R Z6748 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3939,(R Z7689 u94 94),(R u65 Z450 65)⟩,⟨(R u20 Z1405 20),Z4853,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u76 Z2287 76),Z5753,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3106,(R (R Z6868 u40 40) u104 104),Z3106,Z3106⟩⟩,⟨⟨Z695,Z4316,Z7783,Z695⟩,⟨Z1712,Z5143,Z1712,Z1712⟩,⟨Z2503,Z5982,Z2503,Z2503⟩,⟨Z3264,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,Z7338,(R u65 Z30 65)⟩,⟨(R u20 Z985 20),Z4517,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1912,Z5534,Z1912,Z1912⟩,⟨(R u49 Z2701 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3762,Z7629,(R u86 Z285 86)⟩,⟨Z1280,Z4696,Z1280,Z1280⟩,⟨Z2147,Z5661,Z2147,Z2147⟩,⟨Z2968,(R Z6768 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4007,(R (R (R Z7713 u40 40) u94 94) u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1454,(R Z4883 u106 106),Z1454,Z1454⟩,⟨Z2339,Z5779,Z2339,Z2339⟩,⟨Z3124,(R Z6921 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z739 15),Z4354,(R (R Z7824 u40 40) u104 104),(R u15 Z739 15)⟩,⟨Z1770,(R Z5165 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2531 113),(R Z6036 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),(R Z7224 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3642,(R (R Z7378 u40 40) u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u86 Z1057 86),Z4542,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1944,Z5554,Z1944,Z1944⟩,⟨(R (R Z2775 u22 22) u62 62),Z6616,(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩⟩,⟨⟨(R u79 Z331 79),Z3828,Z7647,(R u79 Z331 79)⟩,⟨Z1306,Z4762,Z1306,Z1306⟩,⟨Z2218,Z5708,Z2218,Z2218⟩,⟨Z3018,(R Z6818 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4044,(R (R Z7734 u40 40) u104 104),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1503,Z5098,Z1503,Z1503⟩,⟨Z2363,Z5804,Z2363,Z2363⟩,⟨(R u126 Z3215 126),(R (R Z6990 u94 94) u118 118),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4396 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,(R Z5424 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2547 49),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3682,(R Z7441 u94 94),(R u20 Z153 20)⟩,⟨(R u88 Z1161 88),(R Z4595 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2015,Z5581,Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R (R Z6652 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3863,(R (R (R Z7671 u40 40) u104 104) u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1375,Z4823,Z1375,Z1375⟩,⟨Z2253,Z5729,Z2253,Z2253⟩,⟨Z3068,Z6843,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),Z4156,Z7755,(R u79 Z646 79)⟩,⟨Z1629,Z5118,Z1629,Z1629⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5844 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4438,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1844 u40 40),Z5470,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2624 113),Z6311,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,Z7320,(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z4488 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1886,Z5519,Z1886,Z1886⟩,⟨Z2681,Z6478,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3738,(R Z7585 u94 94),(R u65 Z237 65)⟩,⟨Z1247,(R Z4657 u106 106),Z1247,Z1247⟩,⟨Z2125,(R Z5633 u106 106),Z2125,Z2125⟩,⟨(R u49 Z2921 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u74 Z491 74),Z3959,(R Z7693 u94 94),(R u74 Z491 74)⟩,⟨Z1421,Z4857,Z1421,Z1421⟩,⟨Z2300,Z5757,Z2300,Z2300⟩,⟨Z3111,Z6875,Z3111,Z3111⟩⟩,⟨⟨(R u74 Z708 74),Z4326,(R (R Z7799 u40 40) u104 104),(R u74 Z708 74)⟩,⟨Z1733,Z5148,Z1733,Z1733⟩,⟨(R u49 Z2510 49),Z5998,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R Z7187 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R (R (R Z7346 u40 40) u94 94) u104 104),Z35⟩,⟨(R (R u20 Z993 20) u24 24),Z4522,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z1922,Z5538,Z1922,Z1922⟩,⟨(R u49 Z2713 49),Z6551,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3767,(R Z7634 u94 94),(R u86 Z290 86)⟩,⟨Z1286,Z4710,Z1286,Z1286⟩,⟨(R Z2158 u10 10),Z5672,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2981,Z6776,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z550 79),Z4016,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u79 Z550 79)⟩,⟨Z1470,Z4890,Z1470,Z1470⟩,⟨Z2344,Z5784,Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R (R Z6939 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4362,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u79 Z744 79)⟩,⟨Z1788,(R Z5173 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2535 113),Z6092,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3321,(R Z7230 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,Z7384,(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4547,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1968,(R Z5559 u106 106),Z1968,Z1968⟩,⟨(R (R Z2779 u22 22) u62 62),(R (R Z6634 u40 40) u104 104),(R (R Z2779 u22 22) u62 62),(R (R Z2779 u22 22) u62 62)⟩⟩,⟨⟨(R u79 Z341 79),Z3832,Z7651,(R u79 Z341 79)⟩,⟨(R u74 Z1324 74),Z4766,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2236,Z5713,Z2236,Z2236⟩,⟨(R u63 Z3031 63),Z6825,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z4136,(R (R Z7741 u40 40) u104 104),(R u76 (R u74 Z607 74) 76)⟩,⟨(R (R Z1525 u22 22) u62 62),Z5103,(R (R Z1525 u22 22) u62 62),(R (R Z1525 u22 22) u62 62)⟩,⟨(R Z2372 u62 62),Z5812,(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨(R u126 (R (R Z3227 u94 94) u118 118) 126),(R (R Z6994 u40 40) u104 104),(R u126 (R (R Z3227 u94 94) u118 118) 126),(R u126 (R (R Z3227 u94 94) u118 118) 126)⟩⟩,⟨⟨(R u15 Z762 15),Z4406,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1820,(R Z5436 u106 106),Z1820,Z1820⟩,⟨(R u49 Z2551 49),(R Z6218 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,(R Z7252 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z174,Z3697,Z7450,Z174⟩,⟨Z1181,Z4606,Z1181,Z1181⟩,⟨(R Z2025 u104 104),Z5589,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),Z6686,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3871,Z7675,(R u88 Z393 88)⟩,⟨Z1388,Z4834,Z1388,Z1388⟩,⟨Z2263,(R Z5734 u106 106),Z2263,Z2263⟩,⟨Z3087,Z6847,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z657 79),(R Z4164 u106 106),(R Z7761 u118 118),(R u79 Z657 79)⟩,⟨(R u88 Z1650 88),Z5128,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5850 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4448,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1852,(R Z5481 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2635 113),Z6404,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z7282 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R Z7325 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z969,Z4496,Z969,Z969⟩,⟨Z1896,(R Z5525 u106 106),Z1896,Z1896⟩,⟨Z2690,(R Z6504 u94 94),Z2690,Z2690⟩⟩,⟨⟨Z249,Z3745,Z7591,Z249⟩,⟨Z1257,(R Z4664 u106 106),Z1257,Z1257⟩,⟨(R Z2134 u106 106),Z5648,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2946 113),(R Z6759 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u74 Z502 74),Z3992,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u74 Z502 74)⟩,⟨Z1427,Z4864,Z1427,Z1427⟩,⟨Z2318,(R Z5768 u106 106),Z2318,Z2318⟩,⟨Z3115,(R Z6881 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z721 u94 94),Z4340,Z7803,(R Z721 u94 94)⟩,⟨Z1750,Z5155,Z1750,Z1750⟩,⟨(R u49 Z2518 49),Z6006,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7199 u82 82),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R (R Z7355 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z1037,Z4530,Z1037,Z1037⟩,⟨Z1930,(R Z5544 u106 106),Z1930,Z1930⟩,⟨(R u113 Z2739 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3792,(R Z7638 u94 94),Z300⟩,⟨Z1290,Z4724,Z1290,Z1290⟩,⟨Z2191,Z5677,Z2191,Z2191⟩,⟨(R u126 Z2992 126),Z6783,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4028,(R Z7723 u94 94),(R u79 Z557 79)⟩,⟨Z1491,Z4896,Z1491,Z1491⟩,⟨Z2349,Z5792,Z2349,Z2349⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6974,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4374,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u79 Z748 79)⟩,⟨Z1797,Z5179,Z1797,Z1797⟩,⟨(R u113 Z2539 113),(R Z6186 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3326,(R Z7234 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R Z7395 u118 118),(R u65 Z126 65)⟩,⟨Z1142,(R Z4564 u106 106),Z1142,Z1142⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5567 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u63 Z2814 63),(R (R Z6640 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3848,Z7659,Z349⟩,⟨Z1355,Z4809,Z1355,Z1355⟩,⟨Z2241,(R Z5718 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3049 127),(R Z6830 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4144,(R Z7746 u118 118),(R u76 Z611 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5108 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u126 Z2382 126),(R Z5820 u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u63 Z3233 63),(R Z6999 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4414,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1827,Z5452,Z1827,Z1827⟩,⟨(R (R Z2593 u82 82) u118 118),Z6243,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3454,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3708,(R (R Z7473 u40 40) u104 104),(R u76 Z185 76)⟩,⟨(R u88 Z1217 88),Z4616,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2083,(R Z5601 u106 106),Z2083,Z2083⟩,⟨Z2859,Z6715,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z426 1),Z3882,Z7679,(R u1 Z426 1)⟩,⟨Z1393,(R Z4842 u106 106),Z1393,Z1393⟩,⟨Z2273,Z5740,Z2273,Z2273⟩,⟨Z3094,(R (R Z6856 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z669,Z4172,(R Z7766 u118 118),Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5134,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2475 u40 40),Z5864,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3256 127),Z7031,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4456,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1859,(R Z5489 u106 106),Z1859,Z1859⟩,⟨Z2652,(R (R Z6423 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3512,(R Z7287 u82 82),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,Z7294,(R u1 Z4 1)⟩,⟨Z917,Z4472,Z917,Z917⟩,⟨(R Z1867 u104 104),Z5504,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u20 Z2662 20),Z6464,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3722,Z7572,(R u1 Z213 1)⟩,⟨(R u88 Z1228 88),Z4638,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2090,(R Z5610 u106 106),Z2090,Z2090⟩,⟨(R (R Z2884 u24 24) u40 40),Z6727,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3931,Z7686,(R u65 Z446 65)⟩,⟨(R u20 Z1399 20),Z4850,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u76 Z2278 76),Z5747,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3100,(R (R Z6865 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R Z692 u10 10),Z4182,(R (R Z7779 u40 40) u104 104),(R Z692 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5140,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2492,Z5970,Z2492,Z2492⟩,⟨(R u127 Z3261 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,(R Z7332 u94 94),(R u65 Z27 65)⟩,⟨(R u20 Z979 20),Z4508,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1905,Z5530,Z1905,Z1905⟩,⟨(R Z2698 u84 84),Z6539,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u86 Z276 86),Z3759,(R (R Z7615 u40 40) u104 104),(R u86 Z276 86)⟩,⟨Z1267,Z4684,Z1267,Z1267⟩,⟨Z2141,Z5657,Z2141,Z2141⟩,⟨(R u113 Z2956 113),Z6764,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z529 15),Z4004,(R Z7708 u94 94),(R u15 Z529 15)⟩,⟨(R Z1442 u84 84),Z4872,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2329,Z5775,Z2329,Z2329⟩,⟨Z3121,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u15 Z731 15),Z4348,(R (R Z7820 u40 40) u104 104),(R u15 Z731 15)⟩,⟨(R Z1762 u106 106),Z5161,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2528 113),Z6019,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3297 127),(R Z7221 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R (R Z7363 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u86 Z1051 86),Z4538,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1941,Z5551,Z1941,Z1941⟩,⟨Z2756,(R (R Z6603 u40 40) u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u15 Z317 15),Z3817,Z7644,(R u15 Z317 15)⟩,⟨Z1299,Z4758,Z1299,Z1299⟩,⟨Z2212,(R Z5691 u106 106),Z2212,Z2212⟩,⟨Z3006,(R (R Z6811 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z600 76),Z4038,(R (R Z7730 u94 94) u118 118),(R u76 Z600 76)⟩,⟨(R Z1496 u94 94),Z5092,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2357,(R Z5799 u106 106),Z2357,Z2357⟩,⟨(R u127 Z3165 127),(R Z6982 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4388,(R Z7842 u118 118),(R u79 Z753 79)⟩,⟨Z1809,Z5190,Z1809,Z1809⟩,⟨(R u49 Z2544 49),(R Z6199 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,(R (R Z7243 u82 82) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3668,(R Z7434 u94 94),Z139⟩,⟨(R u88 Z1156 88),Z4584,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1999 u40 40),Z5575,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2826 63),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3860,(R (R Z7668 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1369,(R Z4819 u106 106),Z1369,Z1369⟩,⟨Z2247,Z5723,Z2247,Z2247⟩,⟨(R u127 Z3061 127),Z6839,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4153,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u15 Z631 15)⟩,⟨Z1606,Z5113,Z1606,Z1606⟩,⟨(R Z2396 u106 106),(R Z5840 u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3241 63),Z7010,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4432,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1838,Z5462,Z1838,Z1838⟩,⟨(R u113 Z2621 113),(R (R Z6267 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R (R Z7300 u40 40) u104 104),(R u1 Z8 1)⟩,⟨Z960,Z4480,Z960,Z960⟩,⟨Z1871,(R Z5514 u106 106),Z1871,Z1871⟩,⟨(R u20 Z2667 20),Z6470,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u65 Z227 65)⟩,⟨Z1238,(R Z4652 u106 106),Z1238,Z1238⟩,⟨Z2107,Z5615,Z2107,Z2107⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6749 u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3946 u106 106),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u65 Z452 65)⟩,⟨Z1407,Z4854,Z1407,Z1407⟩,⟨(R u76 Z2288 76),(R Z5754 u106 106),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3108,Z6869,Z3108,Z3108⟩⟩,⟨⟨(R u74 Z702 74),Z4318,Z7788,(R u74 Z702 74)⟩,⟨Z1723,Z5144,Z1723,Z1723⟩,⟨(R Z2504 u104 104),Z5990,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3269 63),(R Z7183 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R Z7341 u118 118),(R u65 Z31 65)⟩,⟨(R u20 Z986 20),Z4518,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1918,(R Z5535 u106 106),Z1918,Z1918⟩,⟨(R u49 Z2705 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3763,(R Z7630 u118 118),(R u86 Z287 86)⟩,⟨Z1282,Z4698,Z1282,Z1282⟩,⟨Z2148,Z5663,Z2148,Z2148⟩,⟨Z2969,(R (R Z6772 u40 40) u104 104),Z2969,Z2969⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4008,(R (R (R Z7714 u40 40) u94 94) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1455,(R Z4885 u106 106),Z1455,Z1455⟩,⟨Z2340,Z5780,Z2340,Z2340⟩,⟨(R u63 Z3136 63),(R (R Z6925 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4356,(R (R (R Z7825 u40 40) u104 104) u118 118),(R u15 Z741 15)⟩,⟨Z1782,Z5168,Z1782,Z1782⟩,⟨(R u113 Z2532 113),Z6056,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z7226 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R (R Z7380 u40 40) u104 104),Z88⟩,⟨(R u86 Z1058 86),Z4544,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1955,Z5555,Z1955,Z1955⟩,⟨(R Z2776 u22 22),Z6618,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3829,Z7648,(R u79 Z334 79)⟩,⟨(R Z1311 u10 10),Z4763,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2223,(R Z5710 u106 106),Z2223,Z2223⟩,⟨(R u63 Z3023 63),Z6819,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4130,Z7736,(R u76 (R u74 Z604 74) 76)⟩,⟨Z1506,Z5099,Z1506,Z1506⟩,⟨Z2366,Z5805,Z2366,Z2366⟩,⟨(R u126 (R Z3224 u118 118) 126),(R Z6991 u94 94),(R u126 (R Z3224 u118 118) 126),(R u126 (R Z3224 u118 118) 126)⟩⟩,⟨⟨Z758,Z4400,Z758,Z758⟩,⟨Z1815,Z5427,Z1815,Z1815⟩,⟨(R u49 Z2548 49),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3393,(R (R Z7247 u82 82) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3684,(R (R Z7442 u94 94) u118 118),(R u20 Z160 20)⟩,⟨(R u88 Z1162 88),(R Z4596 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2016,Z5582,Z2016,Z2016⟩,⟨(R u127 Z2841 127),Z6663,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3864,(R (R Z7672 u40 40) u104 104),(R u88 Z382 88)⟩,⟨Z1376,Z4824,Z1376,Z1376⟩,⟨Z2254,Z5730,Z2254,Z2254⟩,⟨Z3071,Z6844,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),Z4158,(R Z7757 u118 118),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),(R Z5120 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5845 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4440,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1846,Z5471,Z1846,Z1846⟩,⟨(R u113 Z2632 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R Z7321 u94 94),(R u65 Z19 65)⟩,⟨(R Z965 u84 84),Z4490,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1892,Z5521,Z1892,Z1892⟩,⟨Z2684,Z6482,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z238 65),Z3739,(R Z7587 u94 94),(R u65 Z238 65)⟩,⟨Z1248,(R Z4658 u106 106),Z1248,Z1248⟩,⟨(R Z2130 u106 106),(R Z5634 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),(R Z6754 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z3978,(R Z7694 u94 94),(R u76 (R u74 Z496 74) 76)⟩,⟨(R u76 Z1423 76),Z4859,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2303,Z5758,Z2303,Z2303⟩,⟨Z3112,Z6878,Z3112,Z3112⟩⟩,⟨⟨(R u74 Z710 74),Z4328,(R (R Z7800 u40 40) u104 104),(R u74 Z710 74)⟩,⟨Z1735,(R Z5150 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2511 49),(R (R Z6002 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R Z7190 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R Z7350 u94 94),(R u1 Z36 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z4524,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1923,Z5539,Z1923,Z1923⟩,⟨(R u49 Z2717 49),Z6552,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3769,(R Z7635 u94 94),(R u86 Z292 86)⟩,⟨Z1287,Z4712,Z1287,Z1287⟩,⟨(R Z2159 u10 10),(R Z5673 u106 106),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2987 u62 62),(R Z6777 u118 118),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u79 Z551 79),Z4018,(R Z7718 u94 94),(R u79 Z551 79)⟩,⟨Z1471,Z4892,Z1471,Z1471⟩,⟨Z2345,Z5786,Z2345,Z2345⟩,⟨(R Z3149 u62 62),(R Z6960 u94 94),(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨(R u79 Z745 79),Z4364,(R (R Z7829 u40 40) u104 104),(R u79 Z745 79)⟩,⟨Z1789,(R Z5174 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2536 113),(R Z6174 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3322,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,Z7387,(R u65 Z116 65)⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),Z4548,(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5562,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2806,(R (R Z6635 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3842,(R (R Z7653 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R u74 Z1330 74),Z4802,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2237,Z5714,Z2237,Z2237⟩,⟨(R u63 Z3036 63),Z6826,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4138,Z7742,(R u76 Z608 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5104,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2376,Z5814,Z2376,Z2376⟩,⟨(R u126 (R (R Z3228 u94 94) u118 118) 126),Z6995,(R u126 (R (R Z3228 u94 94) u118 118) 126),(R u126 (R (R Z3228 u94 94) u118 118) 126)⟩⟩,⟨⟨(R u15 Z766 15),Z4407,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1821,(R Z5447 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2569 113),(R Z6222 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,(R Z7253 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3699,(R (R Z7461 u40 40) u104 104),(R u76 Z176 76)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4608,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2027 u104 104),Z5594,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6702 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3875,(R Z7676 u118 118),(R Z401 u104 104)⟩,⟨Z1389,Z4836,Z1389,Z1389⟩,⟨(R Z2264 u12 12),(R Z5735 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3091,(R (R Z6849 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z658 79),Z4166,Z7763,(R u79 Z658 79)⟩,⟨(R u88 Z1652 88),Z5129,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5853,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4450,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1853,Z5484,Z1853,Z1853⟩,⟨(R u113 Z2636 113),(R Z6408 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,(R Z7283 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,Z7328,(R u65 Z23 65)⟩,⟨(R u20 Z972 20),Z4498,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1897,Z5526,Z1897,Z1897⟩,⟨Z2694,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2694,Z2694⟩⟩,⟨⟨Z258,Z3746,Z7592,Z258⟩,⟨Z1260,(R Z4668 u106 106),Z1260,Z1260⟩,⟨Z2135,Z5650,Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R Z6760 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z3994,(R Z7702 u94 94),(R (R u74 Z510 74) u106 106)⟩,⟨(R u76 Z1430 76),Z4865,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2319,(R Z5769 u106 106),Z2319,Z2319⟩,⟨Z3117,Z6882,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z726 15),(R Z4341 u106 106),Z7804,(R u15 Z726 15)⟩,⟨Z1751,Z5157,Z1751,Z1751⟩,⟨(R u49 Z2524 49),Z6007,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7215 u82 82),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7356,(R u1 Z42 1)⟩,⟨Z1038,Z4532,Z1038,Z1038⟩,⟨Z1931,Z5545,Z1931,Z1931⟩,⟨(R u113 Z2743 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3810,(R Z7639 u94 94),(R u15 Z302 15)⟩,⟨Z1292,Z4753,Z1292,Z1292⟩,⟨Z2198,Z5678,Z2198,Z2198⟩,⟨Z2995,(R (R Z6786 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4030,(R Z7724 u94 94),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1492,Z4898,Z1492,Z1492⟩,⟨Z2350,Z5794,Z2350,Z2350⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z6975 u40 40) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4376,Z7833,(R u79 Z749 79)⟩,⟨Z1798,Z5181,Z1798,Z1798⟩,⟨(R u113 Z2540 113),(R Z6188 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3335,(R Z7235 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3660,Z7396,(R u65 Z127 65)⟩,⟨(R Z1150 u24 24),Z4568,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z1975 u118 118),(R Z5568 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u63 Z2815 63),(R (R Z6641 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3849,(R (R Z7660 u40 40) u104 104),Z353⟩,⟨Z1362,Z4811,Z1362,Z1362⟩,⟨Z2242,Z5719,Z2242,Z2242⟩,⟨(R u127 Z3050 127),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z616 76),Z4145,(R (R Z7748 u40 40) u104 104),(R u76 Z616 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5109,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u126 Z2384 126),(R Z5821 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u63 Z3234 63),Z7001,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4416,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,Z5454,Z1828,Z1828⟩,⟨Z2594,Z6248,Z2594,Z2594⟩,⟨Z3456,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3710,(R Z7486 u118 118),(R Z190 u84 84)⟩,⟨(R u88 Z1218 88),(R Z4624 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2084,Z5604,Z2084,Z2084⟩,⟨Z2860,Z6719,Z2860,Z2860⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3883,Z7681,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1394,Z4844,Z1394,Z1394⟩,⟨Z2274,Z5741,Z2274,Z2274⟩,⟨Z3095,Z6858,Z3095,Z3095⟩⟩,⟨⟨Z671,Z4174,(R Z7768 u118 118),Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5135,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2476 u40 40),Z5866,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3257 127),(R Z7032 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4458,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1860,(R Z5490 u106 106),Z1860,Z1860⟩,⟨(R u20 Z2654 20),(R (R Z6424 u40 40) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3514,(R Z7289 u82 82),Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,Z7295,(R u1 Z5 1)⟩,⟨(R u20 Z922 20),Z4474,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1868,Z5506,Z1868,Z1868⟩,⟨Z2664,(R (R Z6466 u40 40) u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z221 65),Z3725,Z7575,(R u65 Z221 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4640,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2096,Z5611,Z2096,Z2096⟩,⟨(R (R Z2885 u24 24) u40 40),Z6728,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3934,(R Z7687 u118 118),(R u65 Z447 65)⟩,⟨Z1401,Z4851,Z1401,Z1401⟩,⟨Z2285,Z5748,Z2285,Z2285⟩,⟨Z3101,(R (R Z6866 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R Z693 u10 10),Z4184,(R (R (R Z7780 u40 40) u104 104) u118 118),(R Z693 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2501 u104 104),Z5978,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3262 127),(R Z7178 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z7333,(R u65 Z28 65)⟩,⟨(R u20 Z980 20),Z4514,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1906,Z5532,Z1906,Z1906⟩,⟨(R Z2699 u84 84),Z6540,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u86 Z281 86),Z3760,(R (R Z7617 u40 40) u104 104),(R u86 Z281 86)⟩,⟨Z1273,Z4688,Z1273,Z1273⟩,⟨Z2142,Z5659,Z2142,Z2142⟩,⟨(R u113 Z2958 113),Z6766,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z530 15),Z4005,(R (R Z7710 u94 94) u118 118),(R u15 Z530 15)⟩,⟨Z1447,Z4873,Z1447,Z1447⟩,⟨Z2330,Z5776,Z2330,Z2330⟩,⟨Z3122,(R Z6914 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z732 15),Z4350,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u15 Z732 15)⟩,⟨(R Z1763 u106 106),Z5162,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2529 113),(R Z6022 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),(R Z7222 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3639,(R (R Z7370 u40 40) u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u86 Z1052 86),Z4539,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1942,(R Z5552 u106 106),Z1942,Z1942⟩,⟨Z2765,(R (R Z6604 u40 40) u104 104),Z2765,Z2765⟩⟩,⟨⟨(R u15 Z320 15),Z3823,(R (R Z7645 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1301,Z4759,Z1301,Z1301⟩,⟨Z2214,Z5703,Z2214,Z2214⟩,⟨(R u126 Z3009 126),Z6813,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u76 Z601 76),Z4040,(R Z7731 u94 94),(R u76 Z601 76)⟩,⟨(R Z1497 u94 94),Z5093,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2359,(R Z5800 u106 106),Z2359,Z2359⟩,⟨(R u127 Z3166 127),(R Z6984 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4390,(R Z7848 u118 118),(R u79 Z754 79)⟩,⟨Z1812,Z5420,Z1812,Z1812⟩,⟨(R u49 Z2545 49),(R Z6202 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,(R (R Z7244 u82 82) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3670,(R (R (R Z7437 u40 40) u94 94) u104 104),Z141⟩,⟨(R u88 Z1158 88),Z4592,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2001 u40 40),Z5577,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3861,(R (R Z7669 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,Z4821,Z1370,Z1370⟩,⟨Z2248,(R Z5725 u106 106),Z2248,Z2248⟩,⟨(R u127 Z3062 127),(R (R Z6841 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4154,(R (R Z7753 u40 40) u104 104),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),Z5115,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5841 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),Z7012,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4434,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1841 u40 40),(R Z5466 u106 106),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2622 113),(R (R Z6268 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,Z7304,(R u1 Z9 1)⟩,⟨Z961,Z4482,Z961,Z961⟩,⟨Z1873,Z5517,Z1873,Z1873⟩,⟨Z2678,Z6471,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R Z7582 u94 94),(R u65 Z232 65)⟩,⟨Z1239,(R Z4654 u106 106),Z1239,Z1239⟩,⟨Z2109,(R Z5618 u106 106),Z2109,Z2109⟩,⟨Z2912,(R Z6751 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z3950,(R Z7691 u94 94),(R u76 (R u74 Z486 74) 76)⟩,⟨(R u20 Z1409 20),Z4855,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2289 u106 106),Z5755,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3109,Z6870,Z3109,Z3109⟩⟩,⟨⟨(R u74 Z704 74),Z4320,(R (R Z7797 u40 40) u104 104),(R u74 Z704 74)⟩,⟨Z1729,Z5145,Z1729,Z1729⟩,⟨(R Z2505 u104 104),Z5991,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3270 63),(R Z7184 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7342,(R u65 Z32 65)⟩,⟨(R u20 Z990 20),Z4519,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1919,Z5536,Z1919,Z1919⟩,⟨(R u49 Z2706 49),Z6547,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z288,Z3764,Z7631,Z288⟩,⟨Z1283,Z4700,Z1283,Z1283⟩,⟨Z2150,Z5669,Z2150,Z2150⟩,⟨Z2979,Z6774,Z2979,Z2979⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4012,(R (R (R Z7715 u40 40) u94 94) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1456,(R Z4886 u106 106),Z1456,Z1456⟩,⟨Z2342,Z5781,Z2342,Z2342⟩,⟨(R u63 Z3137 63),Z6929,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4358,(R (R Z7826 u40 40) u104 104),(R u79 Z742 79)⟩,⟨Z1786,Z5170,Z1786,Z1786⟩,⟨(R u113 Z2533 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R (R Z7227 u82 82) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u1 Z92 1)⟩,⟨(R u86 Z1059 86),Z4545,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1957,Z5556,Z1957,Z1957⟩,⟨(R (R Z2777 u22 22) u62 62),(R (R Z6631 u40 40) u104 104),(R (R Z2777 u22 22) u62 62),(R (R Z2777 u22 22) u62 62)⟩⟩,⟨⟨(R u79 Z335 79),Z3830,Z7649,(R u79 Z335 79)⟩,⟨(R u74 Z1317 74),Z4764,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2229,Z5711,Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R (R Z6822 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4132,Z7738,(R u76 (R u74 Z605 74) 76)⟩,⟨Z1512,Z5100,Z1512,Z1512⟩,⟨(R Z2369 u62 62),Z5807,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u126 (R (R Z3225 u94 94) u118 118) 126),Z6992,(R u126 (R (R Z3225 u94 94) u118 118) 126),(R u126 (R (R Z3225 u94 94) u118 118) 126)⟩⟩,⟨⟨(R u15 Z760 15),Z4404,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,Z5428,Z1817,Z1817⟩,⟨(R u49 Z2549 49),(R Z6210 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3686,(R Z7443 u94 94),(R Z163 u12 12)⟩,⟨Z1167,Z4600,Z1167,Z1167⟩,⟨Z2019,Z5584,Z2019,Z2019⟩,⟨(R u127 Z2846 127),Z6672,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3866,Z7673,(R u88 Z385 88)⟩,⟨Z1381,Z4827,Z1381,Z1381⟩,⟨Z2256,(R Z5732 u106 106),Z2256,Z2256⟩,⟨Z3085,Z6845,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z648 79),Z4160,Z7759,(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),Z5123,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5847 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z811,(R Z4444 u106 106),Z811,Z811⟩,⟨Z1847,(R Z5474 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2633 113),Z6338,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R Z7278 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z7322,(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z4492,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z5522,Z1893,Z1893⟩,⟨Z2685,Z6490,Z2685,Z2685⟩⟩,⟨⟨(R u65 Z239 65),Z3741,Z7588,(R u65 Z239 65)⟩,⟨Z1251,(R Z4659 u106 106),Z1251,Z1251⟩,⟨(R Z2131 u106 106),(R Z5635 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2940 113),(R Z6756 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z3980,(R (R Z7695 u94 94) u118 118),(R u76 (R u74 Z497 74) 76)⟩,⟨Z1424,Z4862,Z1424,Z1424⟩,⟨Z2316,Z5759,Z2316,Z2316⟩,⟨Z3113,(R Z6879 u118 118),Z3113,Z3113⟩⟩,⟨⟨Z712,Z4334,(R (R (R Z7801 u40 40) u104 104) u118 118),Z712⟩,⟨Z1736,Z5152,Z1736,Z1736⟩,⟨(R u49 Z2514 49),(R (R Z6003 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),(R (R Z7191 u82 82) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R (R Z7351 u94 94) u118 118),(R u1 Z38 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4526 u106 106),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1924,Z5540,Z1924,Z1924⟩,⟨(R u49 Z2719 49),Z6558,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3773,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u86 Z293 86)⟩,⟨Z1288,Z4714,Z1288,Z1288⟩,⟨(R Z2162 u10 10),Z5674,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2989,Z6778,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z555 79),Z4020,(R Z7719 u94 94),(R u79 Z555 79)⟩,⟨Z1473,Z4894,Z1473,Z1473⟩,⟨Z2347,(R Z5789 u106 106),Z2347,Z2347⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z6964 u40 40) u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4370,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u79 Z746 79)⟩,⟨Z1791,(R Z5175 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2537 113),(R Z6182 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R Z7232 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,Z7389,(R u65 Z117 65)⟩,⟨Z1129,Z4556,Z1129,Z1129⟩,⟨(R Z1972 u104 104),Z5564,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2808 63),(R (R Z6636 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3843,Z7657,(R u79 Z344 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4806 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2238,Z5715,Z2238,Z2238⟩,⟨(R u63 Z3037 63),Z6828,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4140,Z7743,(R u76 Z609 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5105,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u126 Z2377 126),(R Z5817 u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 (R (R Z3229 u94 94) u118 118) 126),Z6997,(R u126 (R (R Z3229 u94 94) u118 118) 126),(R u126 (R (R Z3229 u94 94) u118 118) 126)⟩⟩,⟨⟨(R u15 Z767 15),Z4408,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1822,Z5450,Z1822,Z1822⟩,⟨(R u113 Z2570 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,(R Z7254 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3701,(R (R Z7469 u40 40) u104 104),(R u76 Z178 76)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4610,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2028 u104 104),Z5598,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2852 127),Z6706,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3880,Z7677,Z406⟩,⟨Z1390,Z4838,Z1390,Z1390⟩,⟨(R Z2266 u12 12),(R Z5736 u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3092,Z6851,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z659 79),Z4168,(R Z7764 u118 118),(R u79 Z659 79)⟩,⟨(R Z1655 u94 94),(R Z5131 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2454,Z5855,Z2454,Z2454⟩,⟨(R u127 Z3254 127),Z7023,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4452,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1854,Z5486,Z1854,Z1854⟩,⟨Z2645,Z6411,Z2645,Z2645⟩,⟨Z3508,(R Z7284 u82 82),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,Z7329,(R u65 Z24 65)⟩,⟨(R u20 Z973 20),Z4500,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1899,Z5527,Z1899,Z1899⟩,⟨(R Z2695 u84 84),(R (R (R Z6508 u40 40) u94 94) u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z262,Z3749,Z7596,Z262⟩,⟨Z1262,Z4676,Z1262,Z1262⟩,⟨Z2137,Z5653,Z2137,Z2137⟩,⟨(R u113 Z2952 113),(R Z6761 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,Z3998,(R (R (R Z7705 u40 40) u94 94) u104 104),Z512⟩,⟨(R u76 Z1432 76),Z4866,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2326,(R Z5770 u106 106),Z2326,Z2326⟩,⟨Z3118,(R Z6901 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z727 15),(R Z4342 u106 106),(R Z7806 u118 118),(R u15 Z727 15)⟩,⟨(R Z1759 u106 106),(R Z5158 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2525 113),Z6011,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7216 u82 82) u94 94),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7359,(R u1 Z45 1)⟩,⟨(R Z1044 u22 22),Z4534,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1932,Z5547,Z1932,Z1932⟩,⟨(R u113 Z2744 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3813,(R Z7640 u94 94),(R u15 Z305 15)⟩,⟨Z1293,Z4754,Z1293,Z1293⟩,⟨Z2204,(R Z5688 u106 106),Z2204,Z2204⟩,⟨(R u126 Z2998 126),Z6790,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4032,(R (R Z7725 u94 94) u118 118),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1493,Z4899,Z1493,Z1493⟩,⟨Z2352,(R Z5796 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z6976,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4378,(R Z7835 u118 118),(R u79 Z750 79)⟩,⟨Z1799,Z5183,Z1799,Z1799⟩,⟨Z2541,(R (R Z6192 u82 82) u94 94),Z2541,Z2541⟩,⟨Z3341,(R (R Z7236 u82 82) u118 118),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R Z7412 u94 94),(R u65 Z128 65)⟩,⟨(R Z1151 u24 24),Z4572,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5569 u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u63 Z2821 63),(R (R Z6642 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z354,Z3854,Z7662,Z354⟩,⟨Z1363,Z4814,Z1363,Z1363⟩,⟨Z2243,Z5720,Z2243,Z2243⟩,⟨(R u127 Z3051 127),(R Z6834 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,Z4146,(R (R Z7749 u40 40) u104 104),Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5110,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u126 Z2388 126),Z5833,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u63 Z3235 63),(R (R Z7002 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4422,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1832,Z5455,Z1832,Z1832⟩,⟨(R u49 Z2597 49),Z6256,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R Z7267 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3716,(R Z7567 u94 94),Z194⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4628,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2086,Z5605,Z2086,Z2086⟩,⟨(R Z2880 u40 40),(R Z6720 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3884,Z7682,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1395,Z4845,Z1395,Z1395⟩,⟨(R u76 Z2275 76),Z5743,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3096,Z6860,Z3096,Z3096⟩⟩,⟨⟨Z680,Z4176,(R Z7774 u118 118),Z680⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5136,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2477,Z5869,Z2477,Z2477⟩,⟨(R u127 Z3258 127),(R Z7034 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u20 Z878 20),Z4460,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1864,(R Z5491 u106 106),Z1864,Z1864⟩,⟨(R u20 Z2656 20),(R Z6450 u94 94),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3515,(R (R Z7290 u82 82) u118 118),Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,(R Z7296 u94 94),(R u1 Z6 1)⟩,⟨(R u20 Z925 20),Z4476,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z1869 u104 104),Z5510,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u20 Z2665 20),(R (R Z6467 u40 40) u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3726,(R Z7576 u118 118),(R u65 Z225 65)⟩,⟨Z1235,Z4642,Z1235,Z1235⟩,⟨Z2104,Z5613,Z2104,Z2104⟩,⟨(R u88 Z2892 88),(R Z6729 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3938,(R Z7688 u94 94),(R u65 Z449 65)⟩,⟨(R u20 Z1403 20),(R Z4852 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u76 Z2286 76),Z5750,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3105,(R (R (R Z6867 u40 40) u104 104) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R Z694 u10 10),Z4314,(R (R Z7781 u40 40) u104 104),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5142,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2502 u104 104),Z5979,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3263 127),(R Z7180 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3598,(R (R Z7336 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u20 Z984 20),Z4516,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1911,Z5533,Z1911,Z1911⟩,⟨Z2700,(R (R Z6542 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u86 Z283 86),Z3761,Z7626,(R u86 Z283 86)⟩,⟨Z1274,Z4694,Z1274,Z1274⟩,⟨Z2144,Z5660,Z2144,Z2144⟩,⟨Z2965,Z6767,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4006,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u15 Z531 15)⟩,⟨Z1452,Z4874,Z1452,Z1452⟩,⟨Z2331,Z5777,Z2331,Z2331⟩,⟨Z3123,Z6920,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z735 15),Z4352,(R (R Z7823 u40 40) u104 104),(R u15 Z735 15)⟩,⟨Z1765,Z5163,Z1765,Z1765⟩,⟨(R u113 Z2530 113),(R Z6034 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R Z7223 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R (R Z7377 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u86 Z1053 86),Z4540,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1943,Z5553,Z1943,Z1943⟩,⟨(R Z2774 u62 62),Z6608,(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨(R u79 Z328 79),Z3826,Z7646,(R u79 Z328 79)⟩,⟨Z1303,(R Z4761 u106 106),Z1303,Z1303⟩,⟨Z2217,Z5705,Z2217,Z2217⟩,⟨(R Z3015 u106 106),Z6815,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4042,Z7733,(R u76 (R u74 Z602 74) 76)⟩,⟨Z1501,(R Z5095 u106 106),Z1501,Z1501⟩,⟨Z2361,Z5803,Z2361,Z2361⟩,⟨(R u126 Z3209 126),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z755 79),Z4392,(R Z7849 u118 118),(R u79 Z755 79)⟩,⟨Z1813,Z5422,Z1813,Z1813⟩,⟨(R u49 Z2546 49),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R (R Z7245 u82 82) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3680,(R Z7439 u94 94),(R u20 Z147 20)⟩,⟨(R u88 Z1159 88),(R Z4594 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2002 u40 40),Z5579,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z6651 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3862,(R (R Z7670 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1371,Z4822,Z1371,Z1371⟩,⟨Z2250,Z5728,Z2250,Z2250⟩,⟨(R u127 Z3063 127),Z6842,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4155,Z7754,(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),Z5116,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5843 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7014 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4436,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1843 u40 40),Z5469,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2623 113),Z6302,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R Z7305 u118 118),(R u1 Z12 1)⟩,⟨Z962,Z4484,Z962,Z962⟩,⟨Z1885,Z5518,Z1885,Z1885⟩,⟨Z2679,Z6474,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R Z7584 u94 94),(R u65 Z233 65)⟩,⟨Z1242,(R Z4656 u106 106),Z1242,Z1242⟩,⟨Z2122,Z5623,Z2122,Z2122⟩,⟨(R u49 Z2920 49),(R Z6752 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z3954,(R Z7692 u94 94),(R u76 (R u74 Z488 74) 76)⟩,⟨(R u20 Z1412 20),Z4856,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2295,Z5756,Z2295,Z2295⟩,⟨Z3110,Z6873,Z3110,Z3110⟩⟩,⟨⟨Z706,Z4322,(R (R Z7798 u40 40) u104 104),Z706⟩,⟨Z1730,Z5146,Z1730,Z1730⟩,⟨(R u49 Z2509 49),Z5994,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z7343 u94 94),(R u65 Z34 65)⟩,⟨(R (R u20 Z992 20) u24 24),Z4520,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1920,Z5537,Z1920,Z1920⟩,⟨(R u49 Z2707 49),Z6548,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z289 86),Z3765,(R Z7633 u94 94),(R u86 Z289 86)⟩,⟨Z1285,Z4704,Z1285,Z1285⟩,⟨Z2153,Z5670,Z2153,Z2153⟩,⟨Z2980,Z6775,Z2980,Z2980⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4014,(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1464,(R Z4887 u106 106),Z1464,Z1464⟩,⟨Z2343,Z5783,Z2343,Z2343⟩,⟨(R u63 Z3139 63),(R Z6935 u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4360,(R (R Z7827 u40 40) u104 104),(R u79 Z743 79)⟩,⟨Z1787,(R Z5172 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2534 113),Z6090,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R Z7228 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R (R Z7382 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1075,Z4546,Z1075,Z1075⟩,⟨Z1959,Z5557,Z1959,Z1959⟩,⟨(R (R Z2778 u22 22) u62 62),(R (R Z6632 u40 40) u104 104),(R (R Z2778 u22 22) u62 62),(R (R Z2778 u22 22) u62 62)⟩⟩,⟨⟨(R u79 Z340 79),Z3831,(R Z7650 u118 118),(R u79 Z340 79)⟩,⟨Z1318,Z4765,Z1318,Z1318⟩,⟨Z2231,Z5712,Z2231,Z2231⟩,⟨(R u63 Z3025 63),Z6824,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4134,(R Z7739 u118 118),(R u76 (R u74 Z606 74) 76)⟩,⟨(R (R Z1522 u22 22) u62 62),Z5102,(R (R Z1522 u22 22) u62 62),(R (R Z1522 u22 22) u62 62)⟩,⟨Z2370,Z5811,Z2370,Z2370⟩,⟨(R u126 (R Z3226 u94 94) 126),Z6993,(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u15 Z761 15),Z4405,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1818,Z5429,Z1818,Z1818⟩,⟨(R u49 Z2550 49),(R Z6211 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R Z7251 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3688,(R (R Z7446 u40 40) u104 104),(R u76 Z172 76)⟩,⟨Z1168,Z4604,Z1168,Z1168⟩,⟨(R Z2024 u104 104),Z5587,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2847 127),Z6678,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3868,Z7674,(R u88 Z391 88)⟩,⟨Z1382,Z4833,Z1382,Z1382⟩,⟨Z2259,(R Z5733 u106 106),Z2259,Z2259⟩,⟨Z3086,(R Z6846 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),(R Z4162 u106 106),Z7760,(R u79 Z656 79)⟩,⟨(R u88 Z1649 88),Z5125,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5848 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z7019 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4446,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1848,Z5479,Z1848,Z1848⟩,⟨(R u113 Z2634 113),Z6402,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,(R Z7279 u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7324,(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z4494,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,Z5523,Z1894,Z1894⟩,⟨Z2687,Z6492,Z2687,Z2687⟩⟩,⟨⟨Z247,Z3742,(R (R Z7590 u40 40) u104 104),Z247⟩,⟨Z1254,(R Z4660 u106 106),Z1254,Z1254⟩,⟨(R Z2133 u106 106),(R Z5636 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2943 113),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z3990,(R Z7696 u94 94),(R u76 (R u74 Z499 74) 76)⟩,⟨(R u76 Z1426 76),Z4863,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2317,Z5765,Z2317,Z2317⟩,⟨Z3114,Z6880,Z3114,Z3114⟩⟩,⟨⟨(R u74 Z715 74),Z4336,(R (R Z7802 u40 40) u104 104),(R u74 Z715 74)⟩,⟨Z1737,Z5154,Z1737,Z1737⟩,⟨(R u49 Z2515 49),(R (R Z6004 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R Z7352 u94 94),(R u1 Z39 1)⟩,⟨Z1023,(R Z4528 u106 106),Z1023,Z1023⟩,⟨Z1929,Z5542,Z1929,Z1929⟩,⟨(R u113 Z2738 113),Z6568,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z295,Z3774,(R Z7637 u94 94),Z295⟩,⟨Z1289,Z4716,Z1289,Z1289⟩,⟨Z2189,Z5676,Z2189,Z2189⟩,⟨(R Z2990 u62 62),(R Z6782 u94 94),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4024 u106 106),(R Z7722 u94 94),(R u79 Z556 79)⟩,⟨Z1490,Z4895,Z1490,Z1490⟩,⟨Z2348,Z5790,Z2348,Z2348⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6972,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4372,(R (R Z7831 u40 40) u104 104),(R u79 Z747 79)⟩,⟨Z1796,(R Z5176 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2538 113),(R Z6184 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R Z7233 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,Z7392,(R u65 Z118 65)⟩,⟨Z1141,Z4560,Z1141,Z1141⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5566 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z2811 63),(R (R Z6639 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3847,(R Z7658 u118 118),(R u79 Z346 79)⟩,⟨Z1341,Z4808,Z1341,Z1341⟩,⟨Z2240,Z5717,Z2240,Z2240⟩,⟨(R u127 Z3045 127),(R Z6829 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4142,Z7744,(R u76 Z610 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5106,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2378,(R Z5819 u106 106),Z2378,Z2378⟩,⟨(R u63 Z3232 63),Z6998,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4410,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1826,Z5451,Z1826,Z1826⟩,⟨(R u113 Z2575 113),(R Z6232 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R Z7256 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3703,(R (R Z7471 u40 40) u104 104),(R u76 Z182 76)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4612,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2029,Z5599,Z2029,Z2029⟩,⟨Z2855,(R Z6714 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z420 1),Z3881,Z7678,(R u1 Z420 1)⟩,⟨Z1392,Z4840,Z1392,Z1392⟩,⟨(R Z2267 u12 12),Z5739,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3093,Z6853,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z660 79),Z4170,Z7765,(R u79 Z660 79)⟩,⟨Z1659,Z5132,Z1659,Z1659⟩,⟨Z2467,Z5858,Z2467,Z2467⟩,⟨(R u127 Z3255 127),(R Z7025 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4454,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1858,(R Z5488 u106 106),Z1858,Z1858⟩,⟨Z2647,Z6420,Z2647,Z2647⟩,⟨Z3510,(R Z7286 u82 82),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7330 u118 118),(R u65 Z25 65)⟩,⟨(R u20 Z974 20),Z4502,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1900,Z5528,Z1900,Z1900⟩,⟨(R Z2696 u84 84),(R Z6532 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z270 u22 22),Z3756,(R (R Z7605 u40 40) u104 104),(R Z270 u22 22)⟩,⟨Z1264,Z4678,Z1264,Z1264⟩,⟨Z2138,Z5654,Z2138,Z2138⟩,⟨(R u113 Z2953 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4000,(R Z7706 u94 94),(R u15 Z524 15)⟩,⟨(R u76 Z1436 76),Z4868,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2327,(R Z5771 u106 106),Z2327,Z2327⟩,⟨Z3119,(R Z6905 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z728 15),(R Z4343 u106 106),(R Z7813 u118 118),(R u15 Z728 15)⟩,⟨(R Z1760 u106 106),Z5159,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2526 113),Z6014,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),(R Z7217 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R Z7360 u118 118),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),Z4536,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1933,Z5548,Z1933,Z1933⟩,⟨(R u113 Z2745 113),Z6587,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3814,(R (R Z7641 u94 94) u118 118),(R u15 Z308 15)⟩,⟨Z1295,Z4755,Z1295,Z1295⟩,⟨Z2210,(R Z5689 u106 106),Z2210,Z2210⟩,⟨(R u126 Z3002 126),(R Z6807 u94 94),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4034,(R Z7726 u94 94),(R u76 (R u74 Z595 74) 76)⟩,⟨(R Z1494 u94 94),Z4901,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2353,(R Z5797 u106 106),Z2353,Z2353⟩,⟨(R u127 Z3163 127),Z6979,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4380,(R Z7838 u118 118),(R u79 Z751 79)⟩,⟨Z1800,Z5187,Z1800,Z1800⟩,⟨(R u49 Z2542 49),(R Z6194 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,(R Z7237 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R Z7423 u94 94),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z4576,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1977,(R Z5570 u106 106),Z1977,Z1977⟩,⟨(R u63 Z2823 63),(R (R Z6643 u40 40) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3858,(R Z7665 u118 118),(R Z374 u24 24)⟩,⟨Z1364,Z4815,Z1364,Z1364⟩,⟨Z2244,Z5721,Z2244,Z2244⟩,⟨(R u127 Z3056 127),(R Z6836 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4148,(R (R Z7750 u40 40) u104 104),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5111,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u126 Z2390 126),(R Z5838 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u63 Z3237 63),(R Z7007 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4426,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1833,(R Z5457 u106 106),Z1833,Z1833⟩,⟨(R u49 Z2610 49),Z6264,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,(R Z7269 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3718,Z7569,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4632,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2087,Z5606,Z2087,Z2087⟩,⟨(R (R Z2882 u24 24) u40 40),Z6721,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3885,Z7684,(R u74 (R u65 Z440 65) 74)⟩,⟨(R u20 Z1396 20),Z4847,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2276,Z5744,Z2276,Z2276⟩,⟨Z3097,(R (R Z6863 u40 40) u104 104),Z3097,Z3097⟩⟩,⟨⟨Z687,Z4178,(R (R Z7776 u40 40) u104 104),Z687⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5138,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2478 u40 40),Z5956,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3259 127),(R Z7173 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u20 Z879 20),Z4462,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1865 u104 104),(R Z5492 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2658,(R Z6452 u94 94),Z2658,Z2658⟩,⟨Z3517,(R Z7291 u82 82),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37655 ok37655)
